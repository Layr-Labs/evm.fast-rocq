From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0006 ProofBatch0002 ProofBatch0014 ProofBatch0003 ProofBatch0041 ProofBatch0045 ProofBatch0010 ProofBatch0007 ProofBatch0059 ProofBatch0027 ProofBatch0058 ProofBatch0060 ProofBatch0039 ProofBatch0040 ProofBatch0012 ProofBatch0038 ProofBatch0061 ProofBatch0011 ProofBatch0044 ProofBatch0048 ProofBatch0049 ProofBatch0029 ProofBatch0024 ProofBatch0028 ProofBatch0025 ProofBatch0043 ProofBatch0036 ProofBatch0022 ProofBatch0021 ProofBatch0001 ProofBatch0034 ProofBatch0042 ProofBatch0050 ProofBatch0051 ProofBatch0052 ProofBatch0023 ProofBatch0053 ProofBatch0054 ProofBatch0055 ProofBatch0056 ProofBatch0037 ProofBatch0009 ProofBatch0057 ProofBatch0005 ProofBatch0035 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0031 ProofBatch0032 ProofBatch0030 ProofBatch0020 ProofBatch0013 ProofBatch0046 ProofBatch0015 ProofBatch0017 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.

Module Qz1180.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz10f6 Qz81 Qz679 Qz54.
Import alignment.
Import Parameters.
Import Qz631 Qz6a5 Qz6a4 Qz676 Qz184 Qz156 Qz4a.
Import Qz10f7 Qz5fa.
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1102 Qz10fb Qz10f6 Qz670.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104.
Import Qz1106 Qz111e.

Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.

Import Qz1144 Qz1132.
Import Qz1145 Qz1146 Qz16a Qz55.
Import Qz1149 Qz111f Qz1136 Qz1105.
Import Qz114a.
Definition catalog_address_floor(directory:word 64)(records:word 64->Prop)(zones:list_zones)(lo:N):=
lo<=w2n directory /\(forall ad,records ad ->lo<=w2n ad) /\
forall ad k b len,records ad ->zones ad k b len ->lo<=w2n b.
Lemma catalog_read_piece_floor {F}(s:state 64 F)hp directory segments records zones lo:
account_list_catalog s hp segments records zones ->
catalog_address_floor directory records zones lo ->
forall b len,directory_read_piece s hp directory segments records zones b len ->lo<=w2n b.
Proof.
intros Cat (Tab & Records & Lists) b len [Table|[(R & ->)|(ad & k & A & Slot & ->)]].
- destruct Table as(ks & ns & ord & pos & cap & Layout & End & Min & _ & Sep & Piece).
destruct Layout as((Tn & No & _) & Tk & Kn & _).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- exact(Records b R).
- destruct(catalog_header_cover s hp segments records zones ad k b Cat A Slot)as(p & n & Z & Low & High).
pose proof(Lists ad k p n A Z);lia.
Qed.
Lemma catalog_address_floor_after_growth hp directory segments records zones more rs zs lo:
catalog_address_floor directory records zones lo ->lo<=w2n hp ->
directory_growth hp segments records zones more rs zs ->
catalog_address_floor directory rs zs lo.
Proof.
intros(T & Records & Lists) Bound (_ & R & Z);split;[exact T|split].
- intros ad A;destruct(R ad A)as[Old|New];[exact(Records ad Old)|lia].
- intros ad k b n A B;destruct(Z b n ltac:(exists ad,k;auto))as[(peer & j & Old & Own)|New];[exact(Lists peer j b n Old Own)|lia].
Qed.

Import Qz110b.
End Qz1180.

Module Qz1181.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qz10ea Qz10e9 Qz107e.
Example witness_preserves_index:forallb(Qz17c.entry_ok (builder_index_name false) ws_member)(functions guestAst)=true /\keeps_key (builder_index_name false) ws_member after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem withdrawal_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->active_builder_index en bs pl rows n bo arr tx log builder buf ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
active_builder_index last bs pl rows n bo arr tx log builder buf.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
apply(index_older_frame en last bs pl rows n bo arr tx log builder hp next buf G Hp H Align Span);try assumption.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) C (proj2 witness_preserves_index) _ _ Run).
Qed.
End Qz1181.

Module Qz1182.
Import Qz8b7.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qz10e9 Qz10e4 Qz107e Qz10e1.
Import Qz1157 Qz1181.
Lemma separated_index_older_frame {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(builder_index_name false)=FLOOKUP(globals en)(builder_index_name false) ->
separated_builder_index en bs pl rows n bo arr tx log builder buf segments records zones ->
separated_builder_index last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros (h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Hp H Align Span G T Dom Byte Old Name Index.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(represents_block_row last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:instance_group last next owns(old++fresh)).
{ apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(record_groups_agree last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r & Global & Width & Order & Ready & Apart & Scratch & Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame en last hp next _ _ _ (table_lanes r) _ Content (proj1 Span) W eq_refl Dom Byte _).
intros b len x Seg [Cell End];pose proof(instance_span en hp r b len Ready Seg).
pose proof(Apart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.

Theorem catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->separated_builder_index en bs pl rows n bo arr tx log builder buf segments records zones ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
separated_builder_index last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
apply(separated_index_older_frame en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) C (proj2 witness_preserves_index) _ _ Run).
Qed.
End Qz1182.

Module Qz1183.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz103b.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1030 Qzde4 Qz8d5 Qz103a.
Import SourceSemantics.
Import Qz103c Qzde2 Qz103b Qz1054 Qzcdb Qz8d7 Qzcee Qzd14 Qz5d5 Qz44f Qz8e9 Qz23 Qz8b8.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz117e Qz117f Qz1180 Qz1144 Qz111f Qz114e Qz1136 Qz114a Qz1157 Qz1182 Qz1159.
Import Qz114c.
Theorem catalog_prior_account_for_rows input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib (cell:word64) pins lower rv hp directory segments records zones floor keybuf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->
FLOOKUP(globals entry)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
catalog_directory s hp directory segments records zones ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
catalog_directory t top directory more records zones /\catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
separated_builder_index t bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros D start Root At Nib Nlo Floor Prior Off G Pin Dir Index Snap HeapFloor DirectoryNib DirectorySponge Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cs.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr rv (reached_root _ _) Cs Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)].
- exists hp,segments;split;[lia|split;[apply directory_growth_refl|]].
split.
+ exact(catalog_directory_same_frame s t hp directory segments records zones Fr Dir).
+ split.
* change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Fr;exact Snap.
* split.
-- exact(separated_builder_index_same_frame s t bs pl rows n bo arr tx log builder keybuf segments records zones Fr Index).
-- exact(account_write_same_frame s t bs pl rows n bo arr tx log builder Fr).
- assert(Low:88<=w2n cell)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))as Me.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
destruct(block_mark_from_peer_for_rows en fin bs pl rows n bo arr tx log builder addr cell pins val Me Ge Low Prior Off
ltac:(change(pinned_sources(state_frame en)tx pins);rewrite Eq;exact Pin) Arg Fit Q Mark)as(New & Keep).
assert(Gb:active_block_transaction_tables before bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
destruct(catalog_block_read_mark en fin hp directory segments records zones bs pl rows n bo arr tx log builder addr val keybuf Me Ge
(catalog_directory_same_frame s en hp directory segments records zones Eq Dir)
(separated_builder_index_same_frame s en bs pl rows n bo arr tx log builder keybuf segments records zones Eq Index)
ltac:(change(catalog_table_snapshot(state_frame en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Eq;exact Snap)
Arg Fit Q Mark)as(mid & more & Grow & Progress & Mid & Snapshot & MidIndex & MarkWrite).
assert(MidDir:catalog_directory before mid directory more records zones)
by(exact(catalog_directory_same_frame fin before mid directory more records zones Back Mid)).
assert(MidSnap:catalog_table_snapshot before mid bs pl rows n bo arr tx log builder more records zones)
by(change(catalog_table_snapshot(state_frame before)mid bs pl rows n bo arr tx log builder more records zones);rewrite Back;exact Snapshot).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_ & _ & _ & Closed & Key).
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
assert(Geo:forall b len,directory_read_piece before mid directory more records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor before mid directory more records zones floor
(proj2(proj2(proj2(proj2(proj2 MidDir))))) HeapFloor b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k before last lower mid directory more records zones bs pl rows n bo arr tx log builder nib rv
D Full Nb ltac:(lia) U P Gb ltac:(lia) MidDir MidSnap Geo Read Time)as(top & End & Final & Tables & WitnessWrite).
exists top,more;split;[lia|split;[exact Progress|split]].
+ exact(catalog_directory_same_frame last t top directory more records zones Exit Final).
+ split.
* change(catalog_table_snapshot(state_frame t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
* split.
-- refine(separated_builder_index_same_frame last t bs pl rows n bo arr tx log builder keybuf more records zones Exit _).
refine(catalog_index_witness_return input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv keybuf more records zones
D Full Nb ltac:(lia) U P Gb _ ltac:(lia) Read Time).
exact(separated_builder_index_same_frame fin before bs pl rows n bo arr tx log builder keybuf more records zones Back MidIndex).
-- intros r Present;apply(account_write_same_frame last t bs pl rows n bo arr tx log builder Exit).
apply WitnessWrite,(account_write_same_frame fin before bs pl rows n bo arr tx log builder Back),MarkWrite.
exact(account_write_same_frame s en bs pl rows n bo arr tx log builder Eq r Present).
Qed.
End Qz1183.

Module Qz1184.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1030 Qzde4 Qz8d5 Qz103a.
Import SourceSemantics.
Import Qz103c Qzde2 Qz103b Qz1054 Qzcdb Qz8d7 Qzcee Qzd14 Qz5d5 Qz44f Qz8e9 Qz23 Qz8b8.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz450 Qz10cd Qz10ce Qz10cf Qz1051 Qz1052 Qz107b Qz8d7.
Import Qz117a Qz117b Qz10e9 Qz10e8 Qz10e5 Qzc08 Qz8b7.
Import alignment.
Import Parameters.
Import Qz117c Qz117d Qz1183 Qz1157 Qz1159 Qz1144 Qz111f Qz114e Qz1136 Qz116d Qz1180.
Import Qz114c.
Import Qz1049 Qz104a.
Theorem initialized_catalog_index_transfer_invariant input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor (I:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start index_body s ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->pinned_transaction_rows pins ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
index_item_inputs s bs pl rows n bo arr tx log builder ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
I(state_frame s) ->
(forall p x y,index_key_piece p ->mapped x ->has_word x(strlit "kb")buf ->
active_block_transaction_tables x bs pl rows n bo arr tx log builder ->
evaluate(p,x)=(None,y) ->I(state_frame x) ->I(state_frame y)) ->
(forall x y addr val,reached index_body s block_lookup_tail x ->
active_block_transaction_tables x bs pl rows n bo arr tx log builder ->has_word x(strlit "addr")addr ->
w2n addr+20<=dimword 64 ->transaction_key_words x bs pl rows n bo arr tx log builder addr 20 ->
evaluate(block_lookup_tail,x)=(Some(panSem.Return val),y) ->I(state_frame x) ->I(state_frame y)) ->
(forall x y val,reached index_body s(index_record_alloc false)x ->
has_word x(strlit "kb")buf ->active_block_transaction_tables x bs pl rows n bo arr tx log builder ->
active_builder_index x bs pl rows n bo arr tx log builder buf ->
evaluate(index_record_alloc false,x)=(Some(panSem.Return val),y) ->I(state_frame x) ->I(state_frame y)) ->
I(state_frame t) /\exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_builder_index t bs pl rows n bo arr tx log builder buf more records zones /\
catalog_directory t top directory more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
(forall a,pinned_word tx cell pins a ->memory t a=memory s a) /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut InitialI KeyI ReadI AllocI.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(FrameId:forall x:state 64 HostMemory.HostMemory,state_frame(state_frame x)=state_frame x)
by(intros [];reflexivity).
set(Pred:=fun x:state 64 HostMemory.HostMemory=>I x /\exists h more,w2n hp<=w2n h /\
directory_growth hp segments records zones more records zones /\
active_block_transaction_tables x bs pl rows n bo arr tx log builder /\
separated_builder_index x bs pl rows n bo arr tx log builder buf more records zones /\
pinned_sources x tx pins /\catalog_directory x h directory more records zones /\
catalog_table_snapshot x h bs pl rows n bo arr tx log builder more records zones /\
catalog_protected_region more records zones buf 64 /\
(forall a,pinned_word tx cell pins a ->memory x a=memory s a) /\retains_account_write s x bs pl rows n bo arr tx log builder).
assert(Initial:Pred(state_frame s)).
{ split;[exact InitialI|exists hp,segments];split;[lia|split;[apply directory_growth_refl|]].
split;[exact G|split;[exact Index|split;[exact Pin|split;[|split;[exact Snap|split;[exact BufOwned|split;[intros;reflexivity|intros r Present;exact Present]]]]]]].
exact(catalog_directory_same_frame s (state_frame s)hp directory segments records zones(FrameId s)Dir). }
assert(Result:Pred(state_frame t)).
{ refine(account_index_from_miss s buf Pred Ms _ _ t rv KB Initial Run).
- intros p x y Piece At Key Do (Ix0 & h & more & Larger & Grow & Gu & Ix & Pu & DirX & SnapX & Owned & Previous & Retained).
pose proof(path_mapped _ _ _ _ Ms At)as Mx.
destruct(builder_index_key_piece_for_rows x y p buf bs pl rows n bo arr tx log builder cell pins Piece Mx Key Low eq_refl Hi Before Off Gu Pu Do)
as(Loc & G1 & Keep).
pose proof(separated_index_key_piece x y p buf bs pl rows n bo arr tx log more records zones Piece Mx Key Low Hi Gu Ix Do)as I1.
pose proof Gu as(front & _ & _ & Ptr & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 DirX) in Ptr;injection Ptr as <-.
destruct(catalog_builder_key_piece x y p h directory more records zones buf bs pl rows n bo arr tx log Piece Mx Key Low Hi TxFit
(catalog_directory_same_frame (state_frame x) x h directory more records zones (eq_sym(FrameId x)) DirX) SnapX
(proj1 Owned)(proj2 Owned)Do)as(DirY & SnapY & Retains).
split;[exact Loc|split;[exact(KeyI p x y Piece Mx Key Gu Do Ix0)|exists h,more]].
split;[exact Larger|split;[exact Grow|split;[exact G1|split;[exact I1|split]]]].
+ exact(pinned_sources_frame x y tx cell pins Pu (proj1(evaluate_invariants _ _ _ _ Do)) Keep).
+ split;[exact(catalog_directory_same_frame y (state_frame y) h directory more records zones (FrameId y) DirY)|split;[exact SnapY|split;[exact Owned|]]].
split;[intros a Own;exact(eq_trans(Keep a Own)(Previous a Own))|].
intros r Present;exact(Retains r (Retained r Present)).
- intros u z v At Key (Iu0 & current & parts & Earlier & SoFar & Gu & Iu & Pu & DirU & SnapU & BufU & Previous & Retained) Do.
destruct(Source u At)as(item & finish & aw & i & addr & value & Addr & Row & Tab & Ord & Item).
destruct(transaction_item_key item finish u bs pl rows n bo arr tx log builder aw i addr value Gu Row Tab Ord Item)as(Fit & Words).
destruct(builder_after_getter false index_body s u z addr buf v (proj1 Ms) At Addr Key Do)
as(getter & mid & pre & last & got & Get & Entry & Arg & Read & A & After & Buf & Alloc & Exit & Cl & Time).
assert(Time0:lower<=clock mid)by(pose proof(reached_return_time _ _ _ _ Get)as E;rewrite Run,Read in E;cbn[snd]in E;lia).
destruct(prior_account_from_peer_for_rows input ctxt s0 k s getter mid bs pl rows n bo arr tx log builder addr nib cell pins lower got D Root Get Nib NL Floor Before Off
ltac:(change(active_block_transaction_tables(state_frame getter)bs pl rows n bo arr tx log builder);rewrite Entry;exact Gu)
ltac:(change(pinned_sources(state_frame getter)tx pins);rewrite Entry;exact Pu) Arg Fit
ltac:(change(transaction_key_words(state_frame getter)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Words) U P Read Time0)as(New & Keep).
assert(Gp:active_block_transaction_tables pre bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame pre)bs pl rows n bo arr tx log builder);rewrite After;exact New).
assert(Pp:pinned_sources pre tx pins).
{ change(pinned_sources(state_frame pre)tx pins);rewrite After;change(pinned_sources mid tx pins).
apply(pinned_sources_frame getter mid tx cell pins);[change(pinned_sources(state_frame getter)tx pins);rewrite Entry;exact Pu|exact(proj1(evaluate_invariants _ _ _ _ Read))|exact Keep]. }

assert(Gg:active_block_transaction_tables getter bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame getter)bs pl rows n bo arr tx log builder);rewrite Entry;exact Gu).
assert(Pg:pinned_sources getter tx pins)by(change(pinned_sources(state_frame getter)tx pins);rewrite Entry;exact Pu).
assert(Q:transaction_key_words getter bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame getter)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Words).
destruct(catalog_prior_account_for_rows input ctxt s0 k s getter mid bs pl rows n bo arr tx log builder addr nib cell pins lower got current directory parts records zones floor buf
D Root Get Nib NL Floor Before Off Gg Pg
(catalog_directory_same_frame (state_frame u) getter current directory parts records zones ltac:(rewrite FrameId;exact Entry) DirU)
(separated_builder_index_same_frame u getter bs pl rows n bo arr tx log builder buf parts records zones Entry Iu)
ltac:(change(catalog_table_snapshot(state_frame getter)current bs pl rows n bo arr tx log builder parts records zones);rewrite Entry;exact SnapU)
FloorHeap NibHeap SpongeHeap Arg Fit Q U P Read Time0)as(h & more & Later & Growth & DirM & SnapM & IxM & ReadWrite).
assert(IndexAt:separated_builder_index pre bs pl rows n bo arr tx log builder buf more records zones)
by(exact(separated_builder_index_same_frame mid pre bs pl rows n bo arr tx log builder buf more records zones After IxM)).
assert(Ip:active_builder_index pre bs pl rows n bo arr tx log builder buf)
by(exact(separated_builder_index_active pre bs pl rows n bo arr tx log builder buf more records zones IndexAt)).
pose proof(reached_trans _ _ _ _ _ _ Root A)as ToAlloc.
assert(LowBs:sourceBase<=w2n bs)by(change(w2n sponge_frontier)with 2701132496 in Floor;unfold sourceBase;lia).
assert(Site:withdrawal_index_alloc_sites pre bs pl rows n bo arr tx log builder cell pins).
{ apply(builder_destination_alloc_sites_for_rows pre bs pl rows n bo arr tx log builder cell pins (path_code _ _ (proj1 M) _ _ ToAlloc) ltac:(change(w2n sponge_frontier)with 2701132496 in Floor;lia) Before Off Gp Pp).
apply(incoming_index_destination pre bs pl rows n bo arr tx log builder buf (path_mapped _ _ _ _ M ToAlloc) Buf ltac:(pose proof(w2n_lt tx);lia) Gp).
exact(active_index_before_allocation pre bs pl rows n bo arr tx log builder buf Ip). }
destruct(active_index_allocation_for_rows start pre last bs pl rows n bo arr tx log builder buf cell pins v M (declaration_base _ _ _ D)
ToAlloc Floor Before Low eq_refl Hi Buf Off Gp Pp Site Alloc)as(End & Frame).
pose proof Gu as(front & _ & _ & Ph & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ph;rewrite (proj1 DirU) in Ph;injection Ph as <-.
assert(Protected:catalog_protected_region more records zones buf 64)
by(exact(catalog_protected_region_after_growth current parts records zones more records zones buf 64 BufU ltac:(lia) Growth)).
destruct(catalog_index_allocation start pre last h directory more records zones bs pl rows n bo arr tx log buf v
M (declaration_base _ _ _ D) ToAlloc LowBs Low Hi Align Buf Gp IndexAt
(catalog_directory_same_frame mid pre h directory more records zones After DirM)
ltac:(change(catalog_table_snapshot(state_frame pre)h bs pl rows n bo arr tx log builder more records zones);rewrite After;exact SnapM)
(proj1 Protected)(proj2 Protected) Alloc)as(top & final & Larger & Extend & DirLast & Tables & Idx & AllocWrite).
assert(Kept:forall a,pinned_word tx cell pins a ->memory z a=memory u a).
{ intros a Own;change(memory(state_frame z)a=memory(state_frame u)a);rewrite Exit,<-Entry;change(memory last a=memory getter a).
rewrite(Frame a Own);change(memory(state_frame pre)a=memory getter a);rewrite After;exact(Keep a Own). }
assert(Im:I(state_frame mid)).
{ apply(ReadI getter mid addr got Get Gg Arg Fit Q Read);now rewrite Entry. }
split;[rewrite Exit;apply(AllocI pre last v A Buf Gp Ip Alloc);now rewrite After|].
exists top,final;split;[lia|split].
+ exact(directory_growth_trans hp h segments records zones more records zones final records zones ltac:(lia)
(directory_growth_trans hp current segments records zones parts records zones more records zones Earlier SoFar Growth) Extend).
+ split;[change(active_block_transaction_tables(state_frame z)bs pl rows n bo arr tx log builder);rewrite Exit;exact End|split].
* exact(separated_builder_index_same_frame last (state_frame z)bs pl rows n bo arr tx log builder buf final records zones
ltac:(rewrite FrameId;exact Exit) Idx).
* split;[exact(pinned_sources_frame u z tx cell pins Pu (proj1(evaluate_invariants _ _ _ _ Do)) Kept)|split].
-- exact(catalog_directory_same_frame last (state_frame z)top directory final records zones ltac:(rewrite FrameId;exact Exit) DirLast).
-- split.
++ change(catalog_table_snapshot(state_frame z)top bs pl rows n bo arr tx log builder final records zones);rewrite Exit;exact Tables.
++ split.
** exact(catalog_protected_region_after_growth h more records zones final records zones buf 64 Protected ltac:(lia) Extend).
** split;[intros a Own;exact(eq_trans(Kept a Own)(Previous a Own))|].
intros r Present;apply(account_write_same_frame last z bs pl rows n bo arr tx log builder Exit).
apply AllocWrite,(account_write_same_frame mid pre bs pl rows n bo arr tx log builder After),ReadWrite.
exact(account_write_same_frame u getter bs pl rows n bo arr tx log builder Entry r (Retained r Present)). }
destruct Result as(It0 & top & more & Grow & Progress & Gt & It & Pt & DirT & Tables & Owned & Kept & Retains).
split;[exact It0|exists top,more];split;[exact Grow|split;[exact Progress|split;[exact Gt|split;[exact It|split;[|exact(conj Tables(conj Kept Retains))]]]]].
exact(catalog_directory_same_frame (state_frame t) t top directory more records zones (eq_sym(FrameId t)) DirT).
Qed.

Theorem initialized_catalog_index_transfer_for_rows input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start index_body s ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->pinned_transaction_rows pins ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
index_item_inputs s bs pl rows n bo arr tx log builder ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_builder_index t bs pl rows n bo arr tx log builder buf more records zones /\
catalog_directory t top directory more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
(forall a,pinned_word tx cell pins a ->memory t a=memory s a) /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut.
exact(proj2(initialized_catalog_index_transfer_invariant input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor (fun _=>True) D Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut I ltac:(intros;exact I) ltac:(intros;exact I) ltac:(intros;exact I))).
Qed.

Theorem initialized_catalog_index_transfer input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start index_body s ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->map fst pins=[24;32;48] ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
index_item_inputs s bs pl rows n bo arr tx log builder ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_builder_index t bs pl rows n bo arr tx log builder buf more records zones /\
catalog_directory t top directory more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
(forall a,pinned_word tx cell pins a ->memory t a=memory s a) /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off.
exact(initialized_catalog_index_transfer_for_rows input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor D Root KB Nib NL Floor Before Low Align Hi (withdrawal_pinned_transaction_rows pins Off)).
Qed.
End Qz1184.

Module Qz1185.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1030 Qzde4 Qz8d5 Qz103a.
Import SourceSemantics.
Import Qz103c Qzde2 Qz103b Qz1054 Qzcdb Qz8d7 Qzcee Qzd14 Qz5d5 Qz44f Qz8e9 Qz23 Qz8b8.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz450 Qz10ce Qz10cf Qz1052 Qz107b Qz8d7.
Import Qz10cd Qz10d3 Qz10bb Qz10d6 Qz10d4 Qz10d7 Qz8e8 Qzab6 Qz1051 Qz629 Qz5ff Qz628 Qz6fe Qzd6e Qz5d5 Qz17c Qzad2 Qz55 Qz6ad.
Import Qz1094 Qz117c Qz10df Qz10e9 Qz8b7.
Import alignment.
Import Qz1184 Qz1157 Qz111f Qz114e Qz116d Qz1180 Qz1136.
Import Qz114c.
Theorem owned_catalog_iteration_index_change input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u z val hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_withdrawals)body ->
reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(system_incorporate_call,en)=(None,fin) ->lower<=clock fin ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x index_body u ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x (w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
active_block_transaction_tables u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->pinned_sources u(w_ts w)pins ->
separated_builder_index u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
active_block_transaction_tables z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
separated_builder_index z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones /\
catalog_directory z top directory more records zones /\
catalog_table_snapshot z top (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) more records zones /\
(forall a,pinned_word (w_ts w)cell pins a ->memory z a=memory u a) /\
retains_account_write u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ Cs _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)builder_key=Some(ValWord buf)).
{ rewrite(withdrawal_reached_builder_key body u _ Ce Full),<-(withdrawal_reached_builder_key body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cm (eq_refl:keeps_key nibble_key after_mpt_calls system_incorporate_call=true) Hit));exact Nib. }
destruct(withdrawal_key_at_merge en bo arr idx w W (initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(Id & First & Last).
destruct W as(frontier & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _).
rewrite <-Id in First.
refine(initialized_catalog_index_transfer input ctxt s0 k u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w) buf nib cell pins lower val
hp directory segments records zones floor D (reached_trans _ _ _ _ _ _ Root Full) Key Ni NL Floor Before ltac:(lia) Align Hi Off G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
exact(iteration_index_item_operand start x u pre (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) buf M (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ B It))) Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia) HH).
-
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia.
Qed.
End Qz1185.

Module Qz1186.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz102b Qz1030 Qz65a Qz673 Qz658.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz102f Qz102d.
Import Qz54 Qz10e4.
Lemma iterator_key_in_table {F}(x item finish:state 64 F)hp row ordinal addr value:
instance_ready x hp row ->table_bytes row=20 ->state_frame item=state_frame x ->
has_word item(strlit "t")(table_address row) ->has_word item(strlit "ordinal")ordinal ->
evaluate(item_body,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->
w2n addr+20<=dimword 64 /\forall a,query_words addr 20 a ->exists b len,instance_segments row b len /\contained_word b len a.
Proof.
intros R Width Entry T I Run.
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(state_frame item)=memaddrs(state_frame x));now rewrite Entry).
pose proof(group_member_source_view x hp row R item Dom ltac:(intros b len a Seg Cell;change(memory(state_frame item)a=memory(state_frame x)a);now rewrite Entry))as Classified.
destruct(classified_item_return item finish (table_address row) ordinal _ _ T I Classified Run)as[Bad|(key & v & Match & Fit & Words)];[discriminate Bad|].
injection Match as A V;subst key;rewrite Width in Fit,Words;exact(conj Fit Words).
Qed.
Lemma known_iterator_table_key {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh row key:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.In row fresh ->
(forall a,query_words key 20 a ->exists b len,instance_segments row b len /\contained_word b len a) ->
transaction_key_words s bs pl rows n bo arr tx log builder key 20.
Proof.
intros B T G Member Cover h xs ys X Y All a Q.
destruct(record_groups_agree s hp h bs tx _ _ old fresh xs ys _ _ B T G X Y All)as(<- & <-).
destruct(Cover a Q)as(b & len & Seg & Cell);exists row,b,len;auto.
Qed.
End Qz1186.

Module Qz1187.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.

Import Qz318.
Section Gate.
Context (gate mark:prog 64->bool) (allowed:funname->bool).

Fixpoint excludes_before_gate p:=
if gate p then true else
negb(mark p) &&
match p with
| Seq x y | If _ x y => excludes_before_gate x && excludes_before_gate y
| While _ x | Dec _ _ _ x => excludes_before_gate x
| DecCall _ _ f _ x => allowed f && excludes_before_gate x
| Call (Some(_,Some(_,(_,x)))) f _ => allowed f && excludes_before_gate x
| Call _ f _ => allowed f
| _ => true
end.

Lemma closed_excludes_before_gate p:
excludes_site mark allowed p=true ->excludes_before_gate p=true.
Proof.
revert p;fix IH 1;intro p;destruct p;
cbn[excludes_site excludes_before_gate];destruct(gate _) eqn:G;try reflexivity;
intros Check;try exact Check;
repeat match goal with
| H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[? ?]
end;
repeat (apply andb_true_iff;split);try assumption;try(now apply IH).
match goal with k:option _ |- _=>destruct k as[[dst [[tag [key body]]|]]|] end;
try assumption;repeat match goal with
| H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[? ?]
end;
repeat (apply andb_true_iff;split);try assumption;apply IH;assumption.
Qed.

Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Lemma exclusion_before_gate_step {F} p (s:state 64 F) q u:
code s=guest_table ->child_run p s q u ->gate p=false ->excludes_before_gate p=true ->
excludes_before_gate q=true.
Proof.
intros C Step;destruct Step;cbn [excludes_before_gate];intros Before;rewrite Before;intros Q;
try exact Q;apply andb_true_iff in Q as[_ Q];try exact Q.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply closed_excludes_before_gate;eapply excluded_body;[exact closed|exact C|eassumption|].
destruct kind as[[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply closed_excludes_before_gate;eapply excluded_body;[exact closed|exact C|eassumption|];apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.

Theorem reaches_through_gate {F} root (start:state 64 F) q u:
code start=guest_table ->excludes_before_gate root=true ->
reached root start q u ->mark q=true ->
exists p s,gate p=true /\reached root start p s /\reached p s q u.
Proof.
intros C Root Run M;assert(Path:excludes_before_gate q=true \/exists p s,gate p=true /\reached root start p s /\reached p s q u).
{ clear M;induction Run as[|p s x y Visit IH Edge];[left;exact Root|].
destruct IH as[Old|(pc & st & G & A & B)].
- destruct(gate p)eqn:G.
+ right;exists p,s;repeat split;try assumption;exact(reached_child _ _ _ _ _ _ (reached_root _ _) Edge).
+ left;exact(exclusion_before_gate_step p s x y (path_code _ _ C _ _ Visit) Edge G Old).
- right;exists pc,st;exact(conj G(conj A(reached_child _ _ _ _ _ _ B Edge))). }
destruct Path as[Check|Path];[|exact Path].
destruct(gate q)eqn:G.
- exists q,u;exact(conj G(conj Run(reached_root _ _))).
- destruct q;cbn[excludes_before_gate]in Check;rewrite G,M in Check;discriminate Check.
Qed.
End Gate.
End Qz1187.

Module Qz1188.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz656 Qz1094 Qz628 Qz657.
Import extra.
Import list.
Import asm.
Import Qz10d8 Qz10da Qz658 Qzef Qze3.
Import Qz1187 Qz651 Qz10df Qz32a Qze78 Qz3b7 Qz10db.
Definition account_vector_site (p:prog 64):=
match p with
| panLang.Call _ f (Var Local k::_)=>bool_decide(k=strlit "addr") &&
existsb(fun g=>bool_decide(f=g))(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])
| _=>false
end.
Definition item_only_calls:=Eval vm_compute in call_closure 5000 [] [strlit "htab_item"].
Definition item_only_name f:=existsb(fun k=>bool_decide(k=f))item_only_calls.
Example account_scan_vector_gate:
forallb(excluded_entry account_vector_site item_only_name)(functions guestAst)=true /\
excludes_before_gate index_binding_marker account_vector_site item_only_name account_scan_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition scan_vector_calls:=Eval vm_compute in call_closure 5000 []
(map strlit["idx_start_account";"u256_eq";"memeq";"get_code";"add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]).
Definition scan_vector_name f:=existsb(fun k=>bool_decide(k=f))scan_vector_calls.
Example account_scan_vector_addr:
forallb(excluded_entry account_vector_site scan_vector_name)(functions guestAst)=true /\
local_path_check(strlit "addr")scan_vector_name scan_index_bind=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma account_scan_index_site {F}(initial x st:state 64 F)p:
code initial=guest_table ->reached Qz1e.entry_call initial account_scan_body x ->
reached account_scan_body x p st ->index_binding_marker p=true ->p=scan_index_bind.
Proof.
intros C Start Visit Mark;assert(A:invokes_name(strlit "idx_start_account")p=true).
{ destruct p;cbn[index_binding_marker]in Mark;try discriminate Mark.
apply bool_decide_spec in Mark;subst;reflexivity. }
assert(In:List.In p(route_sites(strlit "idx_start_account"))).
{ unfold route_sites.
exact(reached_selected (invokes_name(strlit "idx_start_account")) Qz1e.entry_call initial st p C
(reached_trans _ _ _ _ _ _ Start Visit) A). }
destruct account_index_caller_checked as(_ & Only & _).
rewrite Only in In;destruct In as[<-|[]];reflexivity.
Qed.
Theorem account_scan_vector_key_binding {F}(initial x st:state 64 F)p addr:
code initial=guest_table ->reached Qz1e.entry_call initial account_scan_body x ->
reached account_scan_body x p st ->account_vector_site p=true ->has_word st(strlit "addr")addr ->
exists en finish aw i value,
has_word x(strlit "aw")aw /\has_word en(strlit "t")aw /\has_word en(strlit "ordinal")i /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\
state_frame en=state_frame x.
Proof.
intros C Start Visit Mark Key;pose proof(path_code _ _ C _ _ Start)as Cx.
destruct(reaches_through_gate index_binding_marker account_vector_site item_only_name (proj1 account_scan_vector_gate) account_scan_body x p st
Cx (proj2 account_scan_vector_gate) Visit Mark)as(pc & ix & G & A & B).
pose proof(account_scan_index_site initial x ix pc C Start A G)as ->.
assert(K:has_word ix(strlit "addr")addr).
{ unfold has_word in *.
rewrite(checked_local_at_site account_vector_site scan_vector_name (strlit "addr") scan_index_bind ix
(proj1 account_scan_vector_addr)(path_code _ _ Cx _ _ A)(proj2 account_scan_vector_addr)p st B Mark)in Key;exact Key. }
destruct(scoped_scan_index_item_path account_scan_body initial x ix addr iteration_index_scope C Start A K)
as(x' & en & finish & aw & i & value & Back & Aw & T & I & Item & Origin & _).
pose proof(iteration_no_reentry x x' Cx Back)as ->;exists en,finish,aw,i,value;auto.
Qed.
End Qz1188.

Module Qz1189.
Import Base.
Import words.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz656 Qz1094 Qz628 Qz657.
Import extra.
Import list.
Import asm.
Import Qz10d8 Qz10da Qz658 Qzef Qze3.
Import Qz1187 Qz651 Qz10df Qz32a Qze78 Qz3b7 Qz10db.
Import Qz1188 Qz1176 Qz1177.
Definition account_vector_targets: list(funname*prog 64):=
[(strlit "add_balance_change",function_body guestFn_add_balance_change);
(strlit "add_nonce_change",function_body guestFn_add_nonce_change);
(strlit "add_code_change",function_body guestFn_add_code_change);
(strlit "bal_remove_change",function_body guestFn_bal_remove_change)].

Definition scan_vector_origin f body:=
vector_origin_ok f body &&
excludes_site(disallowed_parent(exact_vector_head body)(fun _=>false))(fun _=>true)account_scan_body &&
negb(exact_vector_head body account_scan_body) &&
forallb account_vector_site(route_sites f).
Example scan_vector_origins:
forallb(fun item=>scan_vector_origin(fst item)(snd item))account_vector_targets=true.
Proof. vm_compute;reflexivity. Qed.

Lemma account_vector_first_argument f (vs:list(panSem.v 64)) body ls rt arg:
List.In(f,body)account_vector_targets ->
lookup_code guest_table f (arg::vs)=Some(body,(ls,rt)) ->
FLOOKUP ls(strlit "addr")=Some arg.
Proof.
intros Choices Look.
unfold account_vector_targets in Choices;cbn[List.In]in Choices.
destruct Choices as[E|[E|[E|[E|[]]]]];inversion E;subst f body;clear E;
unfold lookup_code in Look.
all:match goal with H:context[FLOOKUP guest_table ?f] |- _=>
let value:=eval vm_compute in (FLOOKUP guest_table f) in
let Decl:=fresh in assert(Decl:FLOOKUP guest_table f=value)by(vm_compute;reflexivity);
rewrite Decl in Look end.
all:unfold lookup_code in Look;
try (destruct(_ && _)%bool in Look;[|discriminate Look]);inversion Look;subst ls.
all:rewrite FLOOKUP_FUPDATE_LIST;destruct vs as[|a[|b[|c[|d rest]]]];reflexivity.
Qed.

Local Opaque guestAst guest_table account_scan_body Qz1e.entry_call.
Lemma account_vector_call_addr {F}(caller:state 64 F)site f args body ls rt (vals:list(panSem.v 64))addr:
account_vector_site site=true ->calls_here site f args ->List.In(f,body)account_vector_targets ->
extra.OPT_MMAP (eval caller) args=Some vals ->lookup_code guest_table f vals=Some(body,(ls,rt)) ->
FLOOKUP ls(strlit "addr")=Some(ValWord addr) ->has_word caller(strlit "addr")addr.
Proof.
intros Sites Here Target A Look Key.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[<- <-];cbn[account_vector_site]in Sites;try discriminate Sites.
lazymatch type of A with
| extra.OPT_MMAP _ ?es=_=>destruct es as[|first rest];[discriminate Sites|]
end.
destruct first;cbn[account_vector_site]in Sites;try discriminate Sites.
match goal with kind:varkind|-_=>destruct kind;cbn in Sites;try discriminate Sites end.
apply andb_true_iff in Sites as[VarName _];apply bool_decide_spec in VarName;subst.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[v|]eqn:Binding in A;[|discriminate A].
destruct(extra.OPT_MMAP (eval caller) rest)as[tail|]in A;[|discriminate A];injection A as <-.
rewrite(account_vector_first_argument _ _ _ _ _ _ Target Look)in Key;injection Key as ->;exact Binding.
Qed.
Theorem account_scan_vector_item_origin {F}(initial x u:state 64 F) f body addr:
code initial=guest_table ->reached Qz1e.entry_call initial account_scan_body x ->
List.In(f,body)account_vector_targets ->reached account_scan_body x body u ->has_word u(strlit "addr")addr ->
exists en finish aw i value,
has_word x(strlit "aw")aw /\has_word en(strlit "t")aw /\has_word en(strlit "ordinal")i /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\
state_frame en=state_frame x.
Proof.
intros C Start Target At Key.
pose proof scan_vector_origins as Checked;rewrite forallb_forall in Checked;specialize(Checked (f,body) Target).
cbn[fst snd]in Checked;unfold scan_vector_origin,vector_origin_ok in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as(((Origin & Scope) & Off) & Sites).
destruct Origin as((((D & Parents) & _) & _) & Head).
apply negb_true_iff in Off.
pose proof(path_code _ _ C _ _ Start)as Cx.
destruct(reached_incoming (exact_vector_head body)(fun _=>false)(fun g=>bool_decide(g=f)) D Parents account_scan_body x u body Cx Scope Off At Head)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
rewrite(path_code _ _ Cx _ _ Visit)in Look.
assert(Mark:invokes_name f site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
assert(In:List.In site(route_sites f)).
{ unfold route_sites;exact(reached_selected (invokes_name f) Qz1e.entry_call initial caller site C
(reached_trans _ _ _ _ _ _ Start Visit) Mark). }
rewrite forallb_forall in Sites;specialize(Sites site In).
assert(W:has_word caller(strlit "addr")addr)
by(exact(account_vector_call_addr caller site f args body ls rt vals addr Sites Here Target A Look Key)).
exact(account_scan_vector_key_binding initial x caller site addr C Start Visit Sites W).
Qed.

Import Qz10cf Qzd64 Qz1030 Qzd4.
End Qz1189.

Module Qz118a.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz102b Qz1030 Qz65a Qz673 Qz658.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz102f Qz102d.
Import Qz54 Qz10e4.
Import Qz1186 Qz1189 Qz1094.
Theorem account_scan_vector_query {F}(initial x u:state 64 F) f body addr bs pl rows n bo arr tx log builder:
code initial=guest_table ->reached Qz1e.entry_call initial account_scan_body x ->
List.In(f,body)account_vector_targets ->reached account_scan_body x body u ->has_word u(strlit "addr")addr ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
active_block_transaction_tables x bs pl rows n bo arr tx log builder ->
(forall h before after r,
List.Forall2(represents_block_row x bs)(block_rows++[account_index_table])before ->
List.Forall2(represents_block_row x tx)tx_rows after ->
instance_group x h(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(before++after) ->
List.In r after ->gas_cell x tx 16=Word(table_address r) ->table_bytes r=20 ->
exists hp old fresh,List.Forall2(represents_block_row u bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row u tx)tx_rows fresh /\
instance_group u hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) /\List.In r fresh) ->
w2n addr+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder addr 20.
Proof.
intros C Start Target At Key Captured Group Retained.
destruct(account_scan_vector_item_origin initial x u f body addr C Start Target At Key)
as(en & finish & aw & i & value & Aw & Table & Ordinal & Item & Origin).
destruct Group as(hp & old & fresh & Ptr & Align & High & BlockFit & TxFit & Bs & Ts & Bl & Tx & Unique & Groups & Bounds).
set(spec:=Build_record_table 16 20 24 32).
assert(Spec:List.In spec tx_rows)by(right;left;reflexivity).
destruct(row_binding_member x tx tx_rows fresh spec Tx Spec)as(pre & r & post & Cut & ((_ & Slot) & Size & _)).
change(gas_cell x tx 16=Word(table_address r))in Slot;change(table_bytes r=20)in Size.
assert(Name:aw=table_address r)by(pose proof(Captured aw Aw)as Eq;rewrite Slot in Eq;congruence).
assert(InFresh:List.In r fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(In:List.In r(old++fresh))by(apply in_or_app;right;exact InFresh).
destruct(iterator_key_in_table x en finish hp r i addr value (proj1(proj1 Groups r In)) Size Origin
ltac:(now rewrite <-Name) Ordinal Item)as(Fit & Words).
destruct(Retained hp old fresh r Bl Tx Groups InFresh Slot Size)as(top & os & fs & B & Y & All & Member).
split;[exact Fit|exact(known_iterator_table_key u top bs pl rows n bo arr tx log builder os fs r addr B Y All Member Words)].
Qed.
End Qz118a.

Module Qz118b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1030 Qzde4 Qz8d5 Qz103a.
Import SourceSemantics.
Import Qz103c Qzde2 Qz103b Qz1054 Qzcdb Qz8d7 Qzcee Qzd14 Qz5d5 Qz44f Qz8e9 Qz23 Qz8b8.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz450 Qz10ce Qz10cf Qz1052 Qz107b Qz8d7.
Import Qz10cd Qz10bb Qz10d6 Qz10d4 Qz10d7 Qz8e8 Qzab6 Qz1051 Qz629 Qz5ff Qz628 Qz6fe Qzd6e Qz5d5 Qz17c Qzad2 Qz55 Qz6ad.
Import Qz10df Qz10bc Qz1094.
Import Qz1095 Qz10f3 Qz10e9 Qz8b7 Qz10dd Qz64f Qz10d2 Qz10d1 Qz10d0 Qz1097 Qz1032 Qz10d3.
Import alignment.

Import Qz115c Qz1179 Qz1185 Qz114c Qz118a Qz1189 Qzed2 Qz10e4 Qz1159 Qz8f2 Qz1144 Qz111f Qz114e Qz1136 Qz116d Qz1180 Qz1157 Qz54.

Definition withdrawal_scan_regions segments records zones bs tx buf cell:=
catalog_protected_region segments records zones bs 80 /\
catalog_protected_region segments records zones tx 72 /\
catalog_protected_region segments records zones cell 8 /\
catalog_protected_region segments records zones buf 64 /\
catalog_protected_region segments records zones (block_key_address bs) 52.

Lemma withdrawal_scan_regions_grow hp segments records zones more rs zs bs tx buf cell:
directory_growth hp segments records zones more rs zs ->
w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n cell+8<=w2n hp ->
w2n buf+64<=w2n hp ->w2n(block_key_address bs)+52<=w2n hp ->
withdrawal_scan_regions segments records zones bs tx buf cell ->
withdrawal_scan_regions more rs zs bs tx buf cell.
Proof.
intros Grow Bs Tx Cell Buf Code (B & T & C & S & K).
unfold withdrawal_scan_regions in *;repeat first[solve[eapply catalog_protected_region_after_growth;eassumption]|apply conj].
Qed.

Definition withdrawal_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell.

Lemma withdrawal_scan_catalog_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
state_frame t=state_frame s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
exists hp,segments,records,zones;split.
- exact(catalog_directory_same_frame s t hp directory segments records zones Frame Dir).
- split.
+ change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+ split;[|exact(conj Floor(conj Bound Regions))].
exact(separated_builder_index_same_frame s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End Qz118b.

Module Qz118c.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz1149 Qz114a Qz111f Qz1102 Qz676 Qz66f Qz189 Qz5ae Qz16b Qz675 Qz184 Qz159 Qz670 Qz1045 Qz4a Qzd4 Qz1 Qz672 Qz1105.

Open Scope N_scope.

Lemma directory_index_layout {F}(s:state 64 F)hp tab segments records:
builder_index s hp tab 20 24 segments(fun _ p=>records p) ->
exists keys nodes order pos cap,
insertion_table_layout s tab keys nodes order pos 20 24 cap /\
w2n order+(cap+1)*8<=w2n hp /\2<=cap /\
gas_cell s tab 80=Word(n2w cap) /\separated_segments segments tab 24 keys nodes order cap.
Proof.
intros [Empty|(Full & Rows)].
- destruct Empty as(ks & ns & ord & half & Layout & Head & _ & Min & _ & _ & _ & End & Sep).
exists ks,ns,ord,(n2w 0),(2*half).
split;[exact Layout|split;[exact End|split;[lia|split;[|exact Sep]]]].
exact(proj2(Head 80 _ ltac:(auto))).
- destruct Full as(ks & ns & ord & half & pos & next & Sep & ((Layout & Head) & _) & _ & _ & Min & _ & _ & _ & End).
exists ks,ns,ord,pos,(2*half).
split;[exact Layout|split;[exact End|split;[lia|split;[|exact Sep]]]].
exact(proj2(Head 80 _ ltac:(auto))).
Qed.

Theorem directory_read_piece_origin {F}(s t:state 64 F)hp top tab segments more records zones:
catalog_directory s hp tab segments records zones ->
(forall b len,directory_read_piece s hp tab segments records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
forall b len,directory_read_piece t top tab more records zones b len ->
directory_read_piece s hp tab segments records zones b len.
Proof.
intros Dir Keep b len [Table|[Record|(ad & kind & R & Slot & ->)]];[left|right;now left|right;right].
- pose proof Dir as(_ & _ & _ & _ & Index & _).
destruct(directory_index_layout s hp tab segments records Index)
as(ks & ns & ord & pos & cap & Layout & End & Min & Cap & Sep).
assert(HeadPiece:directory_read_piece s hp tab segments records zones tab 88).
{ left;exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep (or_introl(conj eq_refl eq_refl))))))). }
assert(Header:forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off).
{ intros off Off;unfold gas_cell;apply(Keep tab 88 HeadPiece);unfold contained_word.
pose proof(directory_piece_bounds s hp tab segments records zones Dir tab 88 HeadPiece)as(_ & _ & Fit).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Table as(ks' & ns' & ord' & pos' & cap' & Layout' & End' & _ & Cap' & _ & Piece).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
destruct Layout' as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys') & (_ & Nodes') & _ & (_ & Order')).
rewrite (Header 32) in Keys' by lia.
rewrite (Header 40) in Nodes' by lia.
rewrite (Header 48) in Order' by lia.
rewrite (Header 80) in Cap' by lia.
rewrite Keys in Keys';injection Keys' as <-.
rewrite Nodes in Nodes';injection Nodes' as <-.
rewrite Order in Order';injection Order' as <-.
rewrite Cap in Cap';injection Cap' as CapEq.
assert(CapFit:cap<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(CapFit':cap'<dimword 64)by(pose proof(w2n_lt top);lia).
rewrite !N.mod_small in CapEq by lia;subst cap'.
exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep Piece))))).
- exists ad,kind;split;[exact R|split;[|reflexivity]].
assert(Piece:directory_read_piece s hp tab segments records zones ad 40)by(right;left;auto).
unfold gas_cell in *;rewrite <-(Keep ad 40 Piece (ad+n2w(account_list_offset kind))%w).
+ exact Slot.
+ assert(Off:account_list_offset kind<=32)by(destruct kind;cbn;lia).
pose proof(directory_piece_bounds s hp tab segments records zones Dir ad 40 Piece)as(_ & _ & Fit).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz118c.

Module Qz118d.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qz118c Qz114a Qz111f Qzc08 Qz670 Qzc06 Qz107e Qzed2 Qz10e4.

Open Scope N_scope.

Definition catalog_reads_before {F}(s:state 64 F)hp directory segments records zones ceiling :=
(forall b len,directory_read_piece s hp directory segments records zones b len ->w2n b+len<=ceiling) /\
(forall item,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address item)) ->
instance_ready s hp item ->forall b len,instance_segments item b len ->w2n b+len<=ceiling).

Lemma catalog_reads_before_frontier {F}(s:state 64 F)hp directory segments records zones ceiling:
catalog_directory s hp directory segments records zones ->w2n hp<=ceiling ->
catalog_reads_before s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split.
- intros b len Piece;pose proof(directory_piece_bounds s hp directory segments records zones Dir b len Piece)as(_ & _ & End);lia.
- intros item _ (Floor & Width & Stride & Contents) b len Piece.
pose proof(table_contents_segments _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_ & _ & End);lia.
Qed.

Lemma catalog_reads_before_frame {F}(s t:state 64 F)hp top directory segments more records zones ceiling index:
catalog_directory s hp directory segments records zones ->
catalog_reads_before s hp directory segments records zones ceiling ->
(forall b len,directory_read_piece s hp directory segments records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
instance_ready s hp index ->instance_ready t top index ->
catalog_reads_before t top directory more records zones ceiling.
Proof.
intros Dir (Directory & Index) Keep Global Same Old New;split.
- intros b len Piece;apply Directory.
exact(directory_read_piece_origin s t hp top directory segments more records zones Dir Keep b len Piece).
- intros item Name Ready b len Piece.
assert(At:table_address item=table_address index).
{ rewrite Same,Global in Name;now injection Name. }
pose proof(reusable_address_unique t top top item index
(fresh_instance_is_reusable t top item Ready)(fresh_instance_is_reusable t top index New)At)as ->.
exact(Index index Global Old b len Piece).
Qed.
End Qz118d.

Module Qz118e.
Import Base Classical.
Import words.
Import panSem.
Import Qz118d Qz118b Qz114e Qz1180 Qz111f Qz1157 Qz8b7 Qz159 Qz54 Qz1144 Qz1159.

Open Scope N_scope.

Definition withdrawal_catalog_before {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\
catalog_reads_before s hp directory segments records zones ceiling.

Lemma withdrawal_catalog_before_forget {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & _).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.

Lemma withdrawal_catalog_before_seed {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
heap_ptr_at s hp ->w2n hp<=ceiling ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(h & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions) Hp End.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists hp,segments,records,zones.
exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound(conj Regions
(catalog_reads_before_frontier s hp directory segments records zones ceiling Dir End))))))).
Qed.

Lemma withdrawal_catalog_before_same_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
state_frame t=state_frame s ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Same (hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
exists hp,segments,records,zones;split.
- exact(catalog_directory_same_frame s t hp directory segments records zones Same Dir).
- split.
+ change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+ split.
* exact(separated_builder_index_same_frame s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)buf segments records zones Same Ix).
* split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(catalog_reads_before(state_frame t)hp directory segments records zones ceiling).
now rewrite Same.
Qed.
End Qz118e.

Module Qz118f.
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
Import Qz8b7.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd70.
Import Qz10ef Qz114b Qz114a Qz1144 Qz111f Qz1136 Qz1147 Qz1105 Qz1101 Qz1051 Qz17c Qz1103 Qz1104.
Import Qz114d Qz114f Qz114e.
Import Qz1150 Qz118b Qz115a Qz1157 Qz118d Qz118e Qz116d Qz1180 Qz10e4 Qz8f2.

Theorem withdrawal_catalog_owned_record_set_before {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret (external:word 64->N->Prop) ceiling:
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder owns Group (hp & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions & Reads)
Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsFit & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
destruct Snap as(os & fs & B & Y & Gr & Sep).
destruct(catalog_owned_record_set_snapshot s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot
M T K V Fit Query (ExtBounds hp (proj1 Dir)) ExtApart
ltac:(intros xs ys B' Y' Gr';destruct(record_groups_agree s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep) Run)
as(top & more & Grow & Progress & Final & Tables & Retains & Keep & DirKeep).
destruct(catalog_index_owned_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index (proj1 Progress) Run)
as(Index' & h & dest & index & OldHp & NewHp & Name & Same & Old & New).
unfold heap_ptr_at in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as <-.
rewrite(proj1 Final)in NewHp;injection NewHp as <-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(catalog_address_floor_after_growth hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(withdrawal_scan_regions_grow hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia) TxFit ltac:(lia) ltac:(lia) ltac:(lia) Regions).
- apply(catalog_reads_before_frame s t hp top directory parts more records zones ceiling index
Dir Reads (fun b len D a C=>DirKeep b len a D C) Name Same Old New).
Qed.

Theorem withdrawal_catalog_owned_record_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret (external:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _).
pose proof(withdrawal_catalog_before_seed s h bs pl rows n bo arr tx log buf cell directory floor
(w2n h) Catalog Ptr (N.le_refl _))as Before.
destruct(withdrawal_catalog_owned_record_set_before s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret external (w2n h) Group Before Cell Buf Code Member Slot M T K V Fit
Query ExtBounds ExtApart Run)as(Updated & Keep).
exact(conj(withdrawal_catalog_before_forget t bs pl rows n bo arr tx log buf cell directory floor _ Updated)Keep).
Qed.

Theorem withdrawal_catalog_record_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret:
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query Run.
assert(ExtQuery:forall h os fs,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h owns(os++fs) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/False \/
exists q,List.In q(os++fs) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W]. }
exact(proj1(withdrawal_catalog_owned_record_set s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret (fun _ _=>False) Group Catalog Cell Buf Code Member Slot M T K V Fit ExtQuery
ltac:(intros;contradiction) ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction) Run)).
Qed.
End Qz118f.

Module Qz1190.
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

Definition catalog_read_mark (block:bool):prog 64:=
withdrawal_write_call (if block then BlockRead else TransactionRead)(Var Local(strlit "addr"))(Const(n2w 1)).



Theorem catalog_address_read_mark_and_regions {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool) addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then account_index_table else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[account_index_table] else tx_rows).
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,leaf_table_slot s base(record_offset row)(table_address r)).
{ destruct block;cbn[base specs]in *.
- destruct(row_binding_member s bs _ _ row Bl Member)as(xs & r & ys & _ & S & _);exists r;exact S.
- destruct(row_binding_member s tx _ _ row Tr Member)as(xs & r & ys & _ & S & _);exists r;exact S. }
destruct Selected as(r & Slot).
assert(Dest:eval s(writer_field kind)=Some(ValWord(table_address r))).
{ destruct block;cbn[kind base row]in *.
- exact(withdrawal_field_value s "bs" bs 72 (table_address r) Bs Slot).
- exact(withdrawal_field_value s "ts" tx 8 (table_address r) Ts Slot). }
change(evaluate(withdrawal_write_call kind (Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=function_body guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Same:state_frame en=state_frame s)by(reflexivity).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Same Catalog)as Ce.
assert(De:gas_cell en base(record_offset row)=Word(table_address r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a In;rewrite Width in In.
refine(preblock_query_covered bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)
Near ltac:(pose proof(w2n_lt hp);lia) a In). }
assert(Tab:has_word en(strlit "t")(table_address r))by(destruct block;reflexivity).
assert(K:has_word en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:has_word en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(active_record_set en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Keep).
split;[exact Tables|split].
- apply(withdrawal_scan_catalog_frame last (set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
refine(withdrawal_catalog_record_set en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v
Ge Ce Cell Buf Key Member De M Tab K V Fit _ Eval).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W).
- exact Keep.
Qed.

Theorem catalog_address_read_mark_and_words {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool) addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
destruct(catalog_address_read_mark_and_regions s t bs pl rows n bo arr tx log buf cell directory floor block addr
M Group Catalog Cell Buf Key Lo Near Addr Run)as(Tables & Final & Keep).
split;[exact Tables|split;[exact Final|]].
intros a Low Early;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz1190.

Module Qz1191.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz7 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame {F}(s t:state 64 F):state_frame t=state_frame s ->active_catalog s ->active_catalog t.
Proof.
intros Frame (Group & Catalog);split.
- change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame.





Theorem active_catalog_optional_account_observe {F}(s t:state 64 F) addr rv (observe:state 64 F->Prop):
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->active_catalog y /\observe y).
{ intros x y block Map (Tables & Catalog) SeenX Addr Mark.
destruct(catalog_address_read_mark_and_words x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm (AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
destruct(returning_sequence(catalog_read_mark true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me (AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ Returned))as Before.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit (AtFrame u' before Before Ut)(Frames u' before Before SeenU') End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.





Theorem output_active_catalog_optional_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out opt s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(active_catalog_optional_account_observe s t addr rv observe Preserve
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Seen Lo Hi A);[|exact Run].
intros en last v Here (Group & Catalog) SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here (conj Group Catalog) Ct' End SeenEn)].
split.
- exact(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0 & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions).
assert(Geo:forall b len,directory_read_piece en h0 directory parts records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top & Grow & Final & Snapshot & _).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.


End ActiveAccountLookup.
End Qz1191.

Module Qz1192.
Import Qz8b7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Lemma active_withdrawal_journal_frame {F}(s t:state 64 F)pl rows n bo arr idx w builder hp next:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->
heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
withdrawal_global_frame s t ->memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros bs tx log (h & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)
State H Ht Al Span Gl D B W;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof State as(hp0 & a & d & e & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & _ & _ & _ & _ & _ & Sep & Rest).
assert(SepB:=Sep log journal_bytes(or_intror(conj eq_refl eq_refl))).
exists next,old,fresh;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite(Gl(strlit "bs") ltac:(cbn;auto 8));exact Bs|split;[rewrite(Gl(strlit "ts") ltac:(cbn;auto 8));exact Ts|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x [Lo E];apply W;[lia|destruct SepB;unfold bs in *;lia]]|exact Block].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x [Lo E];apply W;unfold tx,log in *;lia]|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(group_older_frame s t hp next _ _ Gr (proj1 Span) D B);intros x Earlier Apart;apply(W x Earlier).
apply(Apart log journal_bytes);left;unfold withdrawal_block_regions;right;right;right;left;right;auto.
Qed.
End Qz1192.

Module Qz1193.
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
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd6 Qz8f Qz8c Qzd4.
Import Qzdd7 Qz679 Qz7.
Import Qzdd8 Qzd6a Qzdd5 Qz4f5 Qz55 Qz64 Qz906.
Import Qzdd9 Qzcdb Qz8d7 Qz8b8 Qze3 Qz8c4.
Import Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qzd4d.
Import SourceSemantics.
Import Qz8e9.
Import Qzab5 Qz4f8.
Definition empty_account_family (f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Example empty_withdrawal_globals:forallb(fun k=>forallb(Qz17c.entry_ok k empty_account_family)(functions guestAst)&&keeps_key k empty_account_family empty_sender_call)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz1192 Qzd64.
Theorem withdrawal_empty_active {F}(start s t:state 64 F)bo arr idx w pl rows n builder:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->evaluate(empty_sender_call,s)=(None,t) ->active_block_transaction_tables t (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M Base Site St Group Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(empty_sender_call,s)Site eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms ltac:(exists hp;split;[exact Hp|lia]) Body)as(other & Pn & Size & Bound).
assert(Pt':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Pn).
unfold heap_ptr_at in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(active_withdrawal_journal_frame s t pl rows n bo arr idx w builder hp next Group St Hp Pt Align (conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,s)(proj1 Ms) Check _ _ Run).
- intros x Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
Qed.
End Qz1193.

Module Qz1194.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz118b Qzd64 Qz8b7 Qz1182 Qz114b Qz114a Qz1156 Qz1136 Qzddb Qzd60 Qzd5e Qzd5d Qzc09 Qzc08 Qz670 Qzc06 Qz1180 Qz111f Qz107e Qz1157 Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz2ac Qze3 Qz159 Qz4f Qz8de Qz1 Qz118d Qz118e.
Open Scope N_scope.

Theorem active_catalog_older_frame_before {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group (h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,OldHp;rewrite OldHp in H;injection H as <-.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsEnd & TxEnd & _ & _ & _ & _ & _ & Gr & Range).
unfold heap_ptr_at in Ptr;rewrite OldHp in Ptr;injection Ptr as <-.
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx bs 80)
by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Part a (Lo & End).
destruct(directory_piece_bounds s hp directory parts records zones Dir b len Part)as(Begin & _ & Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Names;right;right;right;left;reflexivity).
split.
- exact(active_table_frame s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+ refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M Dom Byte NewHp
(proj1 Span)(or_introl eq_refl) _ _).
* apply Names;right;right;left;reflexivity.
* exact DirectoryKeep.
+ split.
* refine(proj1(catalog_snapshot_after_growth s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones
Snap (directory_growth_refl _ _ _ _) (proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _)).
-- split;[exact Dom|intros a (L & R);apply Words;lia].
-- split;[exact Dom|intros a (L & R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg (Lo & End).
destruct(proj1(proj1 All r Mem))as(Base & Width & Wide & Live).
destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
* split.
-- exact(separated_index_older_frame s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix hp os fs OldHp Block Tx Full)as(index & Global & _ & _ & Ready & _).
apply(catalog_reads_before_frame s t hp top directory parts parts records zones ceiling index
Dir Reads DirectoryKeep Global IndexName Ready).
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Content
(proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg (Lo & End).
destruct(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
Qed.

Theorem active_catalog_older_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group Catalog OldHp NewHp Align Span Dom Byte Words Names.
pose proof(withdrawal_catalog_before_seed s hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Catalog OldHp (N.le_refl _))as Before.
destruct(active_catalog_older_frame_before s t hp top bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) M Group Before OldHp NewHp Align Span Dom Byte Words Names)as(Updated & Bound).
exact(conj Updated(withdrawal_catalog_before_forget t bs pl rows n bo arr tx log buf cell directory floor _ Bound)).
Qed.

Import Qz4f8 Qz679 Qz455 Qz2f2 Qz31e Qz197 Qzab5 Qz1193 Qz109b Qz54 Qz44f Qz17c Qzddd.
Example empty_catalog_globals:
forallb(fun k=>forallb(Qz17c.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family empty_sender_call)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_empty_account_heap_frame {F}(start s t:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start empty_sender_call s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n hp ->
evaluate(empty_sender_call,s)=(None,t) ->
exists top,table_heap_frame s t hp top /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B At Ptr A Limit Front Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Range:heap_in_range s).
{ exists hp;split;[exact Ptr|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Limit;
assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Limit A)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) B (source_release_marks start M B)
(empty_sender_call,s)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & P & _ & _ & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")_ Run)
as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look.
destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms
ltac:(exists hp;split;[exact Ptr|lia]) Body)as(other & Q & Size & Upper).
assert(Q':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Q).
unfold heap_ptr_at in Q',P;rewrite Q' in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).

assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C & Key).
exact(run_keeps_key _ _ C (empty_sender_call,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(empty_sender_call_frame s t hp Ms Ptr Limit Run);lia.
Qed.

Theorem returning_empty_account_catalog {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start empty_sender_call s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n sponge_frontier<=w2n bs ->evaluate(empty_sender_call,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M B At Group Catalog Front Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & _).
destruct(returning_empty_account_heap_frame start s t hp M B At Ptr A Limit ltac:(lia) Run)
as(top & [Old New Align Span _ _ Domain Byte Keep] & Names).
exact(active_catalog_older_frame s t hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M At) Group Catalog Old New Align Span Domain Byte (fun a _ H=>Keep a H) Names).
Qed.
End Qz1194.

Module Qz1195.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz64 Qz1190 Qz118b Qz117f Qz1182 Qzddd Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).

Theorem output_active_catalog_account_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_get_account) s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site,Witness.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(output_active_catalog_optional_observe bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere (AtFrame s en eq_refl W) CatalogFloor Front Lo Hi eq_refl U P
Preserve (Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At)) Get TimeZ)as(Z & SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(declaration_base _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(returning_empty_account_catalog start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root
(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia) Call)as(top & Fr & _).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[intros a Low Early;exact(Keep a ltac:(lia))|exact SeenB].
Qed.


End ActiveAccountLookup.
End Qz1195.

Module Qz1196.
Import Qz8b7.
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
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Theorem active_code_region_operand {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret (a:word 64):
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall base bytes,
withdrawal_block_regions bs pl rows n log bo arr builder tx base bytes ->contained_word base bytes a ->
(w2n a+8<=w2n buf \/ w2n buf+52<=w2n a) ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run base bytes Region Own Apart.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a) Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as(Gm & Keep).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
rewrite Mem,(Keep base bytes a (or_introl Region) Own).
change(memory z a=memory s a);rewrite(Around a Apart);exact(f_equal(fun pair=>fst pair a)Before).
Qed.

Theorem active_code_operand {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret (a:word 64):
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run Low High.
eapply(active_code_region_operand s t bs pl rows n bo arr tx log builder ret a M G Buf Lo Floor Run (n2w 88)(w2n bs+80-88)).
- unfold withdrawal_block_regions;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n a+8<=w2n buf);lia.
Qed.
End Qz1196.

Module Qz1197.
Import Base.
Import panLang.
Import panSem.
Import Qz81 Qze0 Qzfc Qz5 Qz31e.
Section Prefix.
Variable mark:prog 64->bool.
Definition cut_image p q:=p=q \/ q=before_mark mark p.
Lemma cut_child {F} p q (s t:state 64 F) a:cut_image p q ->child_run q s a t ->
exists b,child_run p s b t /\cut_image b a.
Proof.
intros [->| ->] Step;[exists a;split;[exact Step|left;reflexivity]|].
destruct p;cbn [before_mark] in Step;
match type of Step with context[if ?cond then _ else _]=>destruct cond eqn:Test end;
try solve[inversion Step];try solve[exists a;split;[exact Step|left;reflexivity]].
all:inversion Step;subst;try first[
eexists;split;[eapply dec_run;eassumption || reflexivity|right;reflexivity]|
eexists;split;[apply seq_left_run|left;reflexivity]|
eexists;split;[eapply seq_right_run;eassumption|right;reflexivity]|
eexists;split;[eapply bound_run;eassumption|left;reflexivity]|
eexists;split;[eapply continuation_run;eassumption || reflexivity|right;reflexivity]].

Qed.
Lemma cut_call p q f args:cut_image p q ->calls_here q f args ->calls_here p f args.
Proof.
intros [->| ->] Call;[exact Call|];destruct p;cbn [before_mark] in Call;
match type of Call with context[if ?cond then _ else _]=>destruct cond end;exact Call || contradiction.
Qed.
Theorem reached_cut_call {F} root (start s:state 64 F) p u q f args:
reached root start p s ->reached (before_mark mark p) s q u ->calls_here q f args ->
exists site,reached root start site u /\calls_here site f args.
Proof.
intros Orig R.
assert(Images:exists site,reached root start site u /\cut_image site q).
{ induction R as[|a v b t At (site & Path & Rel) Step].
- exists p;split;[exact Orig|right;reflexivity].
- destruct(cut_child _ _ _ _ _ Rel Step)as(next & Edge & More).
exists next;split;[eapply reached_child;eassumption|exact More]. }
destruct Images as(site & Path & Rel);intro Call;exists site;split;[exact Path|exact(cut_call _ _ _ _ Rel Call)].
Qed.
End Prefix.
End Qz1197.

Module Qz1198.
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
Import Parameters.
Import alignment.
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz81 Qze1 Qz5ff Qz1e Qz54.
Import Qz62d Qz378 Qz640 Qz63e Qz6a4 Qz676 Qz66f Qz675 Qz670 Qz672 Qz5ad Qz682 Qz68b Qz68f Qz662 Qz158.
Import Qz10f5 Qz105e Qz1044 Qz115e Qz18 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The builder storage-table invariant: the table is protected from a set of heap regions
   (the saved packet, every row's list header, every list's data block), and each row's value
   is a list whose header region is protected. *)
Definition storage_table_state {F}(s:state 64 F) heap tab(regions:word 64->N->Prop):=
empty_owned_table s heap tab 32 32 regions \/
(owned_heap_table s heap tab 32 32(separated_segments regions tab 32) /\
owned_terminal_table s tab(n2w 32*n2w 8)%w(fun l=>regions l 24)).
Definition regions_below(regions:word 64->N->Prop)(heap:word 64):=
forall base bytes,regions base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap.
Definition list_data_owned {F}(s:state 64 F) out(regions:word 64->N->Prop):=
forall l data used slots,regions l 24 ->separated_builder_list s out l data used slots 40 ->regions data(slots*40).







(* The invariant at the remove_storage_write lookup gives removal_table_sites. *)






(* Growth: htab_set(t, key, l) keeps the invariant when the stored list header is protected. *)
End Qz1198.

Module Qz1199.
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
Import Parameters.
Import alignment.
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz14e Qz150.
Import Qz6a4 Qz676 Qz66f Qz675 Qz670 Qz672 Qz5ad Qz68b Qz683 Qz68f Qz693 Qz189 Qz5ae Qz5a4 Qz1198.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* Allocation above the heap pointer: memory below it is unchanged, and blocks allocated at or
   above it can join the protected regions. *)

Lemma widen_segments {F}(s:state 64 F) tab ks ns ord pos size stride cap(heap:word 64)(R R':word 64->N->Prop):
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
separated_segments R tab stride ks ns ord cap ->(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->
separated_segments R' tab stride ks ns ord cap.
Proof.
intros L E S W b len Rb;destruct(W b len Rb)as[Old|High];[exact(S b len Old)|].
pose proof(table_segments_fit s tab ks ns ord pos size stride cap heap L E)as Fit.
unfold table_outside_segment,segment_apart.
pose proof(Fit tab 88 (or_introl(conj eq_refl eq_refl))).
pose proof(Fit ks((cap+1)*stride)(or_intror(or_introl(conj eq_refl eq_refl)))).
pose proof(Fit ns((cap+1)*32)(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))).
pose proof(Fit ord((cap+1)*8)(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))).
repeat split;right;lia.
Qed.
End Qz1199.

Module Qz119a.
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
Import Parameters.
Import alignment.
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159.
Import Qz378 Qz1044 Qz1045 Qz10f4 Qzfe7 Qz10f5 Qz105e Qzfe9 Qz1198 Qz1199.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* lst_new(40, 2) in add_storage_write: the fresh header and data block join the protected regions. *)
Definition new_list_regions(R:word 64->N->Prop)(l data:word 64):word 64->N->Prop:=
fun b len=>R b len \/(b=l /\len=24) \/(b=data /\len=2*40).

Lemma vector_words_below {F}(s t:state 64 F) l data used slots:
w2n l+24<=dimword 64 ->(forall a,w2n a+8<=w2n l+24 ->memory t a=memory s a) ->
vector_words t l data used slots ->vector_words s l data used slots.
Proof.
intros Room Same(V0 & V8 & V16);unfold vector_words,gas_cell in *.
rewrite !Same in V0,V8,V16 by(rewrite frame_slot_offset by lia;lia);auto.
Qed.
End Qz119a.

Module Qz119b.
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
Import Parameters.
Import alignment.
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz14e Qz150.
Import Qz378 Qz1044 Qz1045 Qz1048 Qz112a Qz10f5 Qz105e Qz110e.
Import Qz6a4 Qz676 Qz66f Qz675 Qz670 Qz672 Qz5ad Qz68b Qz683 Qz68f Qz693 Qz189 Qz5ae Qz5a4 Qz158 Qz16b Qz184 Qz1198 Qz1199 Qz119a.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* Protected regions are pairwise equal or apart, and steps may change memory inside them. *)
Definition regions_disjoint(R:word 64->N->Prop):=forall b len b' len',R b len ->R b' len' ->
(b=b' /\len=len') \/segment_apart b len b' len'.
Definition outside_regions(R:word 64->N->Prop)(a:word 64):=forall b len,R b len ->outside_bytes a b len.

Lemma apart_outside b len seg sl(a:word 64):
segment_apart b len seg sl ->w2n seg<=w2n a ->w2n a+8<=w2n seg+sl ->outside_bytes a b len.
Proof. unfold segment_apart,outside_bytes;lia. Qed.

Lemma empty_header_frame {F}(s t:state 64 F)(hp stop tab:word 64) size stride owns:
empty_owned_table s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n tab+88 ->memory t a=memory s a) ->empty_owned_table t stop tab size stride owns.
Proof.
intros(ks & ns & ord & h & Layout & Head & Empty & Min & Ak & An & Ao & End & Sep) Grows Dom Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Cell:forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off).
{ intros off O;unfold gas_cell;apply Same;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia. }
assert(Slot:forall off v,off<=80 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v O [D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout) as Range;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold root_known_empty;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.

(* storage_state_frame_extend where memory may also change inside the protected regions. *)



Ltac hcw In:=first[cbn in In;lia|change(dimword 64)with 18446744073709551616;lia].
Lemma header_cells_word(l:word 64) off:off<=16 ->w2n l+24<=dimword 64 ->w2n(l+n2w off)%w=w2n l+off.
Proof. intros O R;apply frame_slot_offset;lia. Qed.

Lemma vector_words_kept {F}(s t:state 64 F) l data used slots:
w2n l+24<=dimword 64 ->(forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->
vector_words t l data used slots ->vector_words s l data used slots.
Proof.
intros Room Same(V0 & V8 & V16);unfold vector_words,gas_cell in *.
rewrite !Same in V0,V8,V16 by(cbn;auto);auto.
Qed.

Lemma vector_words_unique {F}(t:state 64 F) l data used slots data' used' slots':
vector_words t l data used slots ->vector_words t l data' used' slots' ->w2n data'+slots'*40<=dimword 64 ->
slots<dimword 64 ->data'=data /\slots'=slots.
Proof.
intros(A0 & _ & A16)(B0 & _ & B16) Fit Small;rewrite A0 in B0;rewrite A16 in B16.
injection B0 as ->;split;[reflexivity|].
apply(f_equal(fun w=>match w with panSem.Word x=>w2n x end))in B16;cbn beta iota in B16.
rewrite !w2n_n2w in B16;rewrite !N.mod_small in B16 by lia;lia.
Qed.

(* lst_upsert_idx on a protected storage list keeps the table state, the region bounds,
   disjointness and list ownership; growth adds the new data block. *)
Definition upsert_regions(R:word 64->N->Prop)(heap base:word 64) slots:word 64->N->Prop:=
fun b len=>R b len \/(b=base /\len=slots*40 /\w2n heap<=w2n base).



Lemma new_list_disjoint R heap data:
regions_disjoint R ->regions_below R heap ->w2n heap+24<=w2n data ->regions_disjoint(new_list_regions R heap data).
Proof.
intros Disj Below Head b len b' len' Hb Hb'.
destruct Hb as[Hb|[(-> & ->)|(-> & ->)]];destruct Hb' as[Hb'|[(-> & ->)|(-> & ->)]];
try(left;split;reflexivity);try exact(Disj _ _ _ _ Hb Hb');unfold segment_apart.
all:try(destruct(Below _ _ Hb));try(destruct(Below _ _ Hb'));lia.
Qed.

(* htab_set keeps list ownership: every list header lies in an unchanged protected region. *)
Lemma insert_list_data {F}(s t:state 64 F) out R heap:
regions_below R heap ->list_data_owned s out R ->
(forall base bytes a,R base bytes ->contained_word base bytes a ->memory t a=memory s a) ->list_data_owned t out R.
Proof.
intros Below Data Keep l data used slots Rl(V & Rest).
destruct(Below l 24 Rl)as(_ & _ & L3);pose proof(w2n_lt heap)as Hh.
apply(Data l data used slots Rl);split;[|exact Rest].
assert(B3:w2n l+24<=dimword 64)by lia.
apply(vector_words_kept s t l data used slots B3);[|exact V].
intros off In;apply(Keep l 24 _ Rl);unfold contained_word;rewrite header_cells_word by hcw In;cbn in In;lia.
Qed.
End Qz119b.

Module Qz119c.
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
Import Parameters.
Import alignment.
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159.
Import Qz378 Qz1044 Qz1045 Qz10f5 Qz105e Qzfe7 Qz10f9 Qz662 Qz670.
Import Qz1198 Qz1199 Qz119a Qz119b.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The bundled builder storage invariant for one account storage table. *)
Definition lists_formed {F}(s:state 64 F) out(R:word 64->N->Prop):=
forall l,R l 24 ->exists data used slots,separated_builder_list s out l data used slots 40.
Definition storage_builder_inv {F}(s:state 64 F) heap tab R out:=
storage_table_state s heap tab R /\regions_below R heap /\list_data_owned s out R /\regions_disjoint R /\
lists_formed s out R /\R out 96 /\heap_ptr_at s heap /\aligned 3 heap /\w2n heap<=w2n heap_limit.

Lemma sep_list_kept {F}(s t:state 64 F) out l data used slots:
w2n l+24<=dimword 64 ->(forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->
separated_builder_list s out l data used slots 40 ->separated_builder_list t out l data used slots 40.
Proof.
intros Room Same(V & Rest);split;[|exact Rest].
apply(vector_words_kept t s l data used slots Room);[intros off In;symmetry;exact(Same off In)|exact V].
Qed.

Lemma header_contained(l:word 64) off:List.In off[0;8;16] ->w2n l+24<=dimword 64 ->contained_word l 24(l+n2w off)%w.
Proof. intros In Room;unfold contained_word;rewrite header_cells_word by hcw In;cbn in In;lia. Qed.













(* A single-word write inside a protected block that is not a list header (the e+8 store). *)
End Qz119c.

Module Qz119d.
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
Import Parameters.
Import alignment.
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz81.
Import Qz378 Qz670 Qz672 Qz6a4 Qz676 Qz189 Qz10f7 Qz10f5.
Import Qz1198 Qz119b Qz119c.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The protected-region facts of storage_builder_inv that do not mention a table. *)
Definition storage_regions_inv {F}(s:state 64 F) heap R out:=
regions_below R heap /\list_data_owned s out R /\regions_disjoint R /\lists_formed s out R /\R out 96 /\
heap_ptr_at s heap /\aligned 3 heap /\w2n heap<=w2n heap_limit.




(* A fresh table above every protected region is protected from all of them. *)



(* htab_new(32, 8) at the heap pointer, as in bal_ensure_account: the new table carries the invariant. *)
End Qz119d.

Module Qz119e.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1045 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119b Qz119c.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* bal_list_remove_idx keeps heap_ptr: its only callee is memcpy. *)
Definition remove_callee f:=bool_decide(f=strlit "memcpy").
Example remove_keeps_heap:
forallb(Qz17c.entry_ok(strlit "heap_ptr")remove_callee)(functions guestAst)=true /\
keeps_key(strlit "heap_ptr")remove_callee(function_body guestFn_bal_list_remove_idx)=true.
Proof. vm_compute;split;reflexivity. Qed.

(* bal_list_remove_idx(sl.1, 40, idx) on a protected storage list keeps the invariant. *)
End Qz119e.

Module Qz119f.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f Qz500 Qz593 Qz151.
Import Qz530 Qz52d Qz507 Qz52f.
Import Qzea5 Qzec3 Qz677 Qz187 Qz150 Qz683.

(* A pool-reused leaf receives the inserted value at +8. *)
Theorem recycled_leaf_value {F}(s t:state 64 F) tab free successor next size stride keys nodes order pos cap value ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab free next cap stride ->free<>n2w 0 ->valid_field s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes free(n2w 8))=value.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n heap_limit)with 2952790016 in RoomO.
rewrite leaf_allocation_code in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
destruct(Head 72 free(or_introl eq_refl))as(Fd & Fv).
destruct(allocate_free_node_head entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz & Changed).
destruct(allocate_free_node_result entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> & Outside).
assert(Cp:code pre=guest_table)by(change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->leaf_table_slot s tab off w ->leaf_table_slot pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
exact(constructed_leaf_value pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(bind_same _ _ _)Vp Ready Tail).
Qed.

(* htab_new_leaf from the pool keeps allocated_terminals: the reused node gets the leaf tag and an
   owned value, and no other node changes. *)
Theorem recycled_leaf_terminals {F}(s t:state 64 F) tab free successor next size stride keys nodes order pos cap(w:word 64) ret owns:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
node_header s tab free next cap stride ->free<>n2w 0 ->valid_field s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->
w2n next<=cap+1 ->insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s nodes(n2w(size*8))next owns ->allocated_terminals t nodes(n2w(size*8))next owns.
Proof.
intros M T V Own Head Nonzero Link Ix P Nx Layout0 Run Alloc i v I Tag Val.
destruct(classical_dec(i=free))as[->|Ne].
- unfold node_link in Val;rewrite(recycled_leaf_value s t tab free successor next size stride keys nodes order pos cap _ ret M T V Head Nonzero Link Ix P Layout0 Run)in Val.
injection Val as <-;exact Own.
- destruct(recycled_leaf_old_records s t tab free successor next size stride keys nodes order pos cap _ ret M T V Head Nonzero Link Ix P Layout0 Run)as(Old & _).
unfold node_link in Tag,Val;rewrite Old in Tag,Val by(first[lia|exact Ne]).
exact(Alloc i v I Tag Val).
Qed.
End Qz119f.

Module Qz11a0.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz159.
Import Qz14e Qz153 Qz8c8 Qz6ed Qz6f0 Qz6f1 Qz6f4 Qz6f5 Qzd82 Qzd86 Qz866 Qzd91 Qz863 Qzd8a.

Open Scope N_scope.

(* Live leaves' value words (node+8) satisfy owns. *)



Lemma node_offsets_distinct nodes(x y:word 64) o1 o2:
o1<32 ->o2<32 ->o1<>o2 ->node_field_word nodes x(n2w o1)<>node_field_word nodes y(n2w o2).
Proof.
intros A B D Hit;apply(f_equal low_five)in Hit;unfold node_field_word in Hit.
rewrite !low_five_add,!low_five_stride,!low_five_nat in Hit.
rewrite N.add_0_l,!(N.mod_small _ 32)in Hit by lia.
set(c:=low_five nodes)in *;assert(c<32)by(unfold c,low_five;apply N.mod_lt;lia).
pose proof(N.div_mod(c+o1)32 ltac:(lia));pose proof(N.div_mod(c+o2)32 ltac:(lia)).
assert((c+o1)/32<=1)by(apply N.div_le_upper_bound;lia).
assert((c+o2)/32<=1)by(apply N.div_le_upper_bound;lia).
lia.
Qed.

Lemma node_index_injective nodes(x y:word 64) o cap:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n x<=cap ->w2n y<=cap ->o<32 ->
node_field_word nodes x(n2w o)=node_field_word nodes y(n2w o) ->x=y.
Proof.
intros Room X Y O E;apply(f_equal w2n)in E.
assert(Ow:w2n(n2w o:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]).
rewrite !(bounded_node_field nodes _ _ cap)in E by assumption.
apply word_eq_w2n;lia.
Qed.

Lemma header_not_node tab nodes order cap off(x:word 64) o:
array_ranges tab nodes order cap ->off<88 ->w2n x<=cap ->o<32 ->(tab+n2w off)%w<>node_field_word nodes x(n2w o).
Proof.
intros(TR & NR & OR) Off X O E;apply(f_equal w2n)in E.
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia).
rewrite(bounded_node_field nodes _ _ cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia|rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]]).
lia.
Qed.

Lemma order_word_w2n order(i:word 64) cap:
w2n order+(cap+1)*8<=dimword 64 ->w2n i<=cap ->w2n(order_slot order i)=w2n order+w2n i*8.
Proof.
intros Room I;unfold order_slot,word_add,word_mul;rewrite !w2n_n2w.
change(w2n(n2w 8:word 64))with 8.
change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;reflexivity.
Qed.

Lemma order_not_node tab nodes order cap(j x:word 64) o:
array_ranges tab nodes order cap ->w2n j<=cap ->w2n x<=cap ->o<32 ->order_slot order j<>node_field_word nodes x(n2w o).
Proof.
intros(TR & NR & OR) J X O E;apply(f_equal w2n)in E.
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
rewrite(order_word_w2n order j cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia]).
rewrite(bounded_node_field nodes _ _ cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia|rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]]).
rewrite w2n_n2w,N.mod_small in E by(change(o<18446744073709551616);lia).
lia.
Qed.

Lemma prepared_node0 m tab leaf nodes order cap(x:word 64):
load_table m tab 40=nodes ->load_table m tab 48=order ->array_ranges tab nodes order cap ->w2n x<=cap ->
w2n(lookup_word m nodes leaf 16)<=cap ->
prepared_delete m tab leaf(node_field_word nodes x(n2w 0))=m(node_field_word nodes x(n2w 0)).
Proof.
intros N40 N48 R X Pos.
unfold prepared_delete;cbv zeta;rewrite N40.
rewrite put_away by(intro E;exact(header_not_node tab nodes order cap 24 x 0 R ltac:(lia) X ltac:(lia)(eq_sym E))).
unfold shuffled_from_input,shuffled_memory;cbv zeta;rewrite N48.
destruct(bool_decide _);[reflexivity|].
rewrite put_away by(intro E;exact(node_offsets_distinct nodes x _ 0 16 ltac:(lia) ltac:(lia) ltac:(lia) E)).
rewrite put_away by(intro E;exact(order_not_node tab nodes order cap _ x 0 R Pos X ltac:(lia)(eq_sym E))).
reflexivity.
Qed.

(* A successful delete of leaf never writes a surviving leaf's value word. *)
End Qz11a0.

Module Qz11a1.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qz119f Qz683 Qz68b Qz11a0 Qz678 Qzec8.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The root store at tab+56 of publish_leaf never writes a node word. *)
Lemma publish_leaf_terminals {F}(s t:state 64 F) tab ks ns ord pos size stride cap idx bits next owns ret:
has_word s(strlit "t")tab ->has_word s(strlit "nl")idx ->insertion_table_layout s tab ks ns ord pos size stride cap ->w2n next<=cap+1 ->
evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s ns bits next owns ->allocated_terminals t ns bits next owns.
Proof.
intros T I Lay Max E Alloc;pose proof Lay as(R & _).
destruct(return_after_store _ _ _ _ _ _ E)as(u & Put & End).
destruct(stored_word _ _ _(Var Local(strlit "nl"))_ _(increment_eval _ _ _(n2w 56)T)I Put)as(_ & _ & Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ Eu;subst t|discriminate End].
intros i v Ii Tag Val;unfold node_link in Tag,Val;change(memory(empty_locals u))with(memory u)in Tag,Val.
assert(Ic:w2n i<=cap)by lia.
rewrite Other in Tag by(intro Eq;exact(header_not_node tab ns ord cap 56 i 24 R ltac:(lia) Ic ltac:(lia)(eq_sym Eq))).
rewrite Other in Val by(intro Eq;exact(header_not_node tab ns ord cap 56 i 8 R ltac:(lia) Ic ltac:(lia)(eq_sym Eq))).
exact(Alloc i v Ii Tag Val).
Qed.

(* The recycled first-insert arm keeps allocated_terminals at the unchanged frontier. *)
Theorem recycled_arm_terminals {F}(s t:state 64 F)r next i rest w ret owns:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s ns(n2w(size*8))next owns ->allocated_terminals t ns(n2w(size*8))next owns.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Max M T V Own Run Alloc.
pose proof Pool as(_ & _ & All & Link & _);inversion All as[|? ? [Inside _] _];subst.
pose proof Layout as(R & _).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Inside;change(0<0<w2n next)in Inside;lia).
assert(B:w2n i<=cap)by lia.
assert(Acc:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Align R B)]).
assert(Cap:2<=cap)by lia.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as <- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(recycled_leaf_layout entry z tab i(pool_head rest)next size stride ks ns ord(n2w 0)cap(Word w)val M eq_refl eq_refl Head Nz Acc B ltac:(change(0<cap);lia) Layout Call)
as(-> & _ & _ & Layz).
pose proof(recycled_leaf_terminals entry z tab i(pool_head rest)next size stride ks ns ord(n2w 0)cap w _ owns M eq_refl eq_refl Own Head Nz Acc B ltac:(change(0<cap);lia) ltac:(lia) Layout Call Alloc)as Leafed.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
exact(publish_leaf_terminals pre u tab ks ns ord _ size stride cap i _ next owns ret(bind_other s(strlit "nl")(ValWord i)(strlit "t")tab ltac:(discriminate)T)(bind_same _ _ _) Layz ltac:(lia) Tail Leafed).
Qed.

(* htab_set on an empty table with a nonempty pool: the find_leaf miss, then the recycled arm. *)
Theorem recycled_empty_terminals {F}(s t:state 64 F)r next i rest w ret owns:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
root_known_empty s tab ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s ns(n2w(size*8))next owns ->allocated_terminals t ns(n2w(size*8))next owns.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Max M T V Own Empty Run Alloc.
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
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(ValWord w)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[res|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab i next cap stride)by(unfold node_header,gas_cell;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab ks ns ord(n2w 0)size stride cap)by(change(insertion_table_layout z tab ks ns ord(n2w 0)size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
assert(Pool0:free_node_pool st0 tab ns next(fun _=>False)(i::rest))by(exact(pool_memory_frame s st0 _ _ _ _ _ Mem Dom Pool)).
assert(Alloc0:allocated_terminals st0 ns(n2w(size*8))next owns)by(unfold allocated_terminals,node_link;change(memory st0)with(memory z);rewrite Mem;exact Alloc).
exact(recycled_arm_terminals st0 fin r next i rest w ret owns Low Align Layout0 Head0 Pool0 Max(mapped_preserved _ entry _ _ Call M)T0 V0 Own R Alloc0).
Qed.

(* Valued htab_set on an empty reusable table: the new leaf's value word is owned. *)
Theorem empty_set_terminals {F}(s t:state 64 F)hp r w ret owns:
let tab:=table_address r in let bits:=(n2w(table_bytes r)*n2w 8)%w in
reusable_instance_ready s hp r ->root_known_empty s tab ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->owned_terminal_table s tab bits owns ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owned_terminal_table t tab bits owns.
Proof.
intros tab bits (Base & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape) Empty M T V Own Owned Run.
unfold tab in *.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z & _)|(_ & root & tag & Index & _)];[exact Z|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Top & _) & _);unfold root_known_empty in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite <-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct Owned as(ns0 & next0 & S40 & S64 & Rows).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as H64.
destruct Ns as[_ N40];destruct S40 as[_ A40];rewrite N40 in A40;injection A40 as <-.
destruct H64 as[_ N64];destruct S64 as[_ A64];rewrite N64 in A64;injection A64 as <-.
unfold bits in Rows|-*;rewrite word_mul_n2w in Rows|-*.
destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold pool_balance in Bal;change(w2n next=1)in Bal;rewrite <-(n2w_w2n next),Bal;reflexivity);subst next.
assert(Fresh:table_contents s hp tab(table_bytes r)(table_stride r)(table_arrays_at r)).
{ split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;exact(conj Lay(conj Head Empty))]]]]]. }
destruct(fresh_first_linked_set s t r hp(Word w)ret Fresh Empty M T V Run)as(_ & Lt & Ht & _).
pose proof(empty_table_set_value s t tab(n2w 1)(table_bytes r)(table_stride r)_ _ _(n2w 0)(array_capacity(table_arrays_at r))(Word w)ret M T V Empty Head
ltac:(change(1<=array_capacity(table_arrays_at r));lia) ltac:(change(0<array_capacity(table_arrays_at r));lia) Lay Run)as Stored.
exists(array_nodes(table_arrays_at r)),(n2w 2).
pose proof Lt as(_ & _ & _ & _ & _ & _ & _ & _ & Nt & _).
split;[exact Nt|split;[exact(Ht 64 _(or_intror(or_introl eq_refl)))|]].
intros j v J Tag Val;change(0<w2n j<2)in J;assert(Ej:j=n2w 1)by(apply word_eq_w2n;change(w2n j=1);lia).
subst j;unfold node_link in Val;rewrite Stored in Val;injection Val as <-;exact Own.
- assert(Pool':free_node_pool s tab(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H & U & A & Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j [B _];split;[exact B|tauto]. }
destruct(recycled_empty_set s t r next i rest(Word w)ret Base An Lay Head Pool' Bal(proj2 Nx) M T V Empty Run)as(_ & Lt & Ht & _).
exists(array_nodes(table_arrays_at r)),next.
pose proof Lt as(_ & _ & _ & _ & _ & _ & _ & _ & Nt & _).
split;[exact Nt|split;[exact(Ht 64 _(or_intror(or_introl eq_refl)))|]].
exact(recycled_empty_terminals s t r next i rest w ret owns Base An Lay Head Pool'(proj2 Nx) M T V Own Empty Run Rows).
Qed.
End Qz11a1.

Module Qz11a2.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzed4 Qzda5 Qzda8 Qzda9 Qz5b9 Qz66e.
Definition relocated_row r keys nodes order:=
Build_table_instance(table_address r)(table_bytes r)(table_lanes r)
(Build_table_arrays keys nodes order(array_capacity(table_arrays_at r))).
Import Qz683 Qz68b Qz68e Qzed4 Qzda5 Qz5ae Qzda4.

(* A full reusable row with an empty pool grows on insertion; its free head is 0, so it is a
   ready routed table and SetterTerminalValues covers the whole set, relocation included. *)
Lemma linked_ready_routed {F}(s:state 64 F) tab keys nodes order size stride cap pos next:
linked_ready s tab keys nodes order size stride cap pos next ->ready_routed_table s tab keys nodes order size stride cap pos next.
Proof. intros(LH & root & live & tag & (Routed & _) & Before);split;[exact LH|exists root,live,tag;exact(conj Routed Before)]. Qed.

Theorem growing_set_terminals {F}(s t:state 64 F)hp r pos frontier live tag root key w ret owns:
let a:=table_arrays_at r in let tab:=table_address r in let cap:=array_capacity a in let size:=table_bytes r in
reusable_instance_ready s hp r ->0<w2n pos ->linked_row_at s r pos frontier live tag [] root ->w2n frontier=cap ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")w ->owns w ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s(array_nodes a)(n2w size*n2w 8)%w frontier owns ->
owned_terminal_table t tab(n2w size*n2w 8)%w owns.
Proof.
intros a tab cap size(Base & Width & Wide & Min & Ak & An & Ao & End & Rep) Pos Row AtCap Heap Limit M T K V Own Run Alloc.
pose proof(linked_ready_from_row s r pos frontier live tag root Row)as LR.
pose proof(linked_ready_routed _ _ _ _ _ _ _ _ _ _ LR)as Ready.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix).
pose proof Lay as((Lo & NR & OR) & KLo & _).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold pool_balance in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,array_capacity,a;lia).
assert(Nz:0<w2n frontier)by(destruct Nx;lia).
assert(Le:w2n frontier<=cap)by lia.
exact(setter_terminal_values s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qzc08.table_stride r)cap frontier w key ret owns
Ready Nz Le Room Cap Heap Limit KBase An Ao End M T V K Width Alloc Own Run).
Qed.
End Qz11a2.

Module Qz11a3.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz159.
Import Qz14e Qz153 Qz8c8 Qz6ed Qz6f0 Qz6f1 Qz6f4 Qz6f5 Qzd82 Qzd86 Qz866 Qzd91 Qz863 Qzd8a.
Import Qz150 Qz151 Qz527 Qz683 Qz11a0.

Open Scope N_scope.

(* A successful delete writes no node word at offset 24, and no value word (+8) of a node whose
   tag field is the leaf bits; so allocated_terminals survives, free-pool nodes included. *)
Lemma node_word_not_written m tab leaf nodes order cap root bits live tag(j:word 64) o:
load_table m tab 40=nodes ->load_table m tab 48=order ->array_ranges tab nodes order cap ->
(forall i,live i ->w2n i<=cap) ->w2n(lookup_word m nodes leaf 16)<=cap ->
journal_parent_links m nodes root bits live tag ->
(forall i,live i ->m(node_field_word nodes i(n2w 24))=Word(tag i)) ->
live leaf ->leaf<>root ->w2n j<=cap ->o<32 ->o<>0 ->o<>16 ->
(o=8 ->m(node_field_word nodes j(n2w 24))=Word bits) ->
~List.In(node_field_word nodes j(n2w o))(deletion_slots m tab leaf).
Proof.
intros N40 N48 R Bound Pos Links Tags Ll Nr Ij O O0 O16 LeafTag.
pose proof Links as[NZ RP Back Dist Parent].
destruct(Parent leaf Ll Nr)as(Lp & Tp & _).
set(p:=lookup_word m nodes leaf 0)in *.
pose proof(Bound p Lp)as Ip;pose proof(Bound leaf Ll)as Il.
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Hdr:forall off,off<88 ->(tab+n2w off)%w<>node_field_word nodes j(n2w o))
by(intros off Off;exact(header_not_node tab nodes order cap off j o R Off Ij O)).
assert(Off:forall(x:word 64) o',o'<32 ->o'<>o ->node_field_word nodes x(n2w o')<>node_field_word nodes j(n2w o))
by(intros x o' O' D;exact(node_offsets_distinct nodes x j o' o O' O D)).
unfold deletion_slots;cbv zeta;rewrite N40,N48.
unfold repair_slots,repair_parent,repair_sibling;cbv zeta.
rewrite(prepared_node0 m tab leaf nodes order cap leaf N40 N48 R Il Pos).
change(theWord(m(node_field_word nodes leaf(n2w 0))))with p.
rewrite(prepared_node0 m tab leaf nodes order cap p N40 N48 R Ip Pos).
set(g:=theWord(m(node_field_word nodes p(n2w 0))))in *.
cbn[List.In app].
intros H;destruct H as[H|H];[exact(Hdr 24 ltac:(lia) H)|].
apply List.in_app_or in H;destruct H as[H|H].
{ destruct(bool_decide _)in H;[contradiction|cbn[List.In]in H].
destruct H as[H|[H|[]]];[exact(order_not_node tab nodes order cap _ j o R Pos Ij O H)|exact(Off _ 16 ltac:(lia) ltac:(lia) H)]. }
cbn[List.In]in H;destruct H as[H|[H|H]];[exact(Off _ 0 ltac:(lia) ltac:(lia) H)|exact(Hdr 72 ltac:(lia) H)|].
destruct(bool_decide _)in H;cbn[List.In]in H.
- destruct H as[H|[]];exact(Hdr 56 ltac:(lia) H).
- destruct H as[H|[H|[H|[H|[]]]]].
+ exact(Off _ 0 ltac:(lia) ltac:(lia) H).
+ unfold relink_address in H;destruct(bool_decide(g=n2w 0))eqn:G0 in H;[exact(Hdr 56 ltac:(lia) H)|].
assert(G1:g<>n2w 0)by(intro Z;apply(proj2(bool_decide_spec(g=n2w 0)))in Z;congruence).
destruct(bool_decide _)in H;[|exact(Off _ 16 ltac:(lia) ltac:(lia) H)].
destruct(N.eq_dec o 8)as[->|Ne];[|exact(Off _ 8 ltac:(lia) ltac:(lia) H)].
destruct(classical_dec(p=root))as[Pr|Pn].
* apply G1;unfold g;rewrite Pr;exact RP.
* destruct(Parent p Lp Pn)as(Lg & Tg & _).
pose proof(node_index_injective nodes g j 8 cap Room(Bound g Lg)Ij ltac:(lia) H)as Eg.
apply Tg;change(tag g=bits).
pose proof(Tags g Lg)as Tgw;change(lookup_word m nodes p 0)with g in Tgw;rewrite Eg,(LeafTag eq_refl)in Tgw.
injection Tgw as E;rewrite Eg;exact(eq_sym E).
+ exact(Off _ 0 ltac:(lia) ltac:(lia) H).
+ exact(Hdr 72 ltac:(lia) H).
Qed.

Theorem delete_allocated_terminals {F}(s t:state 64 F) tab leaf nodes order cap root bits live tag next owns:
load_table(memory s)tab 40=nodes ->load_table(memory s)tab 48=order ->array_ranges tab nodes order cap ->
(forall i,live i ->w2n i<=cap) ->w2n(lookup_word(memory s)nodes leaf 16)<=cap ->
journal_parent_links(memory s)nodes root bits live tag ->
(forall i,live i ->memory s(node_field_word nodes i(n2w 24))=Word(tag i)) ->
live leaf ->leaf<>root ->w2n next<=cap+1 ->
memory t=selected_delete(memory s)tab leaf ->
allocated_terminals s nodes bits next owns ->allocated_terminals t nodes bits next owns.
Proof.
intros N40 N48 R Bound Pos Links Tags Ll Nr Nx M Alloc i v I Tag Val.
assert(Ij:w2n i<=cap)by lia.
unfold node_link in Tag,Val;rewrite M in Tag,Val.
rewrite deletion_slots_frame in Tag
by exact(node_word_not_written _ tab leaf nodes order cap root bits live tag i 24 N40 N48 R Bound Pos Links Tags Ll Nr Ij ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intro E;discriminate E)).
rewrite deletion_slots_frame in Val
by exact(node_word_not_written _ tab leaf nodes order cap root bits live tag i 8 N40 N48 R Bound Pos Links Tags Ll Nr Ij ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros _;exact Tag)).
exact(Alloc i v I Tag Val).
Qed.

(* allocated_terminals covers every live leaf. *)



Import Qz14a Qz583 Qz18c Qz8c Qz50 Qz584.
(* Existing key: update_existing stores value at leaf+8 and nothing else. *)
Lemma update_existing_value {F}(s t:state 64 F) nodes idx(w:word 64) ret:
eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(ValWord w) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->memory t(node_field_word nodes idx(n2w 8))=Word w.
Proof.
intros Nodes Leaf V Run.
change(evaluate(Seq(Store existing_value_address(Var Local(strlit "value")))
(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Write & Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;
destruct(_<=?_)in Done;[injection Done as _ <-|discriminate Done].
assert(A:eval s existing_value_address=Some(ValWord(node_field_word nodes idx(n2w 8)))).
{ unfold existing_value_address;cbn[eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
exact(proj1(proj2(stored_word s u _ _ _ _ A V Write))).
Qed.

Theorem overwrite_allocated_terminals {F}(s t:state 64 F) tab nodes order cap idx(w:word 64) bits next owns ret:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n next<=cap+1 ->
eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(ValWord w) ->owns w ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s nodes bits next owns ->allocated_terminals t nodes bits next owns.
Proof.
intros R Ix Nx Nodes Leaf V Own Run Alloc i v I Tag Val.
destruct(update_existing_footprint s t nodes idx(Word w)ret Nodes Leaf V Run)as(_ & Mem).
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
unfold node_link in Tag,Val.
rewrite Mem in Tag by exact(node_offsets_distinct nodes i idx 24 8 ltac:(lia) ltac:(lia) ltac:(lia)).
destruct(classical_dec(i=idx))as[->|Ne].
- rewrite(update_existing_value s t nodes idx w ret Nodes Leaf V Run)in Val;injection Val as <-;exact Own.
- rewrite Mem in Val by(intro E;exact(Ne(node_index_injective nodes i idx 8 cap Room ltac:(lia) Ix ltac:(lia) E))).
exact(Alloc i v I Tag Val).
Qed.
End Qz11a3.

Module Qz11a4.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz159.
Import Qz14e Qz153 Qz8c8 Qz6ed Qz6f0 Qz6f1 Qz6f4 Qz6f5 Qzd82 Qzd86 Qz866 Qzd91 Qz863 Qzd8a.
Import Qz150 Qz151 Qz683 Qz11a0 Qz502 Qz504 Qz52d Qz184 Qz14a Qzec4 Qz512 Qz531 Qz183.

Open Scope N_scope.

(* The value lemmas for the internal half of an insertion. *)
Lemma internal_tag_word nodes idx bit:
initialized_word internal_fields nodes idx bit(node_field_word nodes idx(n2w 24))=fun old=>Word bit.
Proof.
apply functional_extensionality;intro old;cbn[initialized_word internal_fields].
match goal with|-context[decide(?a = ?a)]=>destruct(decide(a=a))as[_|Nq];[reflexivity|contradiction(Nq eq_refl)]end.
Qed.

(* htab_new_internal from the pool: the reused node gets tag d (not the leaf bits); nothing else
   in the node array changes, nor the header below offset 72. *)
Theorem pool_internal_terminals {F}(s t:state 64 F) tab nodes order cap free successor bit bits next owns ret:
array_ranges tab nodes order cap ->w2n free<=cap ->w2n next<=cap+1 ->bit<>bits ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
leaf_table_slot s tab 72 free ->free<>n2w 0 ->valid_field s nodes free 0 successor ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s nodes bits next owns ->allocated_terminals t nodes bits next owns /\
memory t(node_field_word nodes free(n2w 24))=Word bit /\
(forall i o,w2n i<=cap ->i<>free ->o<32 ->memory t(node_field_word nodes i(n2w o))=memory s(node_field_word nodes i(n2w o))) /\
(forall off,off<72 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
Proof.
intros R Ix Nx NB C T Bit Head NZ Link Ns Run Alloc.
destruct(recycled_internal_effect s t tab nodes free successor bit ret C T Bit Head NZ Link Ns Run)as(_ & _ & Mem).
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Tag24:memory t(node_field_word nodes free(n2w 24))=Word bit)by(rewrite Mem,internal_tag_word;reflexivity).
assert(Keep:forall a,~internal_cells nodes free a ->a<>(tab+n2w 72)%w ->memory t a=memory s a).
{ intros a Na Nh;rewrite Mem,initialized_word_elsewhere by exact Na;destruct(decide(a=(tab+n2w 72)%w));[contradiction|reflexivity]. }
assert(Others:forall i o,w2n i<=cap ->i<>free ->o<32 ->memory t(node_field_word nodes i(n2w o))=memory s(node_field_word nodes i(n2w o))).
{ intros i o Ib Ne O;apply Keep.
- intros(k & In & E);cbn in In.
assert(Kb:k<32)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct(N.eq_dec o k)as[->|D].
+ exact(Ne(node_index_injective nodes i free k cap Room Ib Ix Kb E)).
+ exact(node_offsets_distinct nodes i free o k O Kb D E).
- intro E;exact(header_not_node tab nodes order cap 72 i o R ltac:(lia) Ib O(eq_sym E)). }
assert(Hdr:forall off,off<72 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Off;apply Keep.
- intros(k & In & E);cbn in In.
assert(Kb:k<32)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
exact(header_not_node tab nodes order cap off free k R ltac:(lia) Ix Kb E).
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|exact(conj Tag24(conj Others Hdr))].
intros i v I Tag Val.
destruct(classical_dec(i=free))as[->|Ne].
- exfalso;unfold node_link in Tag;rewrite Tag24 in Tag;injection Tag as E;exact(NB E).
- unfold node_link in Tag,Val;rewrite Others in Tag,Val by(first[lia|exact Ne]).
exact(Alloc i v I Tag Val).
Qed.

(* insertion_relink writes only link words (offsets 0, 8, 16) and the root slot; the +8 words it
   writes belong to ni and p. *)
Lemma relink_cell_cases tab nodes order cap ni nl n p(i w:word 64) o:
array_ranges tab nodes order cap ->w2n i<=cap ->o<32 ->o<>0 ->o<>16 ->
List.In(node_field_word nodes i(n2w o),w)(relink_word_pairs tab nodes ni nl n p) ->
o=8 /\(node_field_word nodes ni(n2w 8)=node_field_word nodes i(n2w 8) \/node_field_word nodes p(n2w 8)=node_field_word nodes i(n2w 8)).
Proof.
intros R Ib O O0 O16 H;unfold relink_word_pairs in H;cbn[List.In]in H.
assert(D0:forall x,node_field_word nodes x(n2w 0)<>node_field_word nodes i(n2w o))
by(intros x;exact(node_offsets_distinct nodes x i 0 o ltac:(lia) O ltac:(lia))).
assert(D16:forall x,node_field_word nodes x(n2w 16)<>node_field_word nodes i(n2w o))
by(intros x;exact(node_offsets_distinct nodes x i 16 o ltac:(lia) O ltac:(lia))).
assert(D8:forall x,o<>8 ->node_field_word nodes x(n2w 8)<>node_field_word nodes i(n2w o))
by(intros x Ne;exact(node_offsets_distinct nodes x i 8 o ltac:(lia) O ltac:(lia))).
assert(H56:(tab+n2w 56)%w<>node_field_word nodes i(n2w o))
by exact(header_not_node tab nodes order cap 56 i o R ltac:(lia) Ib O).
destruct H as[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]];apply(f_equal fst)in H;cbn[fst]in H;rename H into E.
- contradiction(D0 _ E).
- contradiction(D0 _ E).
- contradiction(D0 _ E).
- destruct(N.eq_dec o 8)as[->|Ne];[split;[reflexivity|left;exact E]|contradiction(D8 _ Ne E)].
- contradiction(D16 _ E).
- destruct(N.eq_dec o 8)as[->|Ne];[split;[reflexivity|left;exact E]|contradiction(D8 _ Ne E)].
- contradiction(D16 _ E).
- contradiction(H56 E).
- destruct(N.eq_dec o 8)as[->|Ne];[split;[reflexivity|right;exact E]|contradiction(D8 _ Ne E)].
- contradiction(D16 _ E).
Qed.

Theorem relink_terminals {F}(s t:state 64 F) tab nodes order cap ni nl n p bits next owns ret:
array_ranges tab nodes order cap ->w2n next<=cap+1 ->w2n ni<=cap ->w2n p<=cap ->
memory s(node_field_word nodes ni(n2w 24))<>Word bits ->
(p=n2w 0 \/memory s(node_field_word nodes p(n2w 24))<>Word bits) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s nodes bits next owns ->allocated_terminals t nodes bits next owns.
Proof.
intros R Nx Bi Bp Ni Pp T Read I L N P Run Alloc i v Iv Tag Val.
pose proof(insertion_relink_values s t tab nodes ni nl n p ret T Read I L N P Run)as Foot.
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Ib:w2n i<=cap)by lia.
unfold node_link in Tag,Val.
assert(T24:memory s(node_field_word nodes i(n2w 24))=Word bits).
{ destruct(Foot(node_field_word nodes i(n2w 24)))as[Same|(w & _ & In)];[rewrite <-Same;exact Tag|].
destruct(relink_cell_cases tab nodes order cap ni nl n p i w 24 R Ib ltac:(lia) ltac:(lia) ltac:(lia) In)as(E & _);discriminate E. }
apply(Alloc i v Iv T24);unfold node_link.
destruct(Foot(node_field_word nodes i(n2w 8)))as[Same|(w & _ & In)];[rewrite <-Same;exact Val|].
destruct(relink_cell_cases tab nodes order cap ni nl n p i w 8 R Ib ltac:(lia) ltac:(lia) ltac:(lia) In)as(_ & [E|E]).
- pose proof(node_index_injective nodes ni i 8 cap Room Bi Ib ltac:(lia) E)as <-;contradiction(Ni T24).
- pose proof(node_index_injective nodes p i 8 cap Room Bp Ib ltac:(lia) E)as <-.
destruct Pp as[->|Pp];[change(w2n(n2w 0:word 64))with 0 in Iv;lia|contradiction(Pp T24)].
Qed.
End Qz11a4.

Module Qz11a5.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz68 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f Qz500 Qz593.
Import Qz530 Qz507 Qz52f.
Import Qz150 Qz151 Qz152 Qz683 Qz685 Qz52d Qze94 Qzec8 Qz183 Qzec4 Qz11a0 Qz11a4.

(* insertion_internal: ni := htab_new_internal(t, d) from the frontier or the pool head, then the
   relink, keeps allocated_terminals with next moving to after_recycled_frontier. *)
Theorem internal_step_terminals {F}(s t:state 64 F) tab nodes order cap stride frontier rest nl n p d bits owns ret:
let ni:=second_node frontier rest in
array_ranges tab nodes order cap ->leaf_table_slot s tab 40 nodes ->
node_header s tab(pool_head rest)frontier cap stride ->
Forall(fun j:word 64=>0<w2n j<w2n frontier)rest ->pool_links s nodes rest ->
(forall j,w2n j<=cap ->memaddrs s(node_field_word nodes j(n2w 0))) ->
w2n frontier<=cap ->w2n(after_recycled_frontier frontier rest)<=cap+1 ->w2n ni<=cap ->w2n p<=cap ->d<>bits ->
(p=n2w 0 \/(p<>ni /\memory s(node_field_word nodes p(n2w 24))<>Word bits)) ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s nodes bits frontier owns ->allocated_terminals t nodes bits(after_recycled_frontier frontier rest)owns.
Proof.
intros ni R Ns Head Inside Links NodeDom Max Max' Bi Bp NB Pc C T D L N P Run Alloc.
change insertion_internal with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink)in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,D in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Te:has_word entry(strlit "t")tab)by reflexivity.
assert(Be:has_word entry(strlit "bit")d)by reflexivity.
assert(Ce:code entry=guest_table)by exact C.
assert(Ae:allocated_terminals entry nodes bits frontier owns)by exact Alloc.
assert(Ne:leaf_table_slot entry tab 40 nodes)by exact Ns.
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Step:id=ValWord ni /\allocated_terminals z nodes bits(after_recycled_frontier frontier rest)owns /\
memory z(node_field_word nodes ni(n2w 24))=Word d /\
(forall i o,w2n i<=cap ->i<>ni ->o<32 ->memory z(node_field_word nodes i(n2w o))=memory s(node_field_word nodes i(n2w o))) /\
leaf_table_slot z tab 40 nodes).
{ destruct(evaluate_invariants _ _ _ _ Call)as(Dz & _).
destruct rest as[|j tail].
- assert(UH:unused_node_header entry tab frontier(n2w cap)).
{ intros off w Case;apply Head;destruct Case as[E|[E|E]];[left|right;left|right;right;left];exact E. }
destruct(unused_internal_frame entry z tab nodes order frontier cap d id R Max Ce Te Be UH Ne Call)as(-> & TagL & HK & Old & _).
split;[reflexivity|split;[exact(internal_extends_terminal_values entry z tab nodes order frontier cap d bits _ owns R Max Ce Te Be UH Ne Ae NB Call)|]].
split;[exact TagL|split;[intros i o Ib Nei O;exact(Old i o Ib Nei O)|]].
destruct Ns as(Nd & Nv);split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact Nd|rewrite(HK 40 ltac:(lia));exact Nv].
- inversion Inside as[|? ? Jb _];subst.
destruct Links as(Jl & _).
assert(Jnz:j<>n2w 0)by(intro E;rewrite E in Jb;change(0<0<w2n frontier)in Jb;lia).
assert(Vf:valid_field entry nodes j 0(pool_head tail))by(split;[exact Jl|exact(NodeDom j ltac:(lia))]).
assert(S72:leaf_table_slot entry tab 72 j)by exact(Head 72 j(or_introl eq_refl)).
destruct(recycled_internal_effect entry z tab nodes j(pool_head tail)d id Ce Te Be S72 Jnz Vf Ne Call)as(-> & _ & _).
destruct(pool_internal_terminals entry z tab nodes order cap j(pool_head tail)d bits frontier owns _ R ltac:(lia) ltac:(cbn in Max';lia) NB Ce Te Be S72 Jnz Vf Ne Call Ae)
as(Az & Tz & Oz & Hz).
split;[reflexivity|split;[exact Az|split;[exact Tz|split;[exact Oz|]]]].
destruct Ns as(Nd & Nv);split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact Nd|unfold gas_cell;rewrite(Hz 40 ltac:(lia));exact Nv]. }
destruct Step as(-> & Az & Tz & Oz & Sz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Ip:has_word pre(strlit "ni")ni)by apply bind_same.
assert(Lp:has_word pre(strlit "nl")nl)by(apply bind_other;[discriminate|exact L]).
assert(Np:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes))by exact(header_read_at pre tab 40 nodes Tp(proj1 Sz)(proj2 Sz)).
assert(NiT:memory pre(node_field_word nodes ni(n2w 24))<>Word bits)by(change(memory z(node_field_word nodes ni(n2w 24))<>Word bits);rewrite Tz;intro E;injection E as E;exact(NB E)).
assert(PT:p=n2w 0 \/memory pre(node_field_word nodes p(n2w 24))<>Word bits).
{ destruct Pc as[Z|(Pn & Pt)];[left;exact Z|right].
change(memory z(node_field_word nodes p(n2w 24))<>Word bits);rewrite Oz by(first[exact Bp|exact Pn|lia]);exact Pt. }
exact(relink_terminals pre fin tab nodes order cap ni nl n p bits(after_recycled_frontier frontier rest)owns ret R Max' Bi Bp NiT PT Tp Read Ip Lp Np Pp Tail Az).
Qed.

Import Qzea4 Qzec3 Qz119f Qzead Qzd9b Qz558 Qzc08 Qzc06 Qzed6 Qz18 Qz527 Qz559.
Import Parameters.
Import alignment.

(* The recycled pair: the pool head becomes the new leaf with an owned value, then the internal
   node and relink; allocated_terminals survives with next moving to after_recycled_frontier. *)
Theorem recycled_pair_terminals {F}(s t:state 64 F)r pos frontier live tag i rest root n p d w ret owns:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s ns bits frontier owns ->allocated_terminals t ns bits(after_recycled_frontier frontier rest)owns.
Proof.
intros a ns tab size ord cap bits Low Al Pos Row Sub Path Cut M T D V Own N P Run Alloc.
pose proof Row as(Lay & Head & (Free & ND & All & Links) & Bal & Nx & Bound & (Index & _) & _).
inversion All as[|? ? [Ix Dead] Others];subst;change(0<w2n frontier<=cap)in Nx.
destruct Links as(Link & RestLinks).
pose proof Index as(R & _ & _ & _ & _ & _ & _ & (Ord & _) & _).
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(Bi:w2n i<=cap)by lia.
assert(Inz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(Tn:w2n(tag n)<=w2n bits)by exact(proj1(proj2(Ord n Sub))).
assert(NB:d<>bits)by(intro E;rewrite E in Cut;lia).
assert(Bp:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
assert(Vf:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Al R Bi)]).
change insertion_allocations with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal)in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Me:mapped entry)by exact M.
assert(Te:has_word entry(strlit "t")tab)by reflexivity.
assert(Ve:FLOOKUP(locals entry)(strlit "value")=Some(ValWord w))by reflexivity.
destruct(recycled_leaf_layout entry z tab i(pool_head rest)frontier size(Qzc08.table_stride r)(array_keys a)ns ord pos cap(Word w)id Me Te Ve Head Inz Vf Bi Room Lay Call)
as(-> & _ & Hz & Layz).
destruct(recycled_leaf_old_records entry z tab i(pool_head rest)frontier size(Qzc08.table_stride r)(array_keys a)ns ord pos cap(Word w)_ Me Te Ve Head Inz Vf Bi Room Lay Call)as(Old & _).
pose proof(recycled_leaf_terminals entry z tab i(pool_head rest)frontier size(Qzc08.table_stride r)(array_keys a)ns ord pos cap w _ owns Me Te Ve Own Head Inz Vf Bi Room ltac:(lia) Lay Call)as Leafed.
rewrite <-word_mul_n2w in Leafed;specialize(Leafed Alloc).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Mp:mapped pre)by exact(mapped_preserved _ entry _ _ Call Me).
assert(Low1:forall j,w2n j<=cap ->j<>i ->forall o,o<32 ->memory pre(node_field_word ns j(n2w o))=memory s(node_field_word ns j(n2w o)))
by(intros j Jb Jn o O;exact(Old j o Jb Jn O)).
assert(Ins:Forall(fun j:word 64=>0<w2n j<w2n frontier)rest)by(eapply Forall_impl;[|exact Others];intros j(J & _);exact J).
assert(LinksP:pool_links pre ns rest).
{ apply(pool_links_frame s pre ns rest RestLinks);intros j J;rewrite Forall_forall in Others;destruct(Others j J)as(Jb & JD).
assert(Jn:j<>i)by(intro E;subst j;inversion ND as[|? ? Fresh _];subst;exact(Fresh J)).
assert(Jc:w2n j<=cap)by lia.
exact(Low1 j Jc Jn 0 ltac:(lia)). }
assert(Max':w2n(after_recycled_frontier frontier rest)<=cap+1).
{ destruct rest as[|j tail];unfold after_recycled_frontier.
- assert(F1:w2n frontier<=cap)by(destruct Nx;lia).
assert(F2:w2n frontier+1<dimword 64)by(unfold cap,a in *;change(dimword 64)with 18446744073709551616;lia).
rewrite(frame_slot_offset frontier 1 F2);lia.
- destruct Nx as(_ & Nx2);lia. }
assert(Bni:w2n(second_node frontier rest)<=cap)by(destruct rest as[|j tail];[unfold second_node;destruct Nx;lia|inversion Ins as[|? ? Jb _];subst;unfold second_node;destruct Nx;lia]).
assert(NotLiveNi:~live(second_node frontier rest)).
{ destruct rest as[|j tail];cbn[second_node];[intro J;pose proof(Bound _ J);lia|inversion Others as[|? ? [_ JD] _];subst;exact JD]. }
assert(Pc:p=n2w 0 \/(p<>second_node frontier rest /\memory pre(node_field_word ns p(n2w 24))<>Word bits)).
{ destruct Path as[(-> & _)|(Alive & Less & _)];[left;reflexivity|right].
split;[intro E;apply NotLiveNi;rewrite <-E;exact Alive|].
assert(Pi:p<>i)by(intro E;apply Dead;rewrite <-E;exact Alive).
assert(E1:memory pre(node_field_word ns p(n2w 24))=memory s(node_field_word ns p(n2w 24)))by exact(Low1 p Bp Pi 24 ltac:(lia)).
destruct(Ord p Alive)as((Tp & _) & _);unfold node_link in Tp.
assert(E2:memory s(node_field_word ns p(n2w 24))=Word(tag p))by exact Tp.
rewrite E1,E2.
intro E;injection E as E;rewrite E in Less;lia. }
assert(Np:leaf_table_slot pre tab 40 ns)by exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Layz))))))))).
assert(NodeDom:forall j,w2n j<=cap ->memaddrs pre(node_field_word ns j(n2w 0)))by(intros j Jb;exact(pool_node_domain pre r j Mp Low Al R Jb)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")d)by(apply bind_other;[discriminate|exact D]).
assert(Lp:has_word pre(strlit "nl")i)by apply bind_same.
assert(Nq:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pq:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
assert(Cp:code pre=guest_table)by exact(proj1 Mp).
exact(internal_step_terminals pre fin tab ns ord cap(Qzc08.table_stride r)frontier rest i n p d bits owns ret R Np Hz Ins LinksP NodeDom
Fc Max' Bni Bp NB Pc Cp Tp Dp Lp Nq Pq Tail Leafed).
Qed.

Import Qz50f Qz551.
(* The fresh pair: an empty pool, the new leaf at the frontier, then the internal node at
   frontier+1 and the relink; allocated_terminals reaches frontier+2. *)
Theorem fresh_pair_terminals {F}(s t:state 64 F)r pos frontier live tag root n p d w ret owns:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag [] root ->w2n frontier+1<=cap ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s ns bits frontier owns ->allocated_terminals t ns bits((frontier+n2w 1)+n2w 1)%w owns.
Proof.
intros a ns tab size ord cap bits Low Al Pos Row Pair Sub Path Cut M T D V Own N P Run Alloc.
pose proof Row as(Lay & Head & _ & Bal & Nx & Bound & (Index & _) & _).
change(0<w2n frontier<=cap)in Nx.
pose proof Index as(R & _ & _ & _ & _ & _ & _ & (Ord & _) & _).
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
assert(Tn:w2n(tag n)<=w2n bits)by exact(proj1(proj2(Ord n Sub))).
assert(NB:d<>bits)by(intro E;rewrite E in Cut;lia).
assert(Bp:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
assert(F1:w2n(frontier+n2w 1)%w=w2n frontier+1)by(apply frame_slot_offset;unfold cap,a in *;change(dimword 64)with 18446744073709551616;lia).
change insertion_allocations with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal)in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Me:mapped entry)by exact M.
assert(Te:has_word entry(strlit "t")tab)by reflexivity.
assert(Ve:FLOOKUP(locals entry)(strlit "value")=Some(ValWord w))by reflexivity.
assert(We:has_word entry(strlit "value")w)by reflexivity.
destruct(in_capacity_leaf_layout entry z tab frontier size(Qzc08.table_stride r)(array_keys a)ns ord pos cap(Word w)id Me Te Ve Head Fc Room Lay Call)
as(-> & _ & Hz & Layz).
destruct(unused_leaf_old_records entry z tab frontier size(Qzc08.table_stride r)(array_keys a)ns ord pos cap(Word w)_ Me Te Ve Head Fc Room Lay Call)as(Old & _).
pose proof(leaf_extends_terminal_values entry z tab frontier size(Qzc08.table_stride r)(array_keys a)ns ord pos cap w(ValWord frontier)owns Me Te We Head Fc Room Lay)as Leafed.
rewrite <-word_mul_n2w in Leafed;specialize(Leafed Alloc Own Call).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Mp:mapped pre)by exact(mapped_preserved _ entry _ _ Call Me).
assert(Max':w2n(after_recycled_frontier(frontier+n2w 1)%w [])<=cap+1)
by(unfold after_recycled_frontier;rewrite frame_slot_offset by(rewrite F1;unfold cap,a in *;change(dimword 64)with 18446744073709551616;lia);rewrite F1;lia).
assert(Bni:w2n(second_node(frontier+n2w 1)%w [])<=cap)by(unfold second_node;lia).
assert(Pc:p=n2w 0 \/(p<>second_node(frontier+n2w 1)%w [] /\memory pre(node_field_word ns p(n2w 24))<>Word bits)).
{ destruct Path as[(-> & _)|(Alive & Less & _)];[left;reflexivity|right].
pose proof(Bound _ Alive)as Pb.
split;[unfold second_node;intro E;rewrite E,F1 in Pb;lia|].
assert(Pf:p<>frontier)by(intro E;rewrite E in Pb;lia).
assert(E1:memory pre(node_field_word ns p(n2w 24))=memory s(node_field_word ns p(n2w 24)))by exact(Old p 24 Bp Pf ltac:(lia)).
destruct(Ord p Alive)as((Tp & _) & _);unfold node_link in Tp.
assert(E2:memory s(node_field_word ns p(n2w 24))=Word(tag p))by exact Tp.
rewrite E1,E2;intro E;injection E as E;rewrite E in Less;lia. }
assert(Np:leaf_table_slot pre tab 40 ns)by exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Layz))))))))).
assert(NodeDom:forall j,w2n j<=cap ->memaddrs pre(node_field_word ns j(n2w 0)))by(intros j Jb;exact(pool_node_domain pre r j Mp Low Al R Jb)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")d)by(apply bind_other;[discriminate|exact D]).
assert(Lp:has_word pre(strlit "nl")frontier)by apply bind_same.
assert(Nq:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pq:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
assert(Fc1:w2n(frontier+n2w 1)%w<=cap)by lia.
assert(Cp:code pre=guest_table)by exact(proj1 Mp).
exact(internal_step_terminals pre fin tab ns ord cap(Qzc08.table_stride r)(frontier+n2w 1)%w [] frontier n p d bits owns ret R Np Hz
(Forall_nil _)I NodeDom Fc1 Max' Bni Bp NB Pc Cp Tp Dp Lp Nq Pq Tail Leafed).
Qed.
End Qz11a5.

Module Qz11a6.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz54a.
Import Qzead Qzee3 Qzeb2 Qzc08 Qzc06.
Import Qz683 Qz150 Qz11a3 Qz11a5 Qzee1 Qzee2 Qz573 Qz5ad Qz559 Qz558 Qzec8.

(* A new key: dispatch to the fresh or recycled pair. *)
Theorem split_terminals {F}(s t:state 64 F)r pos frontier live tag slots root n p d w ret owns:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in
let cap:=array_capacity a in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s ns bits frontier owns ->allocated_terminals t ns bits(allocated_frontier frontier slots)owns.
Proof.
intros a ns tab size cap bits Low Al Pos Row Room Sub Path Cut M T D V Own N P Run Alloc.
destruct slots as[|i rest].
- assert(Pair:w2n frontier+1<=cap)by(pose proof(Room eq_refl)as R2;lia).
exact(fresh_pair_terminals s t r pos frontier live tag root n p d w ret owns Low Al Pos Row Pair Sub Path Cut M T D V Own N P Run Alloc).
- exact(recycled_pair_terminals s t r pos frontier live tag i rest root n p d w ret owns Low Al Pos Row Sub Path Cut M T D V Own N P Run Alloc).
Qed.

(* set_comparison on a reusable row: an existing key is overwritten (next unchanged); a new key
   is inserted as a fresh or recycled pair (next moves to allocated_frontier). *)
End Qz11a6.

Module Qz11a7.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz54a.
Import Qzee4 Qz5ad Qzead Qzec8 Qzeb2 Qzc08 Qzc06.
Import Qz683 Qz11a6 Qzee1 Qz18.
Import Qz68b Qzee3 Qzee2 Qz11a3 Qz573.

Definition valued_nongrowing_result {F}(s:state 64 F)r pos frontier live tag slots root owns:=
nongrowing_set_result s r pos frontier live tag slots root /\owned_terminal_table s(table_address r)(n2w(table_bytes r)*n2w 8)%w owns.

Lemma valued_result_frame {F}(s t:state 64 F)r pos frontier live tag slots root owns:
state_frame t=state_frame s ->valued_nongrowing_result s r pos frontier live tag slots root owns ->valued_nongrowing_result t r pos frontier live tag slots root owns.
Proof.
intros Fr[N O];split;[destruct N as[Old|(p & d & New)]|].
- left;exact(linked_row_memory_frame s t _ _ _ _ _ _ _ (f_equal (@memory 64 F)Fr)(f_equal (@memaddrs 64 F)Fr)(f_equal (@be 64 F)Fr)Old).
- right;exists p,d;exact(linked_row_memory_frame s t _ _ _ _ _ _ _ (f_equal (@memory 64 F)Fr)(f_equal (@memaddrs 64 F)Fr)(f_equal (@be 64 F)Fr)New).
- change(owned_terminal_table(state_frame t)(table_address r)(n2w(table_bytes r)*n2w 8)%w owns);rewrite Fr;exact O.
Qed.

Lemma row_owned_terminals {F}(s:state 64 F)r pos next live tag slots root bits owns:
linked_row_at s r pos next live tag slots root ->allocated_terminals s(array_nodes(table_arrays_at r))bits next owns ->
owned_terminal_table s(table_address r)bits owns.
Proof.
intros Row A;pose proof Row as(Lay & Head & _);pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
exists(array_nodes(table_arrays_at r)),next;split;[exact Ns|split;[exact(Head 64 next(or_intror(or_introl eq_refl)))|exact A]].
Qed.

(* set_comparison with the row layout and the owned terminals taken from the same branch. *)



(* Non-growing valued htab_set with layout and owned terminals from the same branch. *)
End Qz11a7.

Module Qz11a8.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebd Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e Qze99.
Import Qzf13.
Import Qz683 Qz68b Qz11a1 Qz11a2 Qz11a7.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma row_records {F}(s:state 64 F)r pos next live tag slots root bits owns:
linked_row_at s r pos next live tag slots root ->owned_terminal_table s(table_address r)bits owns ->
allocated_terminals s(array_nodes(table_arrays_at r))bits next owns.
Proof.
intros Row(ns0 & next0 & [_ A40] & [_ A64] & Rows);pose proof Row as(Lay & Head & _);pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & [_ N40] & _).
destruct(Head 64 next(or_intror(or_introl eq_refl)))as[_ N64].
rewrite N40 in A40;rewrite N64 in A64;injection A40 as <-;injection A64 as <-;exact Rows.
Qed.

(* Valued htab_set on a truncate_row: the public row result of public_set_relative_key, and an
   owned value keeps every allocated terminal's value word owned. *)
End Qz11a8.

Module Qz11a9.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qze9e Qze9f Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8.
Import Qzebd Qz54b.
Import Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e Qze99.

Import Qz683 Qz11a1 Qz11a2 Qz11a7.
Import Qzc08 Qzc06 Qze96 Qze97 Qzebc Qzeb3 Qze98 Qzf13 Qzed5 Qz68b Qz11a8 Qzefe Qz64c Qz670 Qz675 Qz334 Qz3ab.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma raise_row_bound {F}(s:state 64 F)hp next r:
truncate_row s hp r ->w2n hp<=w2n next ->truncate_row s next r.
Proof.
intros((Base & Wi & Str & Rep) & Shape) Le;split;[|exact Shape].
split;[exact Base|split;[exact Wi|split;[exact Str|]]].
exact(reusable_contents_frame s s hp next _ _ _ (table_lanes r)_ Rep Le Wi eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
Qed.

(* Valued htab_set on a reusable table whose terminal values are protected regions R l 24:
   the reusable form of StorageTableInvariant.storage_state_insert. The regions stay apart from
   the (possibly relocated) table, their words are unchanged, and every terminal stays owned. *)
End Qz11a9.

Module Qz11aa.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qze9e Qze9f Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead.
Import Qzeae Qzeb5 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8.
Import Qzebd Qz54b.
Import Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e Qze99.

Import Qz683 Qz11a1 Qz11a2.
Import Qzc08 Qzc06 Qze96 Qze97 Qzebc Qzeb3 Qze98 Qzf13 Qzed5 Qz68b Qz11a8 Qzefe Qz64c Qz670 Qz675 Qz334 Qz3ab.

Import Qz11a7.
Import Qzdaf Qzeb2 Qz51c Qzeaf Qz11a3 Qz14b Qz85d Qzeb0 Qz505 Qz68 Qz6f5 Qz863 Qz150 Qz866 Qz14e Qz11a0 Qz527 Qzd9b.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma slot_load {F}(s:state 64 F) tab off v:leaf_table_slot s tab off v ->load_table(memory s)tab off=v.
Proof. intros[_ G];unfold load_table;unfold gas_cell in G;rewrite G;reflexivity. Qed.

(* htab_del on a truncate_row keeps every allocated terminal's value word owned. *)
Theorem valued_delete {F}(s t:state 64 F)hp r ret owns:
let tab:=table_address r in let bits:=(n2w(table_bytes r)*n2w 8)%w in
truncate_row s hp r ->owned_terminal_table s tab bits owns ->code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r /\owned_terminal_table t tab bits owns.
Proof.
intros tab bits(Ready & Shape) Owned C T Run;unfold tab in *.
destruct(linked_member_delete s t hp r ret Ready Shape C T Run)as(Rep' & Shape').
split;[pose proof Ready as(Base & Width & Wide & _);exact(conj(conj Base(conj Width(conj Wide Rep')))Shape')|].
destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
2:{ pose proof(unsuccessful_deletion_preserves_frame s t ret C Run Miss)as Eq.
change(owned_terminal_table(state_frame t)tab bits owns);rewrite Eq;exact Owned. }
subst ret;destruct Shape as[Empty|(pos & next & live & tag & slots & root & P & Row)].
{ pose proof(empty_delete_returns_zero s t _ _ C T Empty Run)as Z;discriminate Z. }
pose proof(row_records s r pos next live tag slots root bits owns Row Owned)as Alloc.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & (Index & Links & Entries) & _).
set(ns:=array_nodes(table_arrays_at r))in *;set(ord:=array_order(table_arrays_at r))in *;set(cap:=array_capacity(table_arrays_at r))in *.
change(0<w2n next<=cap)in Nx.
pose proof Lay as(R & _ & _ & _ & _ & Len & _ & _ & Ns & Count & Ord48).
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Sep:nodes_separate tab ns cap)by(unfold nodes_separate,tab;change(dimword 64)with 18446744073709551616;lia).
assert(S64:leaf_table_slot s tab 64 next)by exact(Head 64 next(or_intror(or_introl eq_refl))).
destruct(classical_dec(w2n pos=1))as[One|Many].
- assert(E:pos=n2w 1)by(rewrite <-(n2w_w2n pos),One;reflexivity);subst pos.
destruct(linked_single_row s r next live tag slots root Row)as(root' & next' & slots' & Layout' & Head' & Pool' & Bal' & Rg & Lim & Root' & Tree & Back).
pose proof Layout' as(_ & _ & _ & _ & _ & Len' & _ & _ & Ns' & Count' & _).
destruct(public_singleton_removed s t tab ns root'(n2w(table_bytes r))(pool_head slots')cap C T Sep ltac:(lia) Len' Ns' Root' Count'(proj1 Pool') Tree Back Run)
as(_ & _ & _ & _ & Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Rb:w2n root'<=cap)by lia.
assert(KeepSlot:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v Low D24 D56 D72[Valid Old];split;[rewrite Dom;exact Valid|unfold gas_cell;rewrite Frame;[exact Old| | | |]].
1-3:intro Eq;apply offset_equal in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia].
exact(header_outside_nodes tab ns cap root'(n2w 0)off Sep Rb ltac:(reflexivity) Low). }
exists ns,next;split;[exact(KeepSlot 40 ns ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ns)|split;[exact(KeepSlot 64 next ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) S64)|]].
intros i v I Tag Val;assert(Ib:w2n i<=cap)by lia.
assert(Away:forall o,o<32 ->o<>0 ->memory t(node_field_word ns i(n2w o))=memory s(node_field_word ns i(n2w o))).
{ intros o O O0;apply Frame.
- intro E;exact(header_outside_nodes tab ns cap i(n2w o)24 Sep Ib ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]) ltac:(lia)(eq_sym E)).
- intro E;exact(header_outside_nodes tab ns cap i(n2w o)56 Sep Ib ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]) ltac:(lia)(eq_sym E)).
- intro E;exact(header_outside_nodes tab ns cap i(n2w o)72 Sep Ib ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]) ltac:(lia)(eq_sym E)).
- intro E;exact(node_offsets_distinct ns i root' o 0 O ltac:(lia) O0 E). }
unfold node_link in Tag,Val;rewrite Away in Tag,Val by lia.
exact(Alloc i v I Tag Val).
- assert(Many':1<w2n pos)by lia.
destruct(indexed_successful_delete s t tab ns ord root(n2w(table_bytes r))pos cap live tag Index C T Run)as(leaf & L & Tg & _ & M).
assert(D:leaf<>root)by(intro E;apply(multiple_entries_internal_root _ _ _ _ _ _ _ _ _ _(conj Index(conj Links Entries))Many');now rewrite <-E).
pose proof Index as(_ & _ & _ & _ & _ & _ & _ & (Ordered & _ & BoundLive & Leaves) & _).
assert(Pos16:w2n(lookup_word(memory s)ns leaf 16)<=cap)by exact(proj1(Leaves leaf L Tg)).
assert(Tags:forall i,live i ->memory s(node_field_word ns i(n2w 24))=Word(tag i))by(intros i Li;exact(proj1(proj1(Ordered i Li)))).
pose proof(delete_allocated_terminals s t tab leaf ns ord cap root bits live tag next owns(slot_load s tab 40 ns Ns)(slot_load s tab 48 ord Ord48) R
BoundLive Pos16 Links Tags L D ltac:(lia) M Alloc)as At.
pose proof Ready as(_ & _ & _ & _ & Ak & _).
destruct(returning_linked_delete s t r pos next live tag slots root Ak Many' Row C T Run)as(leaf' & _ & _ & _ & Post).
exact(row_owned_terminals t r _ _ _ _ _ _ _ owns Post At).
Qed.
End Qz11aa.

Module Qz11ab.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qz68b Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qz682 Qze96 Qz675 Qzc06 Qz670 Qz150 Qz14e Qz4a Qz683 Qzead Qz151 Qz527 Qz184 Qz189 Qz16b Qz3 Qz1 Qz18.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The storage builder invariant with the storage table in reusable form (free list allowed). *)
Definition reusable_storage_state {F}(s:state 64 F) heap r(R:word 64->N->Prop):=
table_bytes r=32 /\truncate_row s heap r /\apart_from R r /\owned_terminal_table s(table_address r)(n2w 32*n2w 8)%w(fun l=>R l 24).



Lemma segment_cells_apart b len b' len'(a a':word 64):
segment_apart b len b' len' ->contained_word b len a ->contained_word b' len' a' ->a<>a'.
Proof. unfold segment_apart,contained_word;intros Ap C C' ->;lia. Qed.

Lemma regions_kept {F}(s t:state 64 F) heap stop R out:
storage_regions_inv s heap R out ->heap_ptr_at t stop ->aligned 3 stop ->w2n heap<=w2n stop<=w2n heap_limit ->
(forall b len a,R b len ->contained_word b len a ->memory t a=memory s a) ->storage_regions_inv t stop R out.
Proof.
intros(Below & Data & Disj & Formed & Ro & _ & _ & _) Ht At Bound Keep.
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
split;[intros b len H;destruct(Below b len H);lia|split;[exact(insert_list_data s t out R heap Below Data Keep)|]].
split;[exact Disj|split;[|split;[exact Ro|split;[exact Ht|split;[exact At|lia]]]]].
intros l Rl;destruct(Formed l Rl)as(d & u & c & Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_ & _ & L3).
assert(Room:w2n l+24<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
apply(sep_list_kept s t out l d u c Room);[|exact Sl].
intros off In;exact(Keep l 24 _ Rl(header_contained l off In Room)).
Qed.

(* Lookups on a reusable row with owned terminals return owned values. *)
Lemma linked_outer_values {F}(s:state 64 F)hp r bits owns:
bits=(n2w(table_bytes r)*n2w 8)%w ->truncate_row s hp r ->owned_terminal_table s(table_address r)bits owns ->outer_values s(table_address r)owns.
Proof.
intros -> (Ready & [Empty|(pos & next & live & tag & slots & root & P & Row)]) Owned;[left;exact Empty|right].
pose proof(row_records s r pos next live tag slots root _ owns Row Owned)as Alloc.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & (Index & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & Len & _ & _ & Ns & _).
pose proof Index as(_ & _ & _ & _ & _ & _ & Root & (Ordered & Top & _) & _).
exists(n2w(table_bytes r)),(array_nodes(table_arrays_at r)),root,live,tag.
split;[exact Len|split;[exact Ns|split;[exact Root|split;[exact Ordered|split;[exact Top|split]]]]].
- intros i Li E;pose proof(Bound i Li)as B;rewrite E in B;change(0<0<w2n next)in B;lia.
- intros i v Li Ti Val;apply(Alloc i v(Bound i Li));[|exact Val].
destruct(Ordered i Li)as((Tg & _) & _);unfold node_link in *;rewrite Tg,Ti;reflexivity.
Qed.

(* A step that keeps every word of the table's segments keeps the owned terminals. *)
Lemma owned_terminal_segments {F}(s t:state 64 F)hp r bits owns:
truncate_row s hp r ->memaddrs t=memaddrs s ->
(forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
owned_terminal_table s(table_address r)bits owns ->owned_terminal_table t(table_address r)bits owns.
Proof.
intros((_ & _ & _ & (_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _ & _ & Nx & _)) & _) Dom Same(ns0 & nx0 & S40 & S64 & Rows).
pose proof Lay as((TR & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as H64.
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(E40:ns0=array_nodes(table_arrays_at r))by(destruct Ns as[_ N];destruct S40 as[_ A];unfold gas_cell in *;rewrite N in A;injection A as <-;reflexivity).
assert(E64:nx0=next)by(destruct H64 as[_ N];destruct S64 as[_ A];unfold gas_cell in *;rewrite N in A;injection A as <-;reflexivity).
subst ns0 nx0.
assert(Hdr:forall off(x:word 64),off+8<=88 ->leaf_table_slot s(table_address r)off x ->leaf_table_slot t(table_address r)off x).
{ intros off x O[D G];split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite Same with(b:=table_address r)(len:=88);[exact G|unfold instance_segments,array_segments,table_segment;left;split;reflexivity|]].
unfold contained_word;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists(array_nodes(table_arrays_at r)),next;split;[exact(Hdr 40 _ ltac:(lia)Ns)|split;[exact(Hdr 64 next ltac:(lia)H64)|]].
intros i v I Tag Val;change(0<w2n next<=array_capacity(table_arrays_at r))in Nx.
set(ns:=array_nodes(table_arrays_at r))in *;set(cap:=array_capacity(table_arrays_at r))in *.
assert(Ib:w2n i<=cap)by lia.
assert(Room:w2n ns+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Cell:forall o,o+8<=32 ->memory t(node_field_word ns i(n2w o))=memory s(node_field_word ns i(n2w o))).
{ intros o O8;assert(Ow:w2n(n2w o:word 64)=o)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(o<18446744073709551616);lia]).
apply Same with(b:=ns)(len:=(cap+1)*32);[unfold instance_segments,array_segments,table_segment;right;right;left;split;reflexivity|].
unfold contained_word;rewrite(bounded_node_field ns i(n2w o)cap Room Ib)by lia;rewrite Ow;lia. }
unfold node_link in Tag,Val;rewrite Cell in Tag,Val by lia;exact(Rows i v I Tag Val).
Qed.

Lemma owned_terminal_mono {F}(s:state 64 F) tab bits(owns owns':word 64->Prop):
(forall v,owns v ->owns' v) ->owned_terminal_table s tab bits owns ->owned_terminal_table s tab bits owns'.
Proof. intros W(ns & nx & A & B & Rows);exists ns,nx;split;[exact A|split;[exact B|intros i v I T V;exact(W _(Rows i v I T V))]]. Qed.

(* Every segment of a truncate_row ends at or below its heap bound. *)
Lemma row_segments_below {F}(s:state 64 F)hp r c k:truncate_row s hp r ->instance_segments r c k ->w2n c+k<=w2n hp.
Proof.
intros((_ & _ & Wide & (_ & _ & _ & _ & End & pos & next & live & slots & Lay & _)) & _) Seg.
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold instance_segments,array_segments,table_segment in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
unfold Qzc08.table_stride in *;lia.
Qed.

(* A step that writes only inside R or at or above the heap bound, and may add regions at or
   above it, keeps the reusable storage table. *)
Lemma reusable_state_step {F}(s t:state 64 F) heap stop r(R R':word 64->N->Prop):
reusable_storage_state s heap r R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,outside_regions R a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->(forall l,R l 24 ->R' l 24) ->
reusable_storage_state t stop r R'.
Proof.
intros(B32 & Row & Apart & Owned) Le Dom Be Keep Ext Mono.
assert(Same:forall c k a,instance_segments r c k ->contained_word c k a ->memory t a=memory s a).
{ intros c k a Seg Ca;pose proof(row_segments_below s heap r c k Row Seg)as Below.
apply Keep;[|unfold contained_word in Ca;lia].
intros b len Rb;exact(apart_outside b len c k a(Apart b len c k Rb Seg)(proj1 Ca)(proj2 Ca)). }
split;[exact B32|split;[exact(raise_row_bound t heap stop r(truncate_row_segments s t heap r Row Dom Be Same)Le)|split]].
- intros b len c k R'b Seg;destruct(Ext b len R'b)as[Rb|High];[exact(Apart b len c k Rb Seg)|].
pose proof(row_segments_below s heap r c k Row Seg);right;lia.
- exact(owned_terminal_mono t _ _ _ _ Mono(owned_terminal_segments s t heap r _ _ Row Dom Same Owned)).
Qed.

(* htab_set of a protected list header under a supported key. *)



(* htab_del on the reusable storage table. *)



(* bal_list_remove_idx(sl.1, 40, idx) on a protected storage list. *)
End Qz11ab.

Module Qz11ac.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d Qz67 Qz1c6 Qzc3 Qzfbb Qz81.
Import Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158 Qz680 Qz68f Qz676.
Import Qz88a Qz1198 Qz119a Qz119b Qz119c.

Import Qz1045 Qz1086 Qz1199 Qz10f5 Qz10f9 Qz1044 Qz105e Qzfe7.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* add_storage_write after bal_ensure_account and t:=ad[0]. *)
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition write_miss:prog 64:=Seq(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")[Const(n2w 40);Const(n2w 2)])
(Call(Some(None,None))(strlit "htab_set")[loc "t";loc "slot";loc "l"]).
Definition write_hit:prog 64:=Assign Local(strlit "l")(RField 1(loc "m")).
Definition write_choice:prog 64:=If(Cmp Equal(RField 0(loc "m"))(Const(n2w 0)))write_miss write_hit.
Definition write_upsert:prog 64:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[loc "l";Const(n2w 40);loc "idx"]
(Seq(Store(Op Add[loc "e";Const(n2w 8)])(loc "new_value"))(panLang.Return(Const(n2w 0)))).
Definition write_lookup:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[loc "t";loc "slot"]
(Dec(strlit "l")One(Const(n2w 0))(Seq write_choice write_upsert)).
Example write_body_shape:function_body guestFn_add_storage_write=
DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](Dec(strlit "t")One(panLang.Load One(Op Add[loc "ad";Const(n2w 0)]))write_lookup).
Proof. vm_compute;reflexivity. Qed.

Lemma inv_frame {F}(s t:state 64 F) heap tab R out:
state_frame t=state_frame s ->storage_builder_inv s heap tab R out ->storage_builder_inv t heap tab R out.
Proof. intros Fr I;change(storage_builder_inv(state_frame t)heap tab R out);rewrite Fr;exact I. Qed.

Lemma local_after_set {F}(s:state 64 F) x v k:k<>x ->FLOOKUP(locals(set_var x v s))k=FLOOKUP(locals s)k.
Proof. intro N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma local_at_set {F}(s:state 64 F) x v:FLOOKUP(locals(set_var x v s))x=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.

Example new_decl:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)).
Proof. vm_compute;reflexivity. Qed.
Example set_decl:FLOOKUP guest_table(strlit "htab_set")=
Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Example upsert_decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=
Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)).
Proof. vm_compute;reflexivity. Qed.




(* Missing row: l := lst_new(40, 2); htab_set(t, slot, l). *)






(* e := lst_upsert_idx(l, 40, idx); [e+8] := new_value; return 0. *)



(* m := htab_get(t, slot); l := 0; (miss: lst_new/htab_set | hit: l := m.1); upsert; store. *)
End Qz11ac.

Module Qz11ad.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Open Scope N_scope.
Local Opaque evaluate guest_table.


(* remove_storage_write after t:=m.1[0]: sl:=htab_get(t,slot); if !sl.0 return 0;
   bal_list_remove_idx(sl.1,40,idx); if [sl.1+8]=0 then htab_del(t,slot); return 0. *)
Definition remove_guard:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))panLang.Skip.
Definition remove_drop:prog 64:=If(Cmp Equal(panLang.Load One(Op Add[RField 1(Var Local(strlit "sl"));Const(n2w 8)]))(Const(n2w 0)))
(Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "slot")])panLang.Skip.
Definition remove_call:prog 64:=Call(Some(None,None))(strlit "bal_list_remove_idx")[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")].
Definition remove_lookup:prog 64:=DecCall(strlit "sl")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "slot")]
(Seq remove_guard(Seq remove_call(Seq remove_drop(panLang.Return(Const(n2w 0)))))).


Example remove_decl:FLOOKUP guest_table(strlit "bal_list_remove_idx")=
Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_bal_list_remove_idx,One)).
Proof. vm_compute;reflexivity. Qed.
Example del_decl:exists ps,FLOOKUP guest_table(strlit "htab_del")=Some(ps,(function_body guestFn_htab_del,One)) /\
ps=[(strlit "t",One);(strlit "key",One)].
Proof. eexists;split;[vm_compute;reflexivity|reflexivity]. Qed.

Lemma return_not_none {F}(s t:state 64 F) e:evaluate(panLang.Return e,s)<>(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[destruct(_<=?_)|];discriminate. Qed.
Lemma return_frame {F}(s t:state 64 F) e r:evaluate(panLang.Return e,s)=(r,t) ->state_frame t=state_frame s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[destruct(_<=?_)|];intro E;injection E as _ <-;reflexivity. Qed.
End Qz11ad.

Module Qz11ae.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* All account storage tables of the builder: each record's slot 0 names a reusable 32-byte
   table; tables are pairwise apart; records lie below the heap, outside R and outside every
   table segment. *)
Definition group_state {F}(s:state 64 F) heap(rows:word 64->table_instance->Prop)(R:word 64->N->Prop):=
(forall rec r,rows rec r ->memory s rec=Word(table_address r) /\memaddrs s rec /\reusable_storage_state s heap r R /\
outside_regions R rec /\88<=w2n rec /\w2n rec+24<=w2n heap) /\
(forall rec r rec' r',rows rec r ->rows rec' r' ->(forall c k,instance_segments r c k ->segment_apart rec' 24 c k) /\
(table_address r=table_address r' ->rec=rec' /\r=r') /\(table_address r<>table_address r' ->apart_from(instance_segments r')r)).
Definition group_builder_inv {F}(s:state 64 F) heap rows R out:=group_state s heap rows R /\storage_regions_inv s heap R out.
Definition replace_row(rows:word 64->table_instance->Prop) rec0 r1:word 64->table_instance->Prop:=
fun rec r=>(rec<>rec0 /\rows rec r) \/(rec=rec0 /\r=r1).

Lemma row_segment_bounds {F}(s:state 64 F)hp r c k:
truncate_row s hp r ->instance_segments r c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(row_segments_below s hp r c k Row Seg)as B.
destruct Row as((Base & _ & Wide & (Min & _ & _ & _ & End & pos & next & live & slots & Lay & _)) & _).
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold instance_segments,array_segments,table_segment in Seg;unfold sourceBase in Base;
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity,Qzc08.table_stride in *;nia.
Qed.

Lemma group_state_step {F}(s t:state 64 F) heap stop rows(R R':word 64->N->Prop):
group_state s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,outside_regions R a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->(forall l,R l 24 ->R' l 24) ->
group_state t stop rows R'.
Proof.
intros(Rows & Pairs) Le Dom Be Keep Ext Mono;split;[|exact Pairs].
intros rec r H;destruct(Rows rec r H)as(G & Ma & St & Out & B1 & B2).
split;[rewrite Keep by(first[exact Out|lia]);exact G|split;[rewrite Dom;exact Ma|split;[exact(reusable_state_step s t heap stop r R R' St Le Dom Be Keep Ext Mono)|]]].
split;[|lia].
intros b len R'b;destruct(Ext b len R'b)as[Rb|High];[exact(Out b len Rb)|left;lia].
Qed.

(* One table operation on row rec0 (r0 becomes r1, possibly relocated above the heap) whose
   writes avoid every protected region outside r0's segments. *)
Lemma group_table_step {F}(s t:state 64 F) heap stop rows R rec0 r0 r1:
let a0:=table_arrays_at r0 in
group_state s heap rows R ->rows rec0 r0 ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall base bytes x,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->
table_outside_segment base bytes(table_address r0)(array_keys a0)(array_nodes a0)(array_order a0)(array_capacity a0)(Qzc08.table_stride r0) ->
contained_word base bytes x ->memory t x=memory s x) ->
reusable_storage_state t stop r1 R ->table_address r1=table_address r0 ->
(forall c k,instance_segments r1 c k ->instance_segments r0 c k \/w2n heap<=w2n c) ->
group_state t stop(replace_row rows rec0 r1)R.
Proof.
intros a0(Rows & Pairs) H0 Le Dom Be Frame St1 Addr Segs.
destruct(Rows rec0 r0 H0)as(G0 & M0 & (_ & Row0 & _) & _ & _ & _).
assert(RecKeep:forall rec r,rows rec r ->memory t rec=memory s rec).
{ intros rec r H;destruct(Rows rec r H)as(_ & _ & _ & _ & B1 & B2).
apply(Frame rec 24 rec B1 ltac:(lia) B2);[|unfold contained_word;lia].
apply(proj1(apart_as_segments(fun b n=>b=rec /\n=24)r0));[|split;reflexivity].
intros b n c k(-> & ->)Seg;exact(proj1(Pairs rec0 r0 rec r H0 H)c k Seg). }
split.
- intros rec r[(Ne & H)|(-> & ->)].
+ destruct(Rows rec r H)as(G & Ma & (B32 & Row & Ap & Ow) & Out & B1 & B2).
assert(Na:table_address r0<>table_address r)by(intro E;destruct(proj1(proj2(Pairs rec0 r0 rec r H0 H))E)as(E1 & _);exact(Ne(eq_sym E1))).
assert(Same:forall c k x,instance_segments r c k ->contained_word c k x ->memory t x=memory s x).
{ intros c k x Seg Cx;destruct(row_segment_bounds s heap r c k Row Seg)as(C1 & C2 & C3).
apply(Frame c k x C1 C2 C3);[|exact Cx].
exact(proj1(apart_as_segments(instance_segments r)r0)(proj2(proj2(Pairs rec0 r0 rec r H0 H))Na)c k Seg). }
split;[rewrite(RecKeep rec r H);exact G|split;[rewrite Dom;exact Ma|split;[|split;[exact Out|lia]]]].
split;[exact B32|split;[exact(raise_row_bound t heap stop r(truncate_row_segments s t heap r Row Dom Be Same)Le)|split;[exact Ap|]]].
exact(owned_terminal_segments s t heap r _ _ Row Dom Same Ow).
+ destruct(Rows rec0 r0 H0)as(_ & _ & _ & Out & B1 & B2).
split;[rewrite(RecKeep rec0 r0 H0),G0,Addr;reflexivity|split;[rewrite Dom;exact M0|split;[exact St1|split;[exact Out|lia]]]].
- assert(Hi:forall rec r c k,rows rec r ->instance_segments r c k ->w2n c+k<=w2n heap).
{ intros rec r c k H Seg;destruct(Rows rec r H)as(_ & _ & (_ & Row & _) & _);exact(proj2(proj2(row_segment_bounds s heap r c k Row Seg))). }
assert(Rb:forall rec r,rows rec r ->w2n rec+24<=w2n heap)by(intros rec r H;destruct(Rows rec r H)as(_ & _ & _ & _ & _ & B);exact B).
intros rec r rec' r'[(Ne & H)|(-> & ->)][(Ne' & H')|(-> & ->)].
+ exact(Pairs rec r rec' r' H H').
+ destruct(Pairs rec r rec0 r0 H H0)as(P1 & P2 & P3).
split;[exact P1|split;[intro E;rewrite Addr in E;destruct(P2 E)as(E1 & _);contradiction|]].
intros Na b n c k Sb Sc;rewrite Addr in Na;destruct(Segs b n Sb)as[S0|High];[exact(P3 Na b n c k S0 Sc)|].
pose proof(Hi rec r c k H Sc);right;lia.
+ destruct(Pairs rec0 r0 rec' r' H0 H')as(P1 & P2 & P3).
split;[intros c k Sc;destruct(Segs c k Sc)as[S0|High];[exact(P1 c k S0)|pose proof(Rb rec' r' H');left;lia]|].
split;[intro E;rewrite Addr in E;destruct(P2 E)as(E1 & _);exfalso;exact(Ne'(eq_sym E1))|].
intros Na b n c k Sb Sc;rewrite Addr in Na;destruct(Segs c k Sc)as[S0|High];[exact(P3 Na b n c k Sb S0)|].
pose proof(Hi rec' r' b n H' Sb);left;lia.
+ destruct(Pairs rec0 r0 rec0 r0 H0 H0)as(P1 & _ & _).
split;[intros c k Sc;destruct(Segs c k Sc)as[S0|High];[exact(P1 c k S0)|pose proof(Rb rec0 r0 H0);left;lia]|].
split;[intros _;split;reflexivity|intros Na;contradiction].
Qed.

Lemma group_rows_functional {F}(s:state 64 F) heap rows R rec r r':
group_state s heap rows R ->rows rec r ->rows rec r' ->r=r'.
Proof.
intros(Rows & Pairs) H H';destruct(Rows rec r H)as(G & _);destruct(Rows rec r' H')as(G' & _).
rewrite G in G';injection G' as E;exact(proj2(proj1(proj2(Pairs rec r rec r' H H'))E)).
Qed.
Lemma group_state_iff {F}(s:state 64 F) heap rows rows' R:
(forall rec r,rows' rec r ->rows rec r) ->(forall rec r,rows rec r ->rows' rec r) ->group_state s heap rows R ->group_state s heap rows' R.
Proof.
intros A B(Rows & Pairs);split;[intros rec r H;exact(Rows rec r(A _ _ H))|intros rec r rec' r' H H';exact(Pairs rec r rec' r'(A _ _ H)(A _ _ H'))].
Qed.


Lemma ginv_frame {F}(s t:state 64 F) heap rows R out:
state_frame t=state_frame s ->group_builder_inv s heap rows R out ->group_builder_inv t heap rows R out.
Proof.
intros Fr((Rows & Pairs) & Reg);split;[split;[|exact Pairs]|change(storage_regions_inv(state_frame t)heap R out);rewrite Fr;exact Reg].
intros rec r H;destruct(Rows rec r H)as(G & Ma & (B & Row & Ap & Ow) & Rest).
split;[change(memory(state_frame t)rec=Word(table_address r));rewrite Fr;exact G|split;[change(memaddrs(state_frame t)rec);rewrite Fr;exact Ma|split;[|exact Rest]]].
split;[exact B|split;[exact(truncate_row_frame s t heap r Fr Row)|split;[exact Ap|]]].
change(owned_terminal_table(state_frame t)(table_address r)(n2w 32*n2w 8)%w(fun l=>R l 24));rewrite Fr;exact Ow.
Qed.

(* htab_del on one account's storage table. *)









Example remove_body_exact:function_body guestFn_remove_storage_write=
DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]
(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))panLang.Skip)
(Dec(strlit "t")One(panLang.Load One(Op Add[RField 1(Var Local(strlit "m"));Const(n2w 0)]))remove_lookup)).
Proof. vm_compute;reflexivity. Qed.

(* The full remove_storage_write(addr, slot, idx): look up the account record in bal_accounts,
   return on a miss, otherwise t := rec[0] names the account's storage table. *)
End Qz11ae.

Module Qz11af.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qz11ae Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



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
Import Parameters.
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f.
Import Qz14a Qzd4 Qz8c Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz40.
Import Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d Qz155 Qz9e Qz16b.
Import Qz16c Qz16d Qz17e Qz183 Qz186 Qz14e Qz153 Qz184 Qz187 Qz188 Qz189 Qz501.
Import Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536 Qz53c Qz535.
Import Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505 Qz527 Qz528.
Import Qz52c Qz531 Qz151 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz158 Qz14b Qz54 Qz509.
Import Qz507 Qz165 Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze96 Qze9d.
Import Qze94 Qze95 Qzc06 Qzc08 Qze9e Qze97 Qze9f Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qzea3 Qzea7 Qz2f5 Qze9a Qzead Qzec7 Qzd9b Qzec8 Qzed6 Qzed7.
Import Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d Qzee1 Qzeb2 Qzee2 Qz663.
Import Qz63e Qz66e.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma g_byte_addresses tab keys nodes order cap stride key size:
array_ranges tab nodes order cap ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
forall j,j<size ->let a:=byte_align(byte_offset key j) in (outside_array a keys((cap+1)*stride) /\outside_array a tab 88) /\
away_from_links tab nodes cap a /\forall pos,w2n pos<=cap ->a<>order_slot order pos.
Proof.
intros(Header & Room & Lim)(_ & Q) Fit j J a.
destruct(Q a(ex_intro _ j(conj J eq_refl)))as(OH & OK & ON & OO).
split;[exact(conj OK OH)|split;[split|]].
- intros off O Eq;rewrite Eq in OH;unfold outside_array in OH;rewrite frame_slot_offset in OH by(pose proof(w2n_lt nodes);lia);lia.
- intros idx off Bd O Eq;rewrite Eq in ON;unfold outside_array in ON.
assert(Ow:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(bounded_node_field nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia)Bd ltac:(lia))in ON;lia.
- intros pos Pos Eq;rewrite Eq in OO;unfold outside_array in OO;rewrite(order_slot_unsigned _ _ _ Lim Pos)in OO;lia.
Qed.
Lemma g_slot_outside(a keys idx:word 64) stride size cap:
outside_array a keys((cap+1)*stride) ->w2n idx<=cap ->size<=stride ->
w2n a+8<=w2n keys+w2n idx*stride \/w2n keys+w2n idx*stride+size<=w2n a.
Proof. unfold outside_array;intros[L|H] I W;[left;nia|right;nia]. Qed.

Lemma g_leaf_copy_separated {F} (s t:state 64 F) tab keys (nodes:word 64) idx stride size :
code s=guest_table -> has_word s (strlit "t") tab ->
memaddrs s (tab+n2w 32)%w -> gas_cell s tab 32=panSem.Word keys ->
has_word s (strlit "n") (n2w idx) -> has_word s (strlit "stride") (n2w stride) -> has_word s (strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(leaf_copy,s)=(None,t) ->
locals t=locals s /\ (forall off,off+8<=88 -> gas_cell t tab off=gas_cell s tab off) /\
(forall a,w2n a+8<=w2n keys+idx*stride \/ w2n keys+idx*stride+size<=w2n a -> memory t a=memory s a) /\
Qzcb.work_at s leaf_copy (49+96*(size/8+size mod 8)).
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert (D:eval s leaf_copy_dest=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite (header_read_at _ _ _ _ T Dom Key),I,Str.
change (Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof (frame_slot_offset keys (idx*stride) Addr) as Address.
destruct (copy_call_range s t leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) _ size C D Len Fit ltac:(rewrite Address;pose proof (w2n_lt nodes);lia) Run) as (Loc & O).
split;[exact Loc|split;[intros off B;apply O;left;rewrite Address,frame_slot_offset by (pose proof(w2n_lt keys);lia);lia|split]].
- intros a B;apply O;rewrite Address;lia.
- pose proof (copy_call_fine s leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) size C Len Fit) as Price.
replace (49+96*(size/8+size mod 8)) with (11+(38+96*(size/8+size mod 8))) by lia;exact Price.
Qed.
Lemma g_constructed_leaf_separated {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n keys+w2n idx*stride \/ w2n keys+w2n idx*stride+size<=w2n a ->~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
destruct (g_leaf_copy_separated two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & Upper & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact (leaf_after_copy_other u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores a Out Dist CountDist).
Qed.
Lemma g_unused_leaf_separated {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n keys+w2n next*stride \/ w2n keys+w2n next*stride+size<=w2n a ->~internal_cells nodes next a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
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
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(g_constructed_leaf_separated pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp
(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) Tail a Above Out Entry CountDist).
Qed.
Theorem g_unused_leaf_keeps_query {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value key ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall d,w2n d<size*8 ->key_bit t key d=key_bit s key d.
Proof.
intros M T V Head Next Pos Layout Above Fit Run d Width.
set(j:=w2n d/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(g_byte_addresses _ _ _ _ _ _ _ _ (proj1 Layout) Above Fit j J) as ((KO & _) & (Header & Nodes) & Ord).
pose proof Layout as(_ & _ & _ & _ & Wd & _).
pose proof(g_slot_outside _ keys next stride size cap KO Next Wd) as Lo.
pose proof(g_unused_leaf_separated _ _ _ _ _ _ _ _ _ _ _ _ _ M T V Head Next Pos Layout Run) as Frame.
unfold key_bit;fold j;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run);apply Frame;[exact Lo| |apply Ord;lia|apply Header;lia|apply Header;lia].
intros(off & In & Eq);apply(Nodes next off Next ltac:(cbn [List.In] in In;lia));exact Eq.
Qed.
Lemma g_query_recycled_away tab keys nodes order cap stride key size j:
array_ranges tab nodes order cap ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->j<size ->
away_from_recycled tab nodes cap(byte_align(byte_offset key j)).
Proof.
intros R S Fit J;destruct(g_byte_addresses tab keys nodes order cap stride key size R S Fit j J)as((_ & Loc) & Away & _).
split;[exact Away|intro E;rewrite E in Loc;unfold outside_array in Loc;rewrite frame_slot_offset in Loc by(destruct R as(Floor & _);pose proof(w2n_lt nodes);lia);lia].
Qed.

Theorem g_recycled_leaf_key_facts {F} (s t:state 64 F) tab keys nodes order pos size stride cap root nl successor frontier n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->node_header s tab nl frontier cap stride ->nl<>n2w 0 ->valid_field s nodes nl 0 successor ->
rollback_tree s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
staged_key_facts t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head NZ NextLink Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as (Ranges & Low & Room & _ & Width & _);pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);pose proof(proj1 Above)as KR;nia. }
assert(H72:forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w).
{ intros j J Eq;pose proof(proj2(proj1(g_byte_addresses tab keys nodes order cap stride key size Ranges Above SR j J)))as Where.
rewrite Eq in Where;unfold outside_array in Where;rewrite frame_slot_offset in Where by(pose proof(w2n_lt keys);destruct Ranges as(Floor & _);lia);lia. }
pose proof(recycled_leaf_bits s t tab nl frontier size stride keys nodes order pos cap value key ret K SR Sep
H72
M T V Head NZ B Pos Lay Run) as Copy.
destruct(recycled_leaf_old_records s t tab nl successor frontier size stride keys nodes order pos cap value ret M T V Head NZ NextLink B Pos Lay Run) as (Keep & _).
pose proof Tree as (O & _ & Bound & _).
assert(Field:forall i off,live i ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite <-E;exact L|exact J]).
assert(Tr:rollback_tree t nodes root bits cap live tag).
{ apply(rollback_tree_transfer s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag) by(intros i b L I;unfold node_word;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite <-Eq;exact L|exact(Bound i L)]. }
split;[exact(move_split_key_facts s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr) Sub Cut Links Old Facts)|].
assert(Qsame:key_bit t key d=key_bit s key d).
{ set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(g_byte_addresses tab keys nodes order cap stride key size Ranges Above SR j J)as((Loc & _) & (Hdr & Node) & Ord).
unfold key_bit;fold j;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run).
apply(recycled_leaf_write_exclusions s t tab nl frontier size stride keys nodes order pos cap value ret M T V Head NZ B Pos Lay Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n nl*stride \/w2n keys+w2n nl*stride+size<=w2n(byte_align(byte_offset key j))).
exact(g_slot_outside _ keys nl stride size cap Loc B Width).
- intros(off & In & Eq);apply(Node nl off B ltac:(cbn[List.In]in In;lia));exact Eq.
- apply Ord;lia.
- apply Hdr;lia.
- apply H72;exact J. }
split;[now rewrite Qsame|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as (Path & Leaf & _);destruct(transport_descendant s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity) Path Sub) as (Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.

Theorem g_separated_leaf_key_facts {F} (s t:state 64 F) tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->node_header s tab(n2w 0)nl cap stride ->
rollback_tree s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
staged_key_facts t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as (Ranges & Low & Room & _ & Width & _);pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);pose proof(proj1 Above)as KR;nia. }
pose proof(unused_leaf_bits s t tab nl size stride keys nodes order pos cap value key ret K SR Sep
ltac:(intros j J;apply(proj1(proj1(proj2(g_byte_addresses tab keys nodes order cap stride key size Ranges Above SR j J)))64);lia)
M T V Head B Pos Lay Run) as Copy.
destruct(unused_leaf_old_records s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run) as (Keep & _).
pose proof Tree as (O & _ & Bound & _).
assert(Field:forall i off,live i ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite <-E;exact L|exact J]).
assert(Tr:rollback_tree t nodes root bits cap live tag).
{ apply(rollback_tree_transfer s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag) by(intros i b L I;unfold node_word;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite <-Eq;exact L|exact(Bound i L)]. }
split;[exact(move_split_key_facts s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr) Sub Cut Links Old Facts)|].
split;[rewrite(g_unused_leaf_keeps_query s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above SR Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as (Path & Leaf & _);destruct(transport_descendant s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity) Path Sub) as (Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.

Theorem g_publish_separated_split {F} (s t:state 64 F) tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
initialized_split s tab keys nodes order root size stride pos ni nl n p d cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
key_bit s key d=Some side ->key_bit s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->key_bit s(stored nl)q=key_bit s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->key_bit s(stored x)d=Some(negb side)) ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size(pos+n2w 1)%w cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored (Layout & (Root & Tree & TL & Back & Entries) & Parent & TI & D8 & D16) NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(node_word s nodes nl 16)<=cap) by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(general_splice_indexed s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run) as Done.
pose proof Layout as (Ranges & BI & _ & Low & _ & _ & _ & _ & _ & Ns & _).
pose proof Tree as (Ordered & _ & Bounds & _);pose proof Done as (_ & _ & _ & _ & _ & _ & _ & (NewTree & _) & _).
pose proof Ranges as (Hdr & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:size*8<dimword 64) by(change(dimword 64) with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap) by(destruct Parent as [(-> & _)|(V & _)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p) by(destruct Parent as [(-> & _)|(V & _)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->recorded_edge s nodes p n) by(intro V;destruct Parent as [(Z & _)|(_ & _ & H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->away_from_links tab nodes cap(split_byte_cell(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j) by(apply byte_offset_value;pose proof(w2n_lt nodes);nia).
change(away_from_links tab nodes cap(byte_align(byte_offset(stored i)j)));apply(key_byte_away _ _ _ _ _ Ranges);lia. }
assert(Away:away_from_links tab nodes cap(split_byte_cell key d)).
{ pose proof(proj1(proj2(Ordered n Sub))) as Bound;change(w2n(tag n)<=w2n bits) in Bound.
assert(B:w2n d/8<size) by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(g_byte_addresses tab keys nodes order cap stride key size Ranges Above SR (w2n d/8) B))). }
split;[exact Done|rewrite <-word_mul_n2w;exact(relink_preserves_key_routing s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T (header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) I L N P K D Run)].
Qed.

Theorem g_fresh_internal_routed {F} (s t:state 64 F) tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
staged_key_facts s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
unused_node_header s tab ni(n2w cap) ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored count Layout (Root & Tree & TL & Back & Entries) NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict (Facts & Query & NewBit & Earlier) Room Width Above SR Head Code Bit T L N P K Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Layout as (Ranges & BI & Count & Low & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(node_field_word nodes ni(n2w off))).
{ intros off Test;apply(unused_internal_domains entry z tab nodes ni (n2w cap) d id Code eq_refl eq_refl Head Ix Ns Call);cbn [List.In];intuition congruence. }
destruct(unused_internal_frame entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call) as (-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:leaf_array_layout pre tab ni size stride keys nodes order count cap) by exact(leaf_layout_transfer s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as (_ & Top & Bounds & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:initialized_split pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|change(gas_cell z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as (Val & DomL);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count) in J;destruct(Entries j J) as (v & E & Valid);exists v;split;[change(memory pre) with (memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(unused_internal_bytes entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call) as Bytes.
pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(W:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits) by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->key_bit pre(stored i)q=key_bit s(stored i)q).
{ intros i q B Q;change(key_bit pre) with (key_bit z);unfold key_bit;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
apply(key_byte_away _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w) with (w2n(byte_offset(stored i)j));rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag) by(intros i b V H;unfold node_word;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(move_split_key_facts s pre nodes nodes bits live tag stored stored n witness d side (proj1 Tree)(proj1 Tr) Sub BoundD Links ltac:(intros;apply Stable;auto) Facts) as (Located & Leaf & Part & Prefix & Opp).
assert(Witness:live witness) by(exact(proj1(transport_descendant pre pre nodes nodes bits live tag (proj1 Tr) n witness ltac:(unfold link_frame;intros;reflexivity) Located Sub))).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored).
apply(g_publish_separated_split pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(key_bit z key d=Some side);unfold key_bit;rewrite Bytes;[exact Query|apply(proj1(proj2(g_byte_addresses tab keys nodes order cap stride key size Ranges Above SR (w2n d/8) ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(key_bit pre(stored nl)q=key_bit pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q (Bounds witness Witness) ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- apply bind_other;[discriminate|exact K].
- apply bind_other;[discriminate|exact Bit].
- exact Tail.
Qed.

Theorem g_recycled_internal_routed {F} (s t:state 64 F) tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side successor ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
staged_key_facts s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
leaf_table_slot s tab 72 ni ->valid_field s nodes ni 0 successor ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored count Layout (Root & Tree & TL & Back & Entries) NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict (Facts & Query & NewBit & Earlier) Room Width Above SR Head Link Code Bit T L N P K Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Layout as (Ranges & BI & Count & Low & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(node_field_word nodes ni(n2w off))).
{ intros off Test;destruct(recycled_internal_effect entry z tab nodes ni successor d id Code eq_refl eq_refl Head IZ Link Ns Call)as(_ & Dom & _);apply Dom;cbn[List.In];intuition congruence. }
destruct(recycled_internal_frame entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl Head IZ Link Ns Call) as (-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:leaf_array_layout pre tab ni size stride keys nodes order count cap) by exact(leaf_layout_transfer s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as (_ & Top & Bounds & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:initialized_split pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|change(gas_cell z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as (Val & DomL);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count) in J;destruct(Entries j J) as (v & E & Valid);exists v;split;[change(memory pre) with (memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(recycled_internal_bytes entry z tab nodes ni successor cap d _ BI Code eq_refl eq_refl Head IZ Link Ns Call) as Bytes.
pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(W:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits) by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->key_bit pre(stored i)q=key_bit s(stored i)q).
{ intros i q B Q;change(key_bit pre) with (key_bit z);unfold key_bit;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
apply(stored_recycled_away _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w) with (w2n(byte_offset(stored i)j));rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag) by(intros i b V H;unfold node_word;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(move_split_key_facts s pre nodes nodes bits live tag stored stored n witness d side (proj1 Tree)(proj1 Tr) Sub BoundD Links ltac:(intros;apply Stable;auto) Facts) as (Located & Leaf & Part & Prefix & Opp).
assert(Witness:live witness) by(exact(proj1(transport_descendant pre pre nodes nodes bits live tag (proj1 Tr) n witness ltac:(unfold link_frame;intros;reflexivity) Located Sub))).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored).
apply(g_publish_separated_split pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(key_bit z key d=Some side);unfold key_bit;rewrite Bytes;[exact Query|apply(g_query_recycled_away tab keys nodes order cap stride key size (w2n d/8) Ranges Above SR ltac:(apply N.Div0.div_lt_upper_bound;lia))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(key_bit pre(stored nl)q=key_bit pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q (Bounds witness Witness) ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- apply bind_other;[discriminate|exact K].
- apply bind_other;[discriminate|exact Bit].
- exact Tail.
Qed.

Theorem g_available_internal_routed {F} (s t:state 64 F) tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
staged_key_facts s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
(unused_node_header s tab ni(n2w cap) \/(leaf_table_slot s tab 72 ni /\exists successor,valid_field s nodes ni 0 successor)) ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored count Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Mode Code Bit T L N P K Run.
destruct Mode as[Head|(Head & succ & Next)].
- exact(g_fresh_internal_routed s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Code Bit T L N P K Run).
- exact(g_recycled_internal_routed s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side succ ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Next Code Bit T L N P K Run).
Qed.

Theorem g_fresh_pair_routed {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(B:w2n next<=cap) by lia.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(in_capacity_leaf_fields entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Tag & E1 & Back).
destruct(unused_leaf_old_records entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:unused_node_header pre tab ni(n2w cap)) by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(unused_leaf_header_slot entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(g_separated_leaf_key_facts entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value (ValWord next) Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as (_ & _ & KeyRoom & _ & Width & _).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
exact(g_fresh_internal_routed pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia)) Stage NZ B ltac:(lia)
ltac:(intro Eq;rewrite Eq in IS;lia) ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1) in IS;lia) LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) ltac:(apply bind_other;[discriminate|exact Bit]) ltac:(apply bind_other;[discriminate|exact T])
(bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) ltac:(apply bind_other;[discriminate|exact K]) Tail).
Qed.

Theorem g_recycled_pair_routed {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag key witness side value ret:
let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab next frontier cap stride ->valid_field s nodes next 0 successor ->
((successor=n2w 0 /\ni=frontier) \/(successor=ni /\exists tail,valid_field s nodes ni 0 tail)) ->
w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros count bits stored Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Link Mode B BI Dist IZ Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(recycled_leaf_layout entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(recycled_leaf_effect entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (Tag & E1 & Back & KeepHeader & _).
destruct(recycled_leaf_old_records entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:unused_node_header pre tab ni(n2w cap) \/ (leaf_table_slot pre tab 72 ni /\ exists tail,valid_field pre nodes ni 0 tail)).
{ destruct Mode as [(-> & ->)|(-> & tail & Val)].
- left;intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as (Read & D);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(KeepHeader 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(g_recycled_leaf_key_facts entry z tab keys nodes order pos size stride cap root next successor frontier n witness d key side live tag value (ValWord next) Lay Head LZ Link Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as (_ & _ & KeyRoom & _ & Width & _).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
exact(g_available_internal_routed pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia)) Stage NZ B ltac:(lia)
Dist IZ LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) ltac:(apply bind_other;[discriminate|exact Bit]) ltac:(apply bind_other;[discriminate|exact T])
(bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) ltac:(apply bind_other;[discriminate|exact K]) Tail).
Qed.

Theorem g_fresh_split_linked {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qz581.slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag [] root ->w2n frontier+2<=cap ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s ns bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_row_at t r(pos+n2w 1)%w((ni+n2w 1)%w)(inserted_live live ni frontier)(inserted_tag tag ni frontier d bits)[](splice_root p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos (Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix) Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_ & NR & OR) & _);change(w2n heap_limit)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite frame_slot_offset by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite frame_slot_offset by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold pool_balance in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> & _)|(J & _)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(fresh_pair_layout s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret (conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt & Ht).
pose proof(linked_pair_insert s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(g_fresh_pair_routed s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_ & Pt & St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite frame_slot_offset by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(fresh_empty_pool t tab ns (ni+n2w 1)%w cap (table_stride r) _ Ht)|split]]].
- unfold pool_balance;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.

Theorem g_recycled_split_linked {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qz581.slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s ns bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_row_at t r(pos+n2w 1)%w(after_recycled_frontier frontier rest)(inserted_live live ni i)(inserted_tag tag ni i d bits)(tl rest)(splice_root p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct(recycled_pair_layout s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(LayT & HT & PoolT & LinkedT & BalanceT & MaxT).
destruct(inserted_live_below s r pos frontier live tag i rest root Row)as(NxT & BoundT).
destruct Row as(Lay & Head & (Free & ND & All & Link & More) & Bal & Nx & Bound & Linked & Part & Prefix).
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead] Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:array_ranges tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_ & Nodes & End);change(w2n heap_limit)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold pool_balance in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((pool_head rest=n2w 0 /\ni=frontier) \/ (pool_head rest=ni /\exists tail,valid_field s ns ni 0 tail)) /\
w2n ni<=cap /\ni<>i /\ni<>n2w 0 /\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap /\frontier<>i /\frontier<>n2w 0 /\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ] Later];subst;destruct More as(JLink & Links);unfold ni,second_node;split.
+ right;split;[reflexivity|exists(pool_head rest);split;[exact JLink|exact(pool_node_domain s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+ split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode & IB & Dist & IZ & NotLive).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct(g_recycled_pair_routed s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(pool_head rest)frontier ni n p d live tag key witness side value ret Lay(proj1 Linked)Head L Mode ltac:(lia) IB Dist IZ Room Nz NZ NotLive Dead Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run)as(_ & PT & ST).
split;[exact LayT|split;[exact HT|split;[exact PoolT|split;[exact BalanceT|split;[exact(conj NxT MaxT)|split;[exact BoundT|exact(conj LinkedT(conj PT ST))]]]]]].
Qed.

Theorem g_nongrowing_split_linked {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let i:=allocated_leaf frontier slots in let ni:=allocated_branch frontier slots in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qz581.slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s ns bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_row_at t r(pos+n2w 1)%w(allocated_frontier frontier slots)(inserted_live live ni i)(inserted_tag tag ni i d bits)(tl(tl slots))(splice_root p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(g_fresh_split_linked s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row (Room eq_refl) Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(g_recycled_split_linked s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.

Theorem g_searched_nongrowing_split {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let i:=allocated_leaf frontier slots in let ni:=allocated_branch frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
disjoint_table_query tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists p,linked_row_at t r(pos+n2w 1)%w(allocated_frontier frontier slots)(inserted_live live ni i)(inserted_tag tag ni i d bits)(tl(tl slots))(splice_root p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
change(partitioned_keys s ns live tag stored(n2w(size*8)))in Parts;change(shared_key_prefix s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0) by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 ns T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:linked_row_at u r pos frontier live tag slots root).
{ apply(linked_row_memory_frame s u);[exact(f_equal (@memory 64 F)Fr)|exact(f_equal (@memaddrs 64 F)Fr)|exact(f_equal (@be 64 F)Fr)|exact Row]. }
assert(Fu:split_key_facts u ns bits live tag stored n leaf d side)by(change(split_key_facts(state_frame u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(recorded_edge u ns)root d p n)by(change(insertion_parent live tag(recorded_edge(state_frame u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:key_bit u key d=Some side)by(change(key_bit(state_frame u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->key_bit u key q=key_bit u(stored leaf)q)by(change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
pose proof(g_nongrowing_split_linked u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(linked_row_memory_frame fin t);[exact(eq_sym(f_equal (@memory 64 F)Final))|exact(eq_sym(f_equal (@memaddrs 64 F)Final))|exact(eq_sym(f_equal (@be 64 F)Final))|exact Post].
Qed.
End Qz11af.

Module Qz11b0.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qz11ae Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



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
Import Parameters.
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f.
Import Qz14a Qzd4 Qz8c Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz40.
Import Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d Qz155 Qz9e Qz16b.
Import Qz16c Qz16d Qz17e Qz183 Qz186 Qz14e Qz153 Qz184 Qz187 Qz188 Qz189 Qz501.
Import Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536 Qz53c Qz535.
Import Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505 Qz527 Qz528.
Import Qz52c Qz531 Qz151 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz158 Qz14b Qz54 Qz509.
Import Qz507 Qz165 Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze96 Qze9d.
Import Qze94 Qze95 Qzc06 Qzc08 Qze9e Qze97 Qze9f Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qzea3 Qzea7 Qz2f5 Qze9a Qzead Qzec7 Qzd9b Qzec8 Qzed6 Qzed7.
Import Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d Qzee1 Qzeb2 Qzee2 Qz663.
Import Qz63e Qz66e.

Import Qz11af Qz11a7 Qz11a8.

Import Qz58a Qz17f Qz18c Qz590 Qz591 Qz524 Qzee4.
Import Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5 Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd.
Import Qzee5 Qze99 Qz11a1 Qz11a2.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem g_comparison_row_terminals {F}(s t:state 64 F)r pos frontier live tag slots root w key leaf ret owns:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
disjoint_table_query tab(array_keys a)nodes order cap(table_stride r)key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s nodes bits frontier owns ->valued_nongrowing_result t r pos frontier live tag slots root owns.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Own Key Len Width Leaf Live Tag A Path Run Alloc.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & Links & Orders) & Parts & Prefix).
change(0<w2n frontier<=cap)in Nx.
pose proof Index as(R & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
destruct(table_key_prefix_path s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w' & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:linked_row_at pre r pos frontier live tag slots root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:has_word pre(strlit "leaf")leaf)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(ValWord w))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes))by exact(header_read_at pre tab 40 nodes Tu ND NV).
assert(Lb:w2n leaf<=cap)by(pose proof(Before leaf Live);lia).
assert(Nb:w2n frontier<=cap+1)by lia.
pose proof(overwrite_allocated_terminals pre fin tab nodes order cap leaf w bits frontier owns ret R Lb Nb Read Iu Vu Own Up Alloc)as Af.
pose proof(proj1(overwrite_linked_row pre fin r pos frontier live tag slots root leaf(Word w)ret Ru Live ltac:(rewrite <-word_mul_n2w;exact Tag) Tu Iu Vu Up))as Post.
assert(Lt:linked_row_at t r pos frontier live tag slots root).
{ apply(linked_row_memory_frame fin t);[exact(f_equal (@memory 64 F)Frame)|exact(f_equal (@memaddrs 64 F)Frame)|exact(f_equal (@be 64 F)Frame)|exact Post]. }
assert(At:allocated_terminals t nodes bits frontier owns)by(change(allocated_terminals(state_frame t)nodes bits frontier owns);rewrite Frame;exact Af).
split;[left;exact Lt|exact(row_owned_terminals t r _ _ _ _ _ _ _ owns Lt At)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Kp:has_word pre(strlit "key")key)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(ValWord w))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Dp:has_word pre(strlit "d")d)by apply bind_same.
assert(Ru:linked_row_at pre r pos frontier live tag slots root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
destruct(g_searched_nongrowing_split pre fin r pos frontier live tag slots root d(Word w)key side leaf ret Low Al Pos Ru Room Above SR M Tp Dp Vp Kp Cut Tag Side Opp Earlier Path New)as(p0 & PostL).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
change(partitioned_keys s nodes live tag stored(n2w(size*8)))in Parts;rewrite <-word_mul_n2w in Parts;fold bits in Parts.
assert(Dist:key_bit pre key d<>key_bit pre(stored leaf)d)by(change(key_bit s key d<>key_bit s(stored leaf)d);rewrite Side,Opp;destruct side;discriminate).
destruct(insertion_setup_strict pre fin insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top Dp Cut Kp Tag Parts
Dist Path(header_read_at pre tab 40 nodes Tp ND NV)(header_read_at pre tab 56 root Tp RD RV)New)
as(u & fin2 & (n & p & I & L & P & Par & Strict & _) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab)by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Tp).
assert(Du:has_word u(strlit "d")d)by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Dp).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(ValWord w))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Vp).
assert(Ru2:linked_row_at u r pos frontier live tag slots root).
{ apply(linked_row_memory_frame s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(recorded_edge u nodes)root d p n)by(change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Au:allocated_terminals u nodes bits frontier owns)by(change(allocated_terminals(state_frame u)nodes bits frontier owns);rewrite Fr;exact Alloc).
pose proof(split_terminals u fin2 r pos frontier live tag slots root n p d w ret owns Low Al Pos Ru2 Room L Ju Strict Mu Tu Du Vu Own I P Tail Au)as Af.
assert(At:allocated_terminals t nodes bits(allocated_frontier frontier slots)owns).
{ change(allocated_terminals(state_frame t)nodes bits(allocated_frontier frontier slots)owns);rewrite Frame,<-Final;exact Af. }
assert(Lt:linked_row_at t r(pos+n2w 1)%w(allocated_frontier frontier slots)(inserted_live live(allocated_branch frontier slots)(allocated_leaf frontier slots))
(inserted_tag tag(allocated_branch frontier slots)(allocated_leaf frontier slots)d bits)(tl(tl slots))(splice_root p0(allocated_branch frontier slots)root)).
{ apply(linked_row_memory_frame fin t);[exact(f_equal (@memory 64 F)Frame)|exact(f_equal (@memaddrs 64 F)Frame)|exact(f_equal (@be 64 F)Frame)|exact PostL]. }
split;[right;exists p0,d;exact Lt|exact(row_owned_terminals t r _ _ _ _ _ _ _ owns Lt At)].
Qed.

Theorem g_nongrowing_row_terminals {F}(s t:state 64 F)r pos frontier live tag slots root w key ret owns:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s nodes(n2w size*n2w 8)%w frontier owns ->
valued_nongrowing_result t r pos frontier live tag slots root owns.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V Own K Width Run Alloc.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n frontier) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
assert(Rst:linked_row_at st0 r pos frontier live tag slots root)
by(apply(linked_row_memory_frame s st0);[exact(f_equal (@memory 64 F)F0)|exact(f_equal (@memaddrs 64 F)F0)|exact(f_equal (@be 64 F)F0)|exact Row]).
assert(Mst:mapped st0)by exact(mapped_preserved _ entry _ _ Call M).
assert(Tst:has_word st0(strlit "t")tab)by(unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl).
assert(Vst:FLOOKUP(locals st0)(strlit "value")=Some(ValWord w))by(unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Kst:has_word st0(strlit "key")key)by(unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
assert(Lst:has_word st0(strlit "klen")(n2w size))by(unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Pst:lookup_path(lookup_next st0 nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf)
by(change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path).
assert(Ast:allocated_terminals st0 nodes(n2w size*n2w 8)%w frontier owns)
by(change(allocated_terminals(state_frame st0)nodes(n2w size*n2w 8)%w frontier owns);rewrite F0;exact Alloc).
apply(valued_result_frame last);[reflexivity|].
exact(g_comparison_row_terminals st0 last r pos frontier live tag slots root w key leaf ret owns Low Al Pos Rst Room Above SR Mst Tst Vst Own Kst Lst Width L Valid Tag Adr Pst End Ast).
Qed.

Theorem valued_set_resident_key {F}(s t:state 64 F)hp r key w ret owns:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let bits:=(n2w size*n2w 8)%w in
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(Qzc08.table_stride r)key size ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->owned_terminal_table s tab bits owns ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(Qzed5.relocated_row r hp nodes order)) /\
owned_terminal_table t tab bits owns.
Proof.
intros a tab size bits (Ready & Shape) Heap Al Lim Q M T K V Own Owned Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
pose proof(proj2(proj2 Q))as Sep.
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_ & Bound & _);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{ split;[left;exact(proj2(empty_linked_set s t hp r(Word w)ret Ready Empty M T V Run))|].
exact(empty_set_terminals s t hp r w ret owns Ready Empty M T V Own Owned Run). }
set(cap:=array_capacity a).
pose proof(row_records s r pos frontier live tag slots root bits owns Row Owned)as Alloc.
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- split;[exact(growing_set_row s t hp r pos frontier live tag root key(Word w)ret Ready Pos Row Full Heap Al Lim Q M T K V Run)|].
exact(growing_set_terminals s t hp r pos frontier live tag root key w ret owns Ready Pos Row Full Heap Lim M T K V Own Run Alloc).
- pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(g_nongrowing_row_terminals s t r pos frontier live tag slots root w key ret owns Base An Pos Row Room Sep KeyFit M T V Own K Width Run Alloc)as([Old|(p & d & New)] & Out).
+ split;[left|exact Out].
split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+ split;[left|exact Out].
pose proof Lay as((_ & _ & Limit) & _ & _ & Bound & _);change(w2n heap_limit)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite frame_slot_offset;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qz11b0.

Module Qz11b1.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qz11ae Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma resident_raise tab(heap hp:word 64) keys nodes ord cap stride key size:
resident_table_query tab heap keys nodes ord cap stride key size ->w2n heap<=w2n hp ->resident_table_query tab hp keys nodes ord cap stride key size.
Proof.
intros(A & K & D) Le;split;[intros x Q;destruct(A x Q)as(B & O);split;[lia|exact O]|split;[lia|exact D]].
Qed.
End Qz11b1.

Module Qz11b2.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qz11ae Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* A freshly created empty 32-byte table (stride 32) is a reusable storage row. *)
Definition fresh_row(tab ks ns ord:word 64) half:=Build_table_instance tab 32 4(Build_table_arrays ks ns ord half).
Lemma empty_storage_row {F}(s:state 64 F) heap tab(R:word 64->N->Prop) owns:
sourceBase<=w2n tab ->empty_owned_table s heap tab 32 32 owns ->
(forall b n,R b n ->w2n b+n<=w2n tab) ->
exists ks ns ord half,reusable_storage_state s heap(fresh_row tab ks ns ord half)R /\
(forall c k,instance_segments(fresh_row tab ks ns ord half)c k ->w2n tab<=w2n c).
Proof.
intros Base(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & _) Below.
exists ks,ns,ord,half.
pose proof Lay as((TR & NR & OR) & KF & KN & _).
assert(Segs:forall c k,instance_segments(fresh_row tab ks ns ord half)c k ->w2n tab<=w2n c).
{ intros c k Seg;unfold instance_segments,array_segments,table_segment,fresh_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order table_address]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
split;[|exact Segs].
split;[reflexivity|split;[split|split]].
- split;[exact Base|split;[right;reflexivity|split;[unfold Qzc08.table_stride;cbn;lia|]]].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists(n2w 0),(n2w 1),(fun _=>False),[];split;[exact Lay|split;[exact Head|split;[exact(fresh_empty_pool s tab ns(n2w 1)(2*half)32(fun _=>False)Head)|]]].
split;[reflexivity|split;[change(0<1<=2*half);lia|split;[intros i[]|left;split;[reflexivity|split;[exact Empty|intros i[]]]]]].
- left;exact Empty.
- intros b n c k Rb Seg;pose proof(Below b n Rb);pose proof(Segs c k Seg);left;lia.
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
exists ns,(n2w 1);split;[exact Ns|split;[exact(Head 64 _(or_intror(or_introl eq_refl)))|]].
intros i v I;change(0<w2n i<1)in I;lia.
Qed.

(* Adding a fresh record whose table lies entirely above every existing row. *)
Lemma group_add_row {F}(s:state 64 F) heap stop rows R ad r:
group_state s heap rows R ->w2n heap<=w2n ad ->88<=w2n ad ->w2n ad+40<=w2n(table_address r) ->w2n ad+24<=w2n stop ->
memory s ad=Word(table_address r) ->memaddrs s ad ->reusable_storage_state s stop r R ->outside_regions R ad ->
(forall c k,instance_segments r c k ->w2n(table_address r)<=w2n c) ->
(forall b n,R b n ->w2n b+n<=w2n heap) ->w2n heap<=w2n stop ->
group_state s stop(fun rec q=>rows rec q \/(rec=ad /\q=r))R.
Proof.
intros(Rows & Pairs) Le Floor Gap Room Cell Dom St Out Segs Below HS.
assert(OldSeg:forall rec q c k,rows rec q ->instance_segments q c k ->w2n c+k<=w2n heap).
{ intros rec q c k H Seg;destruct(Rows rec q H)as(_ & _ & (_ & Row & _) & _);exact(proj2(proj2(row_segment_bounds s heap q c k Row Seg))). }
assert(OldRec:forall rec q,rows rec q ->w2n rec+24<=w2n heap)by(intros rec q H;destruct(Rows rec q H)as(_ & _ & _ & _ & _ & B);exact B).
split.
- intros rec q[H|(-> & ->)].
+ destruct(Rows rec q H)as(G & M & (B32 & Row & Ap & Ow) & O & B1 & B2).
split;[exact G|split;[exact M|split;[|split;[exact O|lia]]]].
split;[exact B32|split;[exact(raise_row_bound s heap stop q Row HS)|split;[exact Ap|exact Ow]]].
+ split;[exact Cell|split;[exact Dom|split;[exact St|split;[exact Out|lia]]]].
- intros rec q rec' q'[H|(-> & ->)][H'|(-> & ->)].
+ exact(Pairs rec q rec' q' H H').
+ split;[intros c k Seg;pose proof(OldSeg rec q c k H Seg);right;lia|split].
* intro E;exfalso;pose proof(Segs _ 88(or_introl(conj eq_refl eq_refl)));pose proof(OldSeg rec q(table_address q)88 H(or_introl(conj eq_refl eq_refl)));rewrite E in *;lia.
* intros _ b n c k Sb Sc;pose proof(Segs b n Sb);pose proof(OldSeg rec q c k H Sc);right;lia.
+ split;[intros c k Seg;pose proof(Segs c k Seg);pose proof(OldRec rec' q' H');left;lia|split].
* intro E;exfalso;pose proof(Segs _ 88(or_introl(conj eq_refl eq_refl)));pose proof(OldSeg rec' q'(table_address q')88 H'(or_introl(conj eq_refl eq_refl)));rewrite <-E in *;lia.
* intros _ b n c k Sb Sc;pose proof(Segs c k Sc);pose proof(OldSeg rec' q' b n H' Sb);left;lia.
+ split;[intros c k Seg;pose proof(Segs c k Seg);left;lia|split;[intros _;split;reflexivity|intros N;contradiction]].
Qed.
End Qz11b2.

Module Qz11b3.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* Read-only protected regions X (tx tables walked by the builder scan, the bal_accounts
   table, ...): below the heap, apart from R, from every group table and every record, and
   unchanged since the snapshot s0. *)
Section Protected.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition x_separated(heap:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop):=
forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n heap /\(forall b' n',R b' n' ->segment_apart b n b' n') /\
forall rec r,rows rec r ->(forall c k,instance_segments r c k ->segment_apart b n c k) /\segment_apart b n rec 24.
Definition frozen(s:state 64 F):=forall b n a,X b n ->contained_word b n a ->memory s a=memory s0 a.
Definition xgroup_state(s:state 64 F) heap rows R:=group_state s heap rows R /\x_separated heap rows R /\frozen s.
Definition xgroup_inv(s:state 64 F) heap rows R out:=xgroup_state s heap rows R /\storage_regions_inv s heap R out.

Lemma xgroup_state_step(s t:state 64 F) heap stop rows(R R':word 64->N->Prop):
xgroup_state s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,outside_regions R a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->(forall l,R l 24 ->R' l 24) ->
xgroup_state t stop rows R'.
Proof.
intros(G & XS & Fz) Le Dom Be Keep Ext Mono.
split;[exact(group_state_step s t heap stop rows R R' G Le Dom Be Keep Ext Mono)|split].
- intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw).
split;[exact B1|split;[exact B2|split;[lia|split;[|exact Rw]]]].
intros b' n' R'b;destruct(Ext b' n' R'b)as[Rb|High];[exact(Ap b' n' Rb)|left;lia].
- intros b n a Xb Ca;destruct(XS b n Xb)as(_ & _ & B3 & Ap & _).
rewrite Keep;[exact(Fz b n a Xb Ca)| |unfold contained_word in Ca;lia].
intros b' n' Rb;pose proof(Ap b' n' Rb)as A;unfold segment_apart,contained_word,outside_bytes in *;lia.
Qed.

Lemma xgroup_table_step(s t:state 64 F) heap stop rows R rec0 r0 r1:
let a0:=table_arrays_at r0 in
xgroup_state s heap rows R ->rows rec0 r0 ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall base bytes x,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->
table_outside_segment base bytes(table_address r0)(array_keys a0)(array_nodes a0)(array_order a0)(array_capacity a0)(Qzc08.table_stride r0) ->
contained_word base bytes x ->memory t x=memory s x) ->
reusable_storage_state t stop r1 R ->table_address r1=table_address r0 ->
(forall c k,instance_segments r1 c k ->instance_segments r0 c k \/w2n heap<=w2n c) ->
xgroup_state t stop(replace_row rows rec0 r1)R.
Proof.
intros a0(G & XS & Fz) H0 Le Dom Be Frame St1 Addr Segs.
split;[exact(group_table_step s t heap stop rows R rec0 r0 r1 G H0 Le Dom Be Frame St1 Addr Segs)|split].
- intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw).
split;[exact B1|split;[exact B2|split;[lia|split;[exact Ap|]]]].
intros rec r[(_ & H)|(-> & ->)];[exact(Rw rec r H)|].
destruct(Rw rec0 r0 H0)as(S0 & Rc);split;[|exact Rc].
intros c k Seg;destruct(Segs c k Seg)as[S|High];[exact(S0 c k S)|left;lia].
- intros b n a Xb Ca;destruct(XS b n Xb)as(B1 & B2 & B3 & _ & Rw).
rewrite(Frame b n a B1 B2 B3);[exact(Fz b n a Xb Ca)| |exact Ca].
apply(proj1(apart_as_segments(fun b' n'=>b'=b /\n'=n)r0));[|split;reflexivity].
intros b' n' c k(-> & ->)Seg;exact(proj1(Rw rec0 r0 H0)c k Seg).
Qed.

Lemma xgroup_state_iff(s:state 64 F) heap rows rows' R:
(forall rec r,rows' rec r ->rows rec r) ->(forall rec r,rows rec r ->rows' rec r) ->xgroup_state s heap rows R ->xgroup_state s heap rows' R.
Proof.
intros A B(G & XS & Fz);split;[exact(group_state_iff s heap rows rows' R A B G)|split;[|exact Fz]].
intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw);split;[exact B1|split;[exact B2|split;[exact B3|split;[exact Ap|]]]].
intros rec r H;exact(Rw rec r(A _ _ H)).
Qed.
Lemma xreplace_same_row(s t:state 64 F) heap heap' rows R R' rec0 r0:
group_state s heap rows R ->rows rec0 r0 ->xgroup_state t heap'(replace_row rows rec0 r0)R' ->xgroup_state t heap' rows R'.
Proof.
intros G H0 G';apply(xgroup_state_iff t heap'(replace_row rows rec0 r0)rows R');[| |exact G'].
- intros rec r H;destruct(classical_dec(rec=rec0))as[->|Ne];[right;split;[reflexivity|exact(group_rows_functional s heap rows R rec0 r r0 G H H0)]|left;split;[exact Ne|exact H]].
- intros rec r H;unfold replace_row in H;destruct H as[(_ & H)|(-> & ->)];[exact H|exact H0].
Qed.
Lemma xinv_frame(s t:state 64 F) heap rows R out:
state_frame t=state_frame s ->xgroup_inv s heap rows R out ->xgroup_inv t heap rows R out.
Proof.
intros Fr((G & XS & Fz) & Reg).
destruct(ginv_frame s t heap rows R out Fr(conj G Reg))as(G' & Reg').
split;[split;[exact G'|split;[exact XS|]]|exact Reg'].
intros b n a Xb Ca;change(memory(state_frame t)a=memory s0 a);rewrite Fr;exact(Fz b n a Xb Ca).
Qed.
Lemma xinv_floor(s:state 64 F) heap rows R out:xgroup_inv s heap rows R out ->88<=w2n heap.
Proof. intros(_ & Below & _ & _ & _ & Ro & _);destruct(Below out 96 Ro);lia. Qed.
End Protected.

Section ProtectedSteps.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Lemma xreplace_row_self_inv(s:state 64 F) heap rows R out rec0 r0:
xgroup_inv X s0 s heap rows R out ->rows rec0 r0 ->xgroup_inv X s0 s heap(replace_row rows rec0 r0)R out.
Proof.
intros((G & XS & Fz) & Reg) H0;split;[|exact Reg].
apply(xgroup_state_iff X s0 s heap rows _ R);[|intros rec r H;destruct(classical_dec(rec=rec0))as[->|Ne];[right;split;[reflexivity|exact(group_rows_functional s heap rows R rec0 r r0 G H H0)]|left;split;[exact Ne|exact H]]|exact(conj G(conj XS Fz))].
intros rec r H;unfold replace_row in H;destruct H as[(_ & H)|(-> & ->)];[exact H|exact H0].
Qed.

Lemma xgroup_frame_regions (s t:state 64 F) heap stop rows(R R':word 64->N->Prop):
xgroup_state X s0 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,R b len ->R' b len) ->(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->
(forall a,w2n a+8<=w2n heap ->outside_regions R a ->memory t a=memory s a) ->xgroup_state X s0 t stop rows R'.
Proof.
intros G Le Dom Be Incl Widen Same.
exact(xgroup_state_step X s0 s t heap stop rows R R' G Le Dom Be(fun a O B=>Same a B O)Widen(fun l H=>Incl l 24 H)).
Qed.

Lemma xgroup_frame_extend (s t:state 64 F) heap stop rows(R R':word 64->N->Prop):
xgroup_state X s0 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,R b len ->R' b len) ->(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->
(forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->xgroup_state X s0 t stop rows R'.
Proof.
intros G Le Dom Be Incl Widen Same.
exact(xgroup_frame_regions s t heap stop rows R R' G Le Dom Be Incl Widen(fun a B _=>Same a B)).
Qed.

Theorem xgroup_state_new_list (s t:state 64 F) rows heap R out rv:
xgroup_state X s0 s heap rows R ->regions_below R heap ->list_data_owned s out R ->
mapped s ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->88<=w2n heap ->
has_word s(strlit "esz")(n2w 40) ->has_word s(strlit "cap")(n2w 2) ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,rv=ValWord heap /\heap_ptr_at t hp /\w2n heap<=w2n hp<=w2n heap_limit /\
xgroup_state X s0 t hp rows(new_list_regions R heap data) /\regions_below(new_list_regions R heap data)hp /\
list_data_owned t out(new_list_regions R heap data) /\new_list_regions R heap data heap 24 /\
w2n heap+24<=w2n data /\aligned 3 hp.
Proof.
intros State Below Data M Hp Limit Floor Esz Cap Run.
destruct(new_builder_list_layout s t heap 40 2(word_points_to(n2w 0)(memory s(n2w 0)))rv(proj1 M)Hp Limit Esz Cap
ltac:(lia) ltac:(lia) ltac:(change(80<18446744073709551616);lia)
ltac:(intros a Own;cbn[word_points_to cells]in Own;subst a;change(w2n(n2w 0:word 64))with 0;lia)Run)
as(data & hp & -> & Head & Ht & Room & Layout).
pose proof Layout as((N0 & N8 & N16) & _ & _ & _ & _ & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
assert(Same:forall a,w2n a+8<=w2n heap ->memory t a=memory s a)by(intros a B;exact(fresh_list_keeps_cell s t heap _ a M Hp Limit B Run)).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[reflexivity|split;[exact Ht|split;[lia|]]].
assert(Al:aligned 3 hp).
{ destruct(heap_list_vector_storage s t heap _ (proj1 M) Hp Limit Run)as(e & c & _ & _ & Ht' & _).
unfold heap_ptr_at in Ht,Ht';rewrite Ht in Ht';injection Ht' as ->;unfold heap_next;apply aligned_align. }
split;[|split;[|split;[|split;[right;left;split;reflexivity|split;[exact Head|exact Al]]]]].
- apply(xgroup_frame_extend s t heap hp rows R _ State ltac:(lia)Dom Endian).
+ intros b len H;left;exact H.
+ intros b len[H|[(-> & _)|(-> & _)]];[left;exact H|right;lia|right;lia].
+ exact Same.
- intros b len[H|[(-> & ->)|(-> & ->)]].
+ destruct(Below b len H)as(B1 & B2 & B3);lia.
+ lia.
+ lia.
- intros l data' used slots[Rl|[(-> & _)|(_ & Bad)]] Sl;[| |lia].
+ left;destruct(Below l 24 Rl)as(_ & _ & L3).
apply(Data l data' used slots Rl).
destruct Sl as(V & Rest);split;[|exact Rest].
apply(vector_words_below s t l data' used slots ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact V].
intros a B;apply Same;lia.
+ right;right.
destruct Sl as((V0 & _ & V16) & _ & _ & _ & _ & _ & (_ & Bd)).
rewrite N0 in V0;injection V0 as ->.
rewrite N16 in V16.
apply(f_equal(fun w=>match w with panSem.Word x=>w2n x end))in V16;cbn beta iota in V16.
rewrite !w2n_n2w in V16;change(dimword 64)with 18446744073709551616 in V16.
rewrite !N.mod_small in V16 by lia.
split;[reflexivity|lia].
Qed.

Theorem xgroup_state_upsert (s t:state 64 F) rows heap R out l data count cap idx rv:
xgroup_state X s0 s heap rows R ->regions_below R heap ->list_data_owned s out R ->regions_disjoint R ->
R l 24 ->separated_builder_list s out l data count cap 40 ->
mapped s ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 40) ->has_word s(strlit "idx")idx ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists stop base used slots ptr,heap_ptr_at t stop /\w2n heap<=w2n stop<=w2n heap_limit /\
rv=ValWord ptr /\w2n base<=w2n ptr /\w2n ptr+40<=w2n base+slots*40 /\
w2n l+24<=w2n base /\0<slots /\vector_words t l base used slots /\used<=slots /\w2n base+slots*40<=w2n stop /\
((base=data /\slots=cap /\stop=heap) \/(base=heap /\slots=cap*2 /\stop=heap_next heap(n2w(40*cap*2)))) /\
(forall l',R l' 24 ->l'<>l ->forall off,List.In off[0;8;16] ->memory t(l'+n2w off)%w=memory s(l'+n2w off)%w) /\
xgroup_state X s0 t stop rows(upsert_regions R heap base slots) /\regions_below(upsert_regions R heap base slots)stop /\
list_data_owned t out(upsert_regions R heap base slots) /\regions_disjoint(upsert_regions R heap base slots).
Proof.
intros State Below Data Disj Rl Sl M Hp Limit L W Id Run.
pose proof Sl as(V & Count & Cap & Wd & Before & SepL & (_ & DataLimit)).
pose proof(Data l data count cap Rl Sl)as Rd.
destruct(Below l 24 Rl)as(L1 & _ & L3).
destruct(Below data(cap*40)Rd)as(D1 & _ & D3).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
set(frame:={|cells:=fun a=>w2n a+8<=w2n heap /\outside_bytes a data(cap*40) /\forall off,List.In off[0;8;16] ->a<>(l+n2w off)%w;
holds:=fun _=>True;holds_local:=fun _ _ _ H=>H|}).
assert(Layout:builder_list_layout s l data heap count cap 40 frame).
{ split;[exact V|split;[exact Count|split;[exact Cap|split;[lia|split;[exact DataLimit|]]]]].
intros a(A1 & A2 & A3);auto. }
destruct(upsert_storage_extent s t l data heap count cap 40 frame idx rv M Hp Limit L W Id Before D3 Layout Run)
as(stop & base & used & slots & Ht & Stop & Lb & Bs & Cases & Used & Layout2).
destruct(builder_upsert_slot s t l data heap count cap 40 frame idx rv M Hp Limit L W Id Layout Run)as(ptr0 & _ & _ & Keep).
destruct(builder_upsert_layout s t l data heap count cap 40 frame idx rv M Hp Limit L W Id Before ltac:(lia) Layout Run)
as(ptr & base0 & used0 & slots0 & Rv & _ & Start & End & _ & _ & Layout0).
pose proof Layout2 as(V2 & UsedLe & Slots & _ & Span2 & _).
pose proof(Layout0 heap(N.le_refl _))as(V0 & _ & Slots0 & _ & Span0 & _).
assert(B1:w2n base0+slots0*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B2:slots<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(vector_words_unique t l base used slots base0 used0 slots0 V2 V0 B1 B2)as(-> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
set(R':=upsert_regions R heap base slots).
assert(Incl:forall b len,R b len ->R' b len)by(intros b len H;left;exact H).
assert(Frame:forall a,cells frame a ->memory t a=memory s a)by(intros a C;exact(proj2(Keep a C))).
assert(Heads:forall l',R l' 24 ->l'<>l ->forall off,List.In off[0;8;16] ->memory t(l'+n2w off)%w=memory s(l'+n2w off)%w).
{ intros l' Rl' Other off In;destruct(Below l' 24 Rl')as(M1 & _ & M3).
apply Frame;cbn[cells frame].
assert(Off:w2n(l'+n2w off)%w=w2n l'+off)by(apply header_cells_word;hcw In).
assert(O16:off<=16)by(cbn in In;lia).
split;[rewrite Off;lia|split].
- destruct(Disj l' 24 data(cap*40)Rl' Rd)as[(_ & Bad)|Ap];[lia|].
unfold outside_bytes,segment_apart in *;rewrite Off;lia.
- intros off2 In2 Eq.
destruct(Disj l' 24 l 24 Rl' Rl)as[(E & _)|Ap];[exact(Other E)|].
apply(f_equal w2n)in Eq;rewrite Off,header_cells_word in Eq by hcw In2.
unfold segment_apart in Ap;cbn in In,In2;lia. }
exists stop,base,used,slots,ptr;split;[exact Ht|split;[exact Stop|split;[exact Rv|split;[exact Start|split;[exact End|]]]]].
split;[exact Lb|split;[exact Slots|split;[exact V2|split;[exact UsedLe|split;[exact Bs|split;[|split;[exact Heads|]]]]]]].
{ destruct Cases as[(-> & -> & ->)|(-> & -> & ->)];[left;auto|right;split;[reflexivity|split;[reflexivity|f_equal;f_equal;lia]]]. }
split;[|split;[|split]].
- apply(xgroup_frame_regions s t heap stop rows R R' State ltac:(lia) Dom Endian Incl).
+ intros b len[H|(-> & _ & Hb)];[left;exact H|right;exact Hb].
+ intros a Ba Out;apply Frame;split;[exact Ba|split;[exact(Out _ _ Rd)|]].
intros off In Eq;subst a;pose proof(Out l 24 Rl)as O;unfold outside_bytes in O.
rewrite header_cells_word in O by hcw In;cbn in In;lia.
- intros b len[H|(-> & -> & Hb)];[destruct(Below b len H);lia|lia].
- intros l' data' used' slots'[Rl'|(-> & Bad & _)] Sl';[|lia].
destruct(classical_dec(l'=l))as[->|Other].
+ pose proof Sl' as(V' & _ & _ & _ & _ & _ & (_ & Fit')).
assert(B3:w2n data'+slots'*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(vector_words_unique t l base used slots data' used' slots' V2 V' B3 B2)as(-> & ->).
destruct Cases as[(-> & -> & _)|(-> & -> & _)];[left;exact Rd|right;split;[reflexivity|split;[reflexivity|lia]]].
+ left;destruct(Below l' 24 Rl')as(M1 & _ & M3).
apply(Data l' data' used' slots' Rl').
destruct Sl' as(V' & Rest);split;[|exact Rest].
assert(B4:w2n l'+24<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
apply(vector_words_kept s t l' data' used' slots' B4);[|exact V'].
exact(Heads l' Rl' Other).
- intros b len b' len'[H|(-> & -> & Hb)][H'|(-> & -> & Hb')].
+ exact(Disj b len b' len' H H').
+ right;left;destruct(Below b len H);lia.
+ right;right;destruct(Below b' len' H');lia.
+ left;split;reflexivity.
Qed.

Theorem xgroup_inv_new_list (s t:state 64 F) rows heap R out rv:
xgroup_inv X s0 s heap rows R out ->mapped s ->88<=w2n heap ->
has_word s(strlit "esz")(n2w 40) ->has_word s(strlit "cap")(n2w 2) ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,rv=ValWord heap /\w2n heap<=w2n hp /\xgroup_inv X s0 t hp rows(new_list_regions R heap data)out /\
new_list_regions R heap data heap 24 /\(forall b len,R b len ->new_list_regions R heap data b len).
Proof.
intros(State & Below & Data & Disj & Formed & Ro & Hp & Al & Limit) M Floor Esz Cap Run.
destruct(xgroup_state_new_list s t rows heap R out rv State Below Data M Hp Limit Floor Esz Cap Run)
as(data & hp & -> & Ht & Bnd & State' & Below' & Data' & Rh & Head & Al').
destruct(builder_list_birth s t heap 40 2(ValWord heap)(proj1 M)Hp Limit Esz Cap ltac:(lia) ltac:(lia)
ltac:(change(80<18446744073709551616);lia)Run)as(data2 & stop2 & _ & _ & _ & _ & New).
destruct(Below out 96 Ro)as(_ & _ & O3).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[reflexivity|split;[lia|split;[|split;[exact Rh|intros b len H;left;exact H]]]].
split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact(new_list_disjoint R heap data Disj Below Head)|]]]].
split;[|split;[left;exact Ro|split;[exact Ht|split;[exact Al'|lia]]]].
intros l[Rl|[(-> & _)|(_ & Bad)]];[|exists data2,0,2;apply New;right;lia|lia].
destruct(Formed l Rl)as(d & u & c & Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_ & _ & L3).
apply(sep_list_kept s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off In;apply(fresh_list_keeps_cell s t heap(Some(panSem.Return(ValWord heap)))_ M Hp Limit);[rewrite header_cells_word by hcw In;cbn in In;lia|exact Run].
Qed.

Theorem xgroup_inv_upsert (s t:state 64 F) rows heap R out l idx rv:
xgroup_inv X s0 s heap rows R out ->R l 24 ->mapped s ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 40) ->has_word s(strlit "idx")idx ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists stop base slots ptr,rv=ValWord ptr /\w2n heap<=w2n stop /\
xgroup_inv X s0 t stop rows(upsert_regions R heap base slots)out /\upsert_regions R heap base slots base(slots*40) /\
w2n base<=w2n ptr /\w2n ptr+40<=w2n base+slots*40 /\0<slots /\(forall b len,R b len ->upsert_regions R heap base slots b len).
Proof.
intros(State & Below & Data & Disj & Formed & Ro & Hp & Al & Limit) Rl M L W Id Run.
destruct(Formed l Rl)as(data & count & cap & Sl).
pose proof Sl as(_ & _ & _ & _ & _ & SepL & SepD).
destruct(xgroup_state_upsert s t rows heap R out l data count cap idx rv State Below Data Disj Rl Sl M Hp Limit L W Id Run)
as(stop & base & used & slots & ptr & Ht & Stop & Rv & Start & End & Lb & Slots & V2 & UsedLe & Bs & Cases & Heads & State' & Below' & Data' & Disj').
destruct(Below out 96 Ro)as(_ & _ & O3).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(SlT:separated_builder_list t out l base used slots 40).
{ split;[exact V2|split;[exact UsedLe|split;[exact Slots|split;[lia|split;[exact Lb|split;[exact SepL|]]]]]].
destruct Cases as[(-> & -> & _)|(-> & -> & _)];[exact SepD|split;[right;lia|lia]]. }
assert(Rl':upsert_regions R heap base slots l 24)by(left;exact Rl).
exists stop,base,slots,ptr;split;[exact Rv|split;[lia|split]].
- split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact Disj'|split;[|split;[left;exact Ro|split;[exact Ht|split;[|lia]]]]]]]].
+ intros l'[Rl''|(-> & Bad & _)];[|lia].
destruct(classical_dec(l'=l))as[->|Other];[exists base,used,slots;exact SlT|].
destruct(Formed l' Rl'')as(d & u & c & Sl');exists d,u,c.
destruct(Below l' 24 Rl'')as(_ & _ & L3).
apply(sep_list_kept s t out l' d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl'].
exact(Heads l' Rl'' Other).
+ destruct Cases as[(_ & _ & ->)|(_ & _ & ->)];[exact Al|unfold heap_next;apply aligned_align].
- split;[exact(Data' l base used slots Rl' SlT)|split;[exact Start|split;[exact End|split;[exact Slots|intros b len H;left;exact H]]]].
Qed.




Theorem xgroup_inv_delete (s t:state 64 F) heap rows R out rec0 r0 ret:
xgroup_inv X s0 s heap rows R out ->rows rec0 r0 ->code s=guest_table ->has_word s(strlit "t")(table_address r0) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->xgroup_inv X s0 t heap rows R out.
Proof.
intros(G & Reg) H0 C T Run.
pose proof G as((Rows & _) & _);destruct(Rows rec0 r0 H0)as(_ & _ & (B32 & Row & Apart & Owned) & _).
pose proof Reg as(Below & _ & _ & _ & _ & Hp & Al & Limit).
rewrite <-B32 in Owned.
destruct(valued_delete s t heap r0 ret _ Row Owned C T Run)as(Row' & Owned').
pose proof(runtime_delete_writes s t r0 heap ret(proj1 Row)C T Run)as W.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Frame:forall base bytes x,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->
table_outside_segment base bytes(table_address r0)(array_keys(table_arrays_at r0))(array_nodes(table_arrays_at r0))(array_order(table_arrays_at r0))
(array_capacity(table_arrays_at r0))(Qzc08.table_stride r0) ->contained_word base bytes x ->memory t x=memory s x).
{ intros base bytes x _ _ _ Out Cx;apply W;intros(c & k & Seg & Ck).
assert(Ap:apart_from(fun b n=>b=base /\n=bytes)r0)by(apply apart_as_segments;intros b n(-> & ->);exact Out).
exact(segment_cells_apart base bytes c k x x(Ap base bytes c k(conj eq_refl eq_refl)Seg)Cx Ck eq_refl). }
assert(St1:reusable_storage_state t heap r0 R)by(split;[exact B32|split;[exact Row'|split;[exact Apart|rewrite <-B32;exact Owned']]]).
pose proof(xgroup_table_step X s0 s t heap heap rows R rec0 r0 r0 G H0(N.le_refl _)Dom Be Frame St1 eq_refl(fun c k S=>or_introl S))as G'.
assert(Keep:forall b len a,R b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Rb Ca;apply W;intros(c & k & Seg & Ck);exact(segment_cells_apart b len c k a a(Apart b len c k Rb Seg)Ca Ck eq_refl). }
assert(Ht:heap_ptr_at t heap).
{ unfold heap_ptr_at;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)C Run);exact Hp. }
split;[exact(xreplace_same_row X s0 s t heap heap rows R R rec0 r0(proj1 G)H0 G')|exact(regions_kept s t heap heap R out Reg Ht Al ltac:(lia) Keep)].
Qed.

Theorem xgroup_inv_list_remove (s t:state 64 F) heap rows R out l ret:
xgroup_inv X s0 s heap rows R out ->R l 24 ->code s=guest_table ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 40) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->
xgroup_inv X s0 t heap rows R out.
Proof.
intros(State & (Below & Data & Disj & Formed & Ro & Hp & Al & Limit)) Rl C L W Run.
destruct(Formed l Rl)as(data & used & slots & Sl).
pose proof Sl as((L0 & L8 & L16) & UsedLe & Slots & _ & Before & SepL & (_ & DLim)).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(L1 & _ & L3).
destruct(Below data(slots*40)Rd)as(D1 & _ & D3).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Fit:w2n data+used*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
pose proof(builder_remove_list_frame s t l data used 40 ret C L W L0 L8 ltac:(lia) ltac:(change(72<18446744073709551616);lia) Fit Run)as Frame.
set(none:={|cells:=fun _:word 64=>False;holds:=fun _=>True;holds_local:=fun _ _ _ H=>H|}).
assert(Layout:builder_list_layout s l data heap used slots 40 none).
{ split;[exact(conj L0(conj L8 L16))|split;[exact UsedLe|split;[exact Slots|split;[lia|split;[exact DLim|intros a[]]]]]]. }
destruct(removed_builder_layout s t l data heap used slots 40 none ret C L W Before Layout Run)as(used' & Used' & (V' & Le' & _)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
pose proof(run_keeps_key(strlit "heap_ptr")remove_callee(proj1 remove_keeps_heap)(function_body guestFn_bal_list_remove_idx,s)C
(proj2 remove_keeps_heap)_ _ Run)as Glob.
assert(Keep:forall a,a<>(l+n2w 8)%w ->outside_bytes a data(slots*40) ->memory t a=memory s a).
{ intros a N O;apply Frame;[exact N|unfold outside_bytes in O;nia]. }
assert(Heads:forall l',R l' 24 ->l'<>l ->forall off,List.In off[0;8;16] ->memory t(l'+n2w off)%w=memory s(l'+n2w off)%w).
{ intros l' Rl' Other off In;destruct(Below l' 24 Rl')as(_ & _ & M3).
assert(Off:w2n(l'+n2w off)%w=w2n l'+off)by(apply header_cells_word;hcw In).
apply Keep.
- intros Eq;apply(f_equal w2n)in Eq;rewrite Off,header_cells_word in Eq by(cbn;auto;lia).
destruct(Disj l' 24 l 24 Rl' Rl)as[(E & _)|Ap];[exact(Other E)|unfold segment_apart in Ap;cbn in In;lia].
- destruct(Disj l' 24 data(slots*40)Rl' Rd)as[(_ & Bad)|Ap];[lia|unfold outside_bytes,segment_apart in *;rewrite Off;cbn in In;lia]. }
assert(SlT:separated_builder_list t out l data used' slots 40).
{ split;[exact V'|split;[exact Le'|split;[exact Slots|split;[lia|split;[exact Before|split;[exact SepL|exact(conj(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Sl)))))))DLim)]]]]]]. }
split.
- apply(xgroup_state_step X s0 s t heap heap rows R R State(N.le_refl _)Dom Endian);[|intros b len H;left;exact H|intros l0 H;exact H].
intros a Out _;apply Keep;[|exact(Out _ _ Rd)].
intros ->;pose proof(Out l 24 Rl)as O;unfold outside_bytes in O.
rewrite header_cells_word in O by(cbn;auto;lia);lia.
- split;[exact Below|split;[|split;[exact Disj|split;[|split;[exact Ro|split;[unfold heap_ptr_at;rewrite Glob;exact Hp|split;[exact Al|exact Limit]]]]]]].
+ intros l' d u c Rl' Sl'.
destruct(classical_dec(l'=l))as[->|Other].
* pose proof Sl' as(V2 & _ & _ & _ & _ & _ & (_ & Fit2)).
assert(B1:w2n d+c*40<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B2:slots<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(vector_words_unique t l data used' slots d u c V' V2 B1 B2)as(-> & ->);exact Rd.
* apply(Data l' d u c Rl').
destruct(Below l' 24 Rl')as(_ & _ & M3).
apply(sep_list_kept t s out l' d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl'].
intros off In;symmetry;exact(Heads l' Rl' Other off In).
+ intros l' Rl'.
destruct(classical_dec(l'=l))as[->|Other];[exists data,used',slots;exact SlT|].
destruct(Formed l' Rl')as(d & u & c & Sl');exists d,u,c.
destruct(Below l' 24 Rl')as(_ & _ & M3).
apply(sep_list_kept s t out l' d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl'].
exact(Heads l' Rl' Other).
Qed.

Theorem xgroup_remove_lookup_step (s z:state 64 F) rows rec0 r heap R out key idx ret:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
evaluate(remove_lookup,s)=(Some(panSem.Return ret),z) ->xgroup_inv X s0 z heap rows R out.
Proof.
intros tab Inv H0 M T K I Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")tab)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
assert(Ien:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "sl")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(I1:xgroup_inv X s0 s1 heap rows R out)by(apply(xinv_frame X s0 s);[exact F1|exact Inv]).
assert(Ss:FLOOKUP(locals s1)(strlit "sl")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "sl" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
clearbody s1.
apply(xinv_frame X s0 u);[reflexivity|].
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(remove_guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _ <-.
assert(Fu:state_frame u1=state_frame s1).
{ unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _ <-;reflexivity).
destruct(negb _);[exact(return_frame _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _ <-;reflexivity]. }
apply(xinv_frame X s0 s1);[exact Fu|exact I1]. }
unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ss,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(return_not_none _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ss,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(returning_sequence remove_call _ _ _ _ eq_refl Tail)as(u2 & Cl & Rest).
destruct(call_none _ _ _ _ Cl)as(b2 & ls2 & rt2 & v2 & z2 & Entry & Body & ->).
pose proof Entry as(vs2 & Args2 & Look2 & _).
change(extra.OPT_MMAP(eval s1)[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")]=Some vs2)in Args2.
assert(Is1:FLOOKUP(locals s1)(strlit "idx")=Some(ValWord idx))by(rewrite Os1 by discriminate;exact I).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ss,Hit,Is1 in Args2;cbn in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 M1),remove_decl in Look2.
destruct v as[[x]|vs'|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2;
[injection Look2 as <- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? H _];cbn in H;discriminate H..].
assert(Outer:outer_values en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(linked_outer_values en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity) Row Owned). }
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
lazymatch type of Body with evaluate(_,?x)=_=>set(en2:=x)in * end.
assert(Ie2:xgroup_inv X s0 en2 heap rows R out)by(apply(xinv_frame X s0 s1);[reflexivity|exact I1]).
pose proof(xgroup_inv_list_remove en2 z2 heap rows R out x v2 Ie2 Rx(proj1 M1)eq_refl eq_refl Body)as I2.
destruct(evaluate_invariants _ _ _ _ Body)as(_ & _ & _ & _ & _ & _ & C2 & _).
set(w2:=set_locals(locals s1)z2)in *.
assert(Iw:xgroup_inv X s0 w2 heap rows R out)by(apply(xinv_frame X s0 z2);[reflexivity|exact I2]).
assert(Cw:code w2=guest_table)by(change(code z2=guest_table);rewrite C2;exact(proj1 M1)).
assert(Tw:FLOOKUP(locals w2)(strlit "t")=Some(ValWord tab))by(change(FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab));rewrite Os1 by discriminate;exact T).
assert(Kw:FLOOKUP(locals w2)(strlit "slot")=Some(ValWord key))by(change(FLOOKUP(locals s1)(strlit "slot")=Some(ValWord key));rewrite Os1 by discriminate;exact K).
clearbody w2.
destruct(returning_sequence remove_drop _ _ _ _ eq_refl Rest)as(u3 & Dr & Rt).
rewrite(return_state _ _ _ _ Rt);apply(xinv_frame X s0 u3);[reflexivity|].
unfold remove_drop in Dr;rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr.
destruct(eval w2 _)as[[[w]| | ]|];try discriminate Dr.
destruct(negb _).
- destruct(call_none _ _ _ _ Dr)as(b3 & ls3 & rt3 & v3 & z3 & Entry3 & Body3 & ->).
pose proof Entry3 as(vs3 & Args3 & Look3 & _).
change(extra.OPT_MMAP(eval w2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs3)in Args3.
cbn[extra.OPT_MMAP eval]in Args3;rewrite Tw,Kw in Args3;injection Args3 as <-.
destruct del_decl as(ps & Dd & ->).
unfold lookup_code in Look3;rewrite Cw,Dd in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- _|discriminate Look3].
lazymatch type of Body3 with evaluate(_,?x)=_=>set(en3:=x)in * end.
assert(Ie3:xgroup_inv X s0 en3 heap rows R out)by(apply(xinv_frame X s0 w2);[reflexivity|exact Iw]).
apply(xinv_frame X s0 z3);[reflexivity|].
exact(xgroup_inv_delete en3 z3 heap rows R out rec0 r v3 Ie3 H0 Cw eq_refl Body3).
- rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr;injection Dr as <-;exact Iw.
Qed.

Theorem xgroup_remove_storage_write (s z:state 64 F) rows heap R out acc addr key idx ret:
xgroup_inv X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->
outer_values s acc(fun rec=>exists r,rows rec r) ->
has_word s(strlit "addr")addr ->has_word s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
evaluate(function_body guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->xgroup_inv X s0 z heap rows R out.
Proof.
intros Inv M Acc Outer A K I Run.
rewrite remove_body_exact in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,A in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")acc)by reflexivity.
assert(Ke:has_word en(strlit "key")addr)by reflexivity.
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(I1:xgroup_inv X s0 s1 heap rows R out)by(apply(xinv_frame X s0 s);[exact F1|exact Inv]).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
assert(Mem1:memory s1=memory s)by exact(f_equal(@memory 64 F)F1).
assert(Dom1:memaddrs s1=memaddrs s)by exact(f_equal(@memaddrs 64 F)F1).
clearbody s1.
apply(xinv_frame X s0 u);[reflexivity|].
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _ <-.
assert(Fu:state_frame u1=state_frame s1).
{ unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _ <-;reflexivity).
destruct(negb _);[exact(return_frame _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _ <-;reflexivity]. }
apply(xinv_frame X s0 s1);[exact Fu|exact I1]. }
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(return_not_none _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv & last & Read & Rest & ->).
apply(xinv_frame X s0 last);[reflexivity|].
cbn[eval extra.OPT_MMAP]in Read;rewrite Ms,Hit in Read.
destruct v as[[rec]|vs'|nm fs];cbn in Read;try discriminate Read.
rewrite !(proj1 WORD_ADD_0)in Read.
rewrite Hit in Get.
destruct(outer_hit_owned en z1 acc addr rec _ Cen Te Ke Outer Get)as(r & Hr).
pose proof I1 as(((Rows & _) & _) & _);destruct(Rows rec r Hr)as(Gr & Mr & _).
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as <-.
set(s2:=set_var(strlit "t")(ValWord(table_address r))s1)in *.
assert(I2:xgroup_inv X s0 s2 heap rows R out)by(apply(xinv_frame X s0 s1);[reflexivity|exact I1]).
assert(T2:has_word s2(strlit "t")(table_address r))by(unfold has_word,s2;apply local_at_set).
assert(K2:has_word s2(strlit "slot")key)by(unfold has_word,s2;rewrite local_after_set,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite local_after_set,Os1 by discriminate;exact I).
exact(xgroup_remove_lookup_step s2 _ rows rec r heap R out key idx ret I2 Hr M1 T2 K2 I2' Rest).
Qed.

Theorem xgroup_inv_insert_resident (s t:state 64 F) heap rows R out rec0 r0 key w ret:
let a0:=table_arrays_at r0 in
xgroup_inv X s0 s heap rows R out ->rows rec0 r0 ->
resident_table_query(table_address r0)heap(array_keys a0)(array_nodes a0)(array_order a0)(array_capacity a0)(Qzc08.table_stride r0)key 32 ->
mapped s ->has_word s(strlit "t")(table_address r0) ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->R w 24 ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r1,w2n heap<=w2n stop /\table_address r1=table_address r0 /\xgroup_inv X s0 t stop(replace_row rows rec0 r1)R out.
Proof.
intros a0(G & Reg) H0 Rel M T K V Rv Run.
pose proof G as((Rows & _) & _);destruct(Rows rec0 r0 H0)as(_ & _ & (B32 & Row & Apart & Owned) & _).
pose proof Reg as(Below & _ & _ & _ & _ & Hp & Al & Limit).
rewrite <-B32 in Rel,Owned.
destruct(valued_set_resident_key s t heap r0 key w ret(fun l=>R l 24)Row Hp Al Limit Rel M T K V Rv Owned Run)as(Rows' & Out).
pose proof(reusable_set_segment s t heap r0 key w ret(proj1 Row)Hp Limit M T K V Run)as Frame.
assert(Keep:forall b len x,R b len ->contained_word b len x ->memory t x=memory s x).
{ intros b len x Rb Cx;destruct(Below b len Rb)as(B1 & B2 & B3).
exact(Frame b len x B1 B2 B3(proj1(apart_as_segments R r0)Apart b len Rb)Cx). }
destruct(setter_keeps_frontier(w2n heap)s t _ M(ex_intro _ heap(conj Hp(conj(N.le_refl _)Limit)))Run Logic.I)as(stop & H & Grows & Fits).
destruct(setter_keeps_heap_alignment s t _ M(ex_intro _ heap(conj Hp Al))Run Logic.I)as(h & P & Ah).
rewrite H in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Reg':storage_regions_inv t stop R out)by exact(regions_kept s t heap stop R out Reg H Ah ltac:(lia) Keep).
destruct Rows' as[Same|(nodes & order & stop' & H' & _ & Grown)].
- exists stop,r0;split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(xgroup_table_step X s0 s t heap stop rows R rec0 r0 r0 G H0 Grows Dom Be Frame);[|reflexivity|intros c k S;left;exact S].
split;[exact B32|split;[exact(raise_row_bound t heap stop r0 Same Grows)|split;[exact Apart|rewrite <-B32;exact Out]]].
- unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
set(r1:=Qzed5.relocated_row r0 heap nodes order).
pose proof Grown as((_ & _ & _ & (_ & _ & _ & _ & _ & pos' & nx & lv & sl & Lay' & _)) & _).
unfold r1,Qzed5.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order table_address]in Lay'.
pose proof Lay' as((_ & NR & _) & _ & KN & _).
assert(Segs:forall c k,instance_segments r1 c k ->instance_segments r0 c k \/w2n heap<=w2n c).
{ intros c k Seg;unfold instance_segments,array_segments,table_segment,r1,Qzed5.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order table_address]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists stop,r1;split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(xgroup_table_step X s0 s t heap stop rows R rec0 r0 r1 G H0 Grows Dom Be Frame);[|reflexivity|exact Segs].
split;[exact B32|split;[exact Grown|split;[|rewrite <-B32;exact Out]]].
intros b n c k Rb Seg;destruct(Segs c k Seg)as[S0|High];[exact(Apart b n c k Rb S0)|].
destruct(Below b n Rb)as(_ & _ & B3);left;lia.
Qed.




Theorem xgroup_write_miss_resident (s u:state 64 F) rows rec0 r heap R out key:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qzc08.table_stride r)key 32 ->
evaluate(write_miss,s)=(None,u) ->
exists stop R1 r1,w2n heap<=w2n stop /\(forall b len,R b len ->R1 b len) /\table_address r1=tab /\xgroup_inv X s0 u stop(replace_row rows rec0 r1)R1 out /\
R1 heap 24 /\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Run.
unfold write_miss in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _ (strlit "lst_new") _,s))as[[res0|] w]eqn:First in Run;[discriminate Run|].
destruct(assignment_call _ _ _ _ _ First)as(vs & pc & ls & sh & val & u4 & Args & Look & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in * end.
assert(Me:mapped en1)by exact M.
assert(Ie:xgroup_inv X s0 en1 heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
destruct(xgroup_inv_new_list en1 u4 rows heap R out val Ie Me(xinv_floor X s0 _ _ _ _ _ Inv) eq_refl eq_refl Body)
as(data & hp & -> & Grow & Inv1 & Rh & Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in *.
assert(Iw:xgroup_inv X s0 w hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite local_after_set by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite local_after_set by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply local_at_set).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite local_after_set by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4 & _ & _ & _ & _ & _ & C4 & _).
assert(Mw:mapped w)by(split;[change(code u4=guest_table);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
clearbody w.
destruct(call_none _ _ _ _ Run)as(b & ls2 & rt & v & z & Entry & Body2 & ->).
pose proof Entry as(vs2 & Args2 & Look2 & Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mw),set_decl in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in * end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:xgroup_inv X s0 en2 hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 w);[reflexivity|exact Iw]).
destruct(xgroup_inv_insert_resident en2 z hp rows(new_list_regions R heap data)out rec0 r key heap v Ie2 H0(resident_raise _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))
Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop & r1 & Grow2 & Addr & Inv2).
exists stop,(new_list_regions R heap data),r1;split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
- apply(xinv_frame X s0 z);[reflexivity|exact Inv2].
- exact Lw.
- exact Ow.
Qed.



End ProtectedSteps.
End Qz11b3.

Module Qz11b4.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Import Qz11b3.

Import Qz678 Qz68e Qz65b Qz671.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The writable bal_accounts table (20-byte keys, stride 24): empty, or owned with every
   segment outside the protected regions owns, its values satisfying vals. *)
Definition accounts_state {F}(s:state 64 F) heap acc(owns:word 64->N->Prop)(vals:word 64->Prop):=
empty_owned_table s heap acc 20 24 owns \/
(owned_heap_table s heap acc 20 24(separated_segments owns acc 24) /\owned_terminal_table s acc(n2w 20*n2w 8)%w vals).

Theorem accounts_state_frame_extend {F}(s t:state 64 F) heap stop acc(owns owns':word 64->N->Prop)(vals vals':word 64->Prop):
accounts_state s heap acc owns vals ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,owns' b len ->owns b len \/w2n heap<=w2n b) ->(forall v,vals v ->vals' v) ->
(forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->accounts_state t stop acc owns' vals'.
Proof.
intros[Empty|(Pop & Rows)] Grows Dom Endian Widen Incl Same.
- left;apply(empty_owned_frame s t heap stop acc 20 24 owns');try assumption.
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(widen_segments s _ _ _ _ _ _ _ _ heap owns owns' Layout End Sep Widen)]]]].
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(W:table_key_width 20)by(left;left;reflexivity).
assert(Ready2:ready_routed_table t acc ks ns ord 20 24(2*half)pos next).
{ apply(frame_routed_table s t acc ks ns ord 20 24 3(2*half)pos next Ready ltac:(lia) Ak eq_refl W Dom Endian).
intros b len a Seg[_ In];pose proof(table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg);apply Same;lia. }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(widen_segments s _ _ _ _ _ _ _ _ heap owns owns' Layout End Sep Widen)|split;[exact Ready2|]];
repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(owned_table_records s acc ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Incl.
assert(C:forall k,k<32 ->memory t(node_field_word ns i(n2w k))=memory s(node_field_word ns i(n2w k))).
{ intros k B;apply Same;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
rewrite(bounded_node_field ns i(n2w k)(2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O;lia. }
apply(Records i v I);unfold node_link in Tag,Val|-*;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.

(* htab_set(bal_accounts, addr, ad) with the 20-byte key inside protected regions. *)
Theorem accounts_publish {F}(s t:state 64 F) heap acc owns vals key ad ret:
accounts_state s heap acc owns vals ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n acc ->
mapped s ->has_word s(strlit "t")acc ->has_word s(strlit "key")key ->has_word s(strlit "value")ad ->vals ad ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\accounts_state t stop acc owns vals /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros State Bounds Query Fit Hp Al Limit Base M T K V Own Run.
assert(W:table_key_width 20)by(left;left;reflexivity).
assert(Rows:owned_terminal_table t acc(n2w 20*n2w 8)%w vals).
{ refine(publish_terminal_pointer s t acc heap 20 24 owns key ad ret vals _ Hp Limit Base M T K V W Own Run).
destruct State as[E|(O & R)];[left;exact E|right;exact(conj O R)]. }
destruct State as[Empty|(Owned & _)].
- destruct(first_owned_table_insert s t acc heap 20 24 owns key ad ret Empty Bounds Hp Limit M T K V Run)as(Ht & Ot & Keep).
exists heap;split;[exact Ht|split;[exact Al|split;[lia|split;[right;exact(conj Ot Rows)|exact Keep]]]].
- destruct(insert_around_segments s t acc heap key ad ret 20 24 3 owns Owned Bounds Query Fit Hp Al Limit Base W eq_refl M T K V Run)
as((stop & Ht & At & Bound & Ot) & Keep).
exists stop;split;[exact Ht|split;[exact At|split;[exact Bound|split;[right;exact(conj Ot Rows)|exact Keep]]]].
Qed.
End Qz11b4.

Module Qz11b5.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Import Qz11b3.

Import Qz678 Qz68e Qz65b Qz671.
Import Qz11b4.

Import Base.
Import Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6 Qz5fa Qzbfc Qz10fa Qz8b8.
Import Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a Qz6af Qz2be Qz2b6 Qz82.
Import Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655 Qz3b8 Qz32b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition heap_aligned {F}(s:state 64 F):=forall hp,heap_ptr_at s hp ->aligned 3 hp.
Lemma list_call_aligned {F}(s mid:state 64 F) width cap l:
code s=guest_table ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->
evaluate(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(builder_list_args width cap),s)=(None,mid) ->heap_aligned mid.
Proof.
intros C Hp Limit Make.
destruct(returning_local_call s mid(Some(strlit "l"))_ _ Make)as(b & ls & sh & rv & z & (vs & A & Look & Tick) & Run & Same & Loc).
cbn [builder_list_args extra.OPT_MMAP eval]in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(heap_list_vector_storage entry z l rv C Hp Limit Run)as(esz & cp & _ & _ & HZ & _).
intros hp H;unfold heap_ptr_at in H,HZ.
assert(G:globals mid=globals z)by exact(f_equal(@globals 64 F)Same).
rewrite G,HZ in H;injection H as <-;apply aligned_align.
Qed.
End Qz11b5.

Module Qz11b6.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Import Qz11b3.

Import Qz678 Qz68e Qz65b Qz671.
Import Qz11b4.

Import Base.
Import Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6 Qz5fa Qzbfc Qz10fa Qz8b8.
Import Qze6 Qz10fb Qz10f7 Qz10fc Qz10fe Qz62a Qz6af Qz2be Qz2b6 Qz82.
Import Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655 Qz3b8 Qz32b.
Import Qz11b5 Qz11ac Qz10f8 Qz6a4.

Import Parameters SourceSemantics.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma update_other {A}(m:fmap mlstring A) k x v:k<>x ->FLOOKUP(m |+ (x,v))k=FLOOKUP m k.
Proof. intro N;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.

Lemma table_stage_frame_tail_addr {F}(s t:state 64 F)off p ad tab ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->has_word s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(bound_table_then off p,s)=(Some(panSem.Return ret),t) ->
exists u fin stop,reached(bound_table_then off p)s p u /\builder_table_stage s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H Low High Al A Small Old Run;pose proof(returning_binding_consumes_clock _ _ _ _ _ s t ret Run)as Tick.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (bound_table_then off p)s) Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:Qz81.entry_call s(strlit "htab_new")builder_table_args b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(builder_table_call s z tab b ls rt val M H Low High Al Entry Get)as(-> & stop & New & Prior).
destruct(returning_sequence (builder_table_store off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:has_word writer(strlit "ad")ad)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(T:has_word writer(strlit "t")tab)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists u,fin,stop;split;[exact(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Put))|split;[exact(stored_builder_table_stage s writer u off ad tab stop (mapped_preserved _ _ _ _ Get M) Aw T Small Old New Prior Put)|split;[exact Tail|split;[exact EndMem|rewrite(proj1(store_keeps_bindings _ _ _ _ Put));unfold writer;rewrite local_after_set by discriminate;reflexivity]]]].
Qed.

Lemma assigned_table_stage_tail_addr {F}(s t:state 64 F)off p ad tab ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->has_word s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(assigned_table_then off p,s)=(Some(panSem.Return ret),t) ->
exists u stop,reached(assigned_table_then off p)s p u /\builder_table_stage s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),t) /\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H Low High Al A Small Old Run.
destruct(returning_sequence (local_table_constructor 32 4)_ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(returning_sequence (builder_table_store off)p _ _ _ eq_refl Rest)as(u & Put & Tail).
destruct(record_constructor_call s mid tab 32 32 4 M H Low High Al ltac:(vm_compute;reflexivity) Call)as(T & (stop & New) & Prior).
destruct(returning_local_call s mid (Some(strlit "t")) _ _ Call)as(b & ls & sh & v & fin & Entry & E & Frame & Loc).
assert(Am:has_word mid(strlit "ad")ad)by(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact A).
exists u,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[exact(stored_builder_table_stage s mid u off ad tab stop (mapped_preserved _ _ _ _ Call M) Am T Small Old New Prior Put)|split;[exact Tail|rewrite(proj1(store_keeps_bindings _ _ _ _ Put)),Loc;cbn[restored_bindings];apply update_other;discriminate]]].
Qed.

Lemma fields_frame_tail_addr {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(bound_field_then width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u fin data stop,reached(bound_field_then width cap off p)s p u /\builder_field_result s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H High A Old Small W K Fit Run.
pose proof(returning_binding_consumes_clock _ _ _ _ _ s t ret Run)as Tick.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (bound_field_then width cap off p)s) Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:Qz81.entry_call s(strlit "lst_new")(builder_list_args width cap)b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(builder_list_call s z width cap b ls rt l val M H High W K Fit Entry Get)as(data & stop & -> & End & Below & Span & Older & New).
destruct(returning_sequence (builder_field_store off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:has_word writer(strlit "ad")ad)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(L:has_word writer(strlit "l")l)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(store_keeps_bindings _ _ _ _ Put)as(Loc & G).
assert(Hp:heap_ptr_at u stop)by(unfold heap_ptr_at;rewrite G;exact End).
assert(Au:has_word u(strlit "ad")ad)by(unfold has_word;rewrite Loc;exact Aw).
exists u,fin,data,stop;split;[exact(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Put))|split;[|split;[exact Tail|split;[exact EndMem|rewrite(proj1(store_keeps_bindings _ _ _ _ Put));unfold writer;rewrite local_after_set by discriminate;reflexivity]]]].
split;[exact(mapped_preserved _ writer _ _ Put (mapped_preserved _ _ _ _ Get M))|].
split;[exact Hp|split;[exact Au|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(stored_word writer u _ (Var Local(strlit "l")) _ l (increment_eval writer _ _ (n2w off) Aw) L Put)as(_ & _ & Cells).
rewrite Cells by exact Away;exact(Older a Low).
- intros out Order;exact(publish_builder_list writer u out ad off l data 0 cap width Aw L Small Old (New out Order) Put).
Qed.

Lemma assigned_field_tail_ready {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(assigned_field_then width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u data stop,reached(assigned_field_then width cap off p)s p u /\builder_field_result s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),t) /\heap_aligned u /\FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Proof.
intros M H High A Old Small W K Fit Run.
destruct(returning_sequence (Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(builder_list_args width cap)) _ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(returning_sequence (builder_field_store off) p _ _ _ eq_refl Rest)as(u & Put & Tail).
pose proof(list_call_aligned s mid width cap l(proj1 M)H High Call)as HA.
pose proof(proj2(store_keeps_bindings _ _ _ _ Put))as GPut.
destruct(assigned_builder_field s mid u width cap off l ad M H High A Old Small W K Fit Call Put)as(data & stop & Post).
exists u,data,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[split;[exact(mapped_preserved _ mid _ _ Put (mapped_preserved _ s _ _ Call M))|exact Post]|split;[exact Tail|split;[intros hp Hh;apply HA;unfold heap_ptr_at in *;rewrite <-GPut;exact Hh|destruct(returning_local_call s mid(Some(strlit "l"))_ _ Call)as(b0 & ls0 & sh0 & rv0 & z0 & _ & _ & _ & LocM);rewrite(proj1(store_keeps_bindings _ _ _ _ Put)),LocM;cbn[restored_bindings];apply update_other;discriminate]]]].
Qed.

Theorem ensure_list_frame_publication_ready {F}(s t:state 64 F)ad l ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
evaluate(ensure_new_lists,s)=(Some(panSem.Return ret),t) ->
exists (caller fin:state 64 F) nonce code balance_data nonce_data code_data stop,heap_aligned caller /\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\
reached ensure_new_lists s ensure_publish caller /\evaluate(ensure_publish,caller)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\mapped caller /\has_word caller(strlit "ad")ad /\heap_ptr_at caller stop /\
w2n l+24<=w2n balance_data /\w2n balance_data+160<=w2n nonce /\
w2n nonce+24<=w2n nonce_data /\w2n nonce_data+64<=w2n code /\
w2n code+24<=w2n code_data /\w2n code_data+48<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->(forall off,List.In off[16;24;32] ->a<>(ad+n2w off)%w) ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
installed_builder_list caller out ad 16 l balance_data 4 40 /\
installed_builder_list caller out ad 24 nonce nonce_data 4 16 /\installed_builder_list caller out ad 32 code code_data 2 24.
Proof.
intros M H High A Old Run.
destruct(fields_frame_tail_addr s t 40 4 16 _ l ad ret M H High A Old ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Run)as(u & fin & bd & nonce & P1 & First & Rest & Mem & KA1).
pose proof First as(Mu & Hu & Au & Hd1 & Span1 & _);change(w2n bd+160<=w2n nonce<=w2n heap_limit)in Span1.
destruct(assigned_field_tail_ready u fin 16 4 24 _ nonce ad ret Mu Hu (proj2 Span1) Au ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Rest)as(v & nd & code & P2 & Second & More & _ & KA2).
pose proof Second as(Mv & Hv & Av & Hd2 & Span2 & _);change(w2n nd+64<=w2n code<=w2n heap_limit)in Span2.
destruct(assigned_field_tail_ready v fin 24 2 32 ensure_publish code ad ret Mv Hv (proj2 Span2) Av ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) More)as(caller & cd & stop & P3 & Third & Last & HA & KA3).
pose proof Third as(Mc & Hc & Ac & Hd3 & Span3 & _);change(w2n cd+48<=w2n stop<=w2n heap_limit)in Span3.
exists caller,fin,nonce,code,bd,nd,cd,stop;split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[exact(reached_trans _ _ _ _ _ _ P1 (reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Last|split;[exact Mem|split;[exact Mc|split;[exact Ac|split;[exact Hc|]]]]].
split;[exact Hd1|split;[exact(proj1 Span1)|split;[exact Hd2|split;[exact(proj1 Span2)|split;[exact Hd3|split;[exact Span3|]]]]]].
split.
{ intros a Low Away;destruct First as(_ & _ & _ & _ & _ & F1 & _);destruct Second as(_ & _ & _ & _ & _ & F2 & _);destruct Third as(_ & _ & _ & _ & _ & F3 & _).
rewrite F3,F2,F1;try reflexivity;first[lia|apply Away;cbn;auto]. }
intros out Order;pose proof First as(_ & _ & _ & _ & _ & _ & B);pose proof Second as(_ & _ & _ & _ & _ & _ & Nn);pose proof Third as(_ & _ & _ & _ & _ & _ & C).
pose proof(B out ltac:(intuition lia))as LB;pose proof(Nn out ltac:(intuition lia))as LN;pose proof(C out ltac:(intuition lia))as LC.
assert(Bv:installed_builder_list v out ad 16 l bd 4 40)by(eapply keep_previous_builder_field;[exact Second|lia|lia|discriminate|exact Old|lia|exact LB]).
split;[eapply keep_previous_builder_field;[exact Third|lia|lia|discriminate|exact Old|lia|exact Bv]|split;[|exact LC]].
eapply keep_previous_builder_field;[exact Third|lia|lia|discriminate|lia|lia|exact LN].
Qed.

Theorem ensure_account_publish_frame_ready {F}(s t:state 64 F)ad tab1 ret:
mapped s ->heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
w2n ad+40<=w2n tab1 ->evaluate(ensure_fields,s)=(Some(panSem.Return ret),t) ->
exists (caller fin:state 64 F) tab2 l1 l2 l3 d1 d2 d3 stop,heap_aligned caller /\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\reached ensure_fields s ensure_publish caller /\evaluate(ensure_publish,caller)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\mapped caller /\has_word caller(strlit "ad")ad /\heap_ptr_at caller stop /\w2n tab1+88<=w2n tab2 /\w2n tab2+88<=w2n l1 /\
w2n l1+24<=w2n d1 /\w2n d1+160<=w2n l2 /\w2n l2+24<=w2n d2 /\w2n d2+64<=w2n l3 /\w2n l3+24<=w2n d3 /\w2n d3+48<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->fresh_builder_account caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(table_stage_frame_tail_addr s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia) Old Run)as(u & fin1 & tab2 & P1 & (Mu & Hu & Au & AdU & Space1 & T1 & Keep1) & Tail1 & Mem & KA1).
destruct(assigned_table_stage_tail_addr u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1) Au AdU ltac:(lia) ltac:(lia) Tail1)
as(v & l1 & P2 & (Mv & Hv & Av & AdV & Space2 & T2 & Keep2) & Tail2 & KA2).
destruct(ensure_list_frame_publication_ready v fin1 ad l1 ret Mv Hv (proj2 Space2) AdV ltac:(lia) Tail2)
as(caller & fin & l2 & l3 & d1 & d2 & d3 & stop & HA & KA3 & P3 & Publish & Exit & Mc & AdC & Hc & L1 & S1 & L2 & S2 & L3 & S3 & Keep3 & Lists).
assert(T1v:stored_record_table v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(carry_empty_builder_table u v ad tab1 tab2 l1 0 [8] Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->stored_record_table v ad tab l1(Build_record_table off 32 32 4) ->
stored_record_table caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(carry_empty_builder_table v caller ad tab l1 stop off [16;24;32] Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1 (reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite frame_slot_offset in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i [<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End Qz11b6.

Module Qz11b7.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Import Qz11b3.

Import Qz678 Qz68e Qz65b Qz671.
Import Qz11b4.

Import Base.
Import Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6 Qz5fa Qzbfc Qz10fa Qz8b8.
Import Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a Qz6af Qz2be Qz2b6 Qz82.
Import Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655 Qz3b8 Qz32b.
Import Qz11b5 Qz11b4 Qz11b3 Qz11b2.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101 Qz17a Qz17b ProtectedGlobal.
Import Qz26 Qz1046 Qz173 Qz3b5 Qz12b.
Import Qz656 Qz67b Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition prot_regions(rows:word 64->table_instance->Prop)(R X:word 64->N->Prop):word 64->N->Prop:=
fun b n=>R b n \/X b n \/exists rec r,rows rec r /\(instance_segments r b n \/(b=rec /\n=24)).
Definition acc_vals(rows:word 64->table_instance->Prop)(v:word 64):=exists r,rows v r.
Definition accounts_inv {F}(s:state 64 F) heap acc rows R X:=
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) /\sourceBase<=w2n acc /\accounts_state s heap acc(prot_regions rows R X)(acc_vals rows).

Lemma xgroup_add_row {F} X(s0 s:state 64 F) heap stop rows R ad r:
xgroup_state X s0 s heap rows R ->w2n heap<=w2n ad ->88<=w2n ad ->w2n ad+40<=w2n(table_address r) ->w2n ad+24<=w2n stop ->
memory s ad=Word(table_address r) ->memaddrs s ad ->reusable_storage_state s stop r R ->outside_regions R ad ->
(forall c k,instance_segments r c k ->w2n(table_address r)<=w2n c) ->
(forall b n,R b n ->w2n b+n<=w2n heap) ->w2n heap<=w2n stop ->
xgroup_state X s0 s stop(fun rec q=>rows rec q \/(rec=ad /\q=r))R.
Proof.
intros(G & XS & Fz) Le Floor Gap Room Cell Dom St Out Segs Below HS.
split;[exact(group_add_row s heap stop rows R ad r G Le Floor Gap Room Cell Dom St Out Segs Below HS)|split;[|exact Fz]].
intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw);split;[exact B1|split;[exact B2|split;[lia|split;[exact Ap|]]]].
intros rec q[H|(-> & ->)];[exact(Rw rec q H)|].
split;[intros c k Seg;pose proof(Segs c k Seg);left;lia|left;lia].
Qed.

(* A step that keeps every protected region (R, X, group segments, records) and memory domain. *)
Lemma xgroup_prot_frame {F} X(s0 s t:state 64 F) heap stop rows R:
xgroup_state X s0 s heap rows R ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,prot_regions rows R X b n ->contained_word b n a ->memory t a=memory s a) ->
xgroup_state X s0 t stop rows R.
Proof.
intros((Rows & Pairs) & XS & Fz) Le Dom Be Same.
split;[split;[|exact Pairs]|split].
- intros rec r H;destruct(Rows rec r H)as(G & Ma & (B32 & Row & Ap & Ow) & Out & B1 & B2).
assert(Seg:forall c k a,instance_segments r c k ->contained_word c k a ->memory t a=memory s a)
by(intros c k a S Ca;apply(Same c k a);[right;right;exists rec,r;split;[exact H|left;exact S]|exact Ca]).
split;[rewrite(Same rec 24 rec);[exact G|right;right;exists rec,r;split;[exact H|right;split;reflexivity]|unfold contained_word;lia]|].
split;[rewrite Dom;exact Ma|split;[|split;[exact Out|lia]]].
split;[exact B32|split;[exact(raise_row_bound t heap stop r(truncate_row_segments s t heap r Row Dom Be Seg)Le)|split;[exact Ap|]]].
exact(owned_terminal_segments s t heap r _ _ Row Dom Seg Ow).
- intros b n Xb;destruct(XS b n Xb)as(B1 & B2 & B3 & Ap & Rw);split;[exact B1|split;[exact B2|split;[lia|split;[exact Ap|exact Rw]]]].
- intros b n a Xb Ca;rewrite(Same b n a);[exact(Fz b n a Xb Ca)|right;left;exact Xb|exact Ca].
Qed.

Lemma prot_bounds {F} X(s0 s:state 64 F) heap rows R out:
xgroup_inv X s0 s heap rows R out ->forall b n,prot_regions rows R X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n heap.
Proof.
intros(((Rows & _) & XS & _) & (Below & _)) b n[Rb|[Xb|(rec & r & H & [Seg|(-> & ->)])]].
- exact(Below b n Rb).
- destruct(XS b n Xb)as(B1 & B2 & B3 & _);lia.
- destruct(Rows rec r H)as(_ & _ & (_ & Row & _) & _);exact(row_segment_bounds s heap r b n Row Seg).
- destruct(Rows rec r H)as(_ & _ & _ & _ & B1 & B2);lia.
Qed.

Lemma accounts_below {F}(s:state 64 F) heap acc owns vals:accounts_state s heap acc owns vals ->w2n acc+88<=w2n heap.
Proof.
intros[(ks & ns & ord & half & Lay & _ & _ & _ & _ & _ & _ & End & _)|((ks & ns & ord & half & pos & next & _ & ((Lay & _) & _) & _ & _ & _ & _ & _ & _ & End) & _)];
pose proof Lay as((TR & NR & OR) & _);lia.
Qed.
Lemma return_var {F}(st t:state 64 F) x v:evaluate(panLang.Return(Var Local x),st)=(Some(panSem.Return v),t) ->FLOOKUP(locals st)x=Some v.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(locals st)x)as[w|];[destruct(_<=?_)|];intro E;injection E as E _;congruence.
Qed.
Example setter_keeps_accounts:keeps_key(strlit "bal_accounts")after_builder_name(function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

(* The allocating branch of bal_ensure_account on the group with a writable accounts table. *)
Theorem xgroup_ensure_allocate {F} X(s0 s t:state 64 F) heap rows R out acc key ptr:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->w2n key+20<=dimword 64 ->
evaluate(ensure_allocate,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\acc_vals rows' ptr /\
xgroup_inv X s0 t heap' rows' R out /\accounts_inv t heap' acc rows' R X.
Proof.
intros Inv(Acc & Base & AS) M K Q Fit Run.
pose proof Inv as(G & Reg);pose proof Reg as(Below & Data & Disj & Formed & Ro & Hp & Al & Limit).
pose proof(accounts_below s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1 & _ & O3).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & Args & Look & CallA & Tail & ->).
cbn [extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_ => destruct(heap_alloc_return en z (n2w 40) val (proj1 M) eq_refl CallA)as(p & Ptr & Grow & Lim2 & -> & Mem & Gz) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold heap_ptr_at in Hp';rewrite Hp' in Ptr;injection Ptr as <-.
set(tab1:=heap_next heap(n2w 40)) in *.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ CallA M).
assert(He:heap_ptr_at entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite local_after_set by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ & _ & BeZ & _).
destruct(ensure_account_publish_frame_ready entry u heap tab1 _ Me He ltac:(unfold sourceBase in *;lia) Lim2 ltac:(apply aligned_align)(bind_same _ _ _) Grow Tail)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & HA & KA & At & Pub & FrU & Mc & AdC & Hc & Bd1 & Bd2 & Bd3 & Bd4 & Bd5 & Bd6 & Bd7 & (Bd8 & Bd9) & Before & Fresh).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries & Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(reached_keeps_key _ _ Entries _ _ _ _ (proj1 Me) Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(xgroup_state_step X s0 s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct(Fresh out ltac:(right;lia))as(T1 & _).
destruct T1 as((Dom0 & Cell0) & T88 & Empty1).
destruct(empty_storage_row caller stop tab1 R no_segments ltac:(unfold sourceBase in *;lia) Empty1
ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks & ns & ord & half & St & Segs).
set(rn:=fresh_row tab1 ks ns ord half) in *.
assert(Cell:memory caller heap=Word(table_address rn)).
{ unfold gas_cell in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(xgroup_add_row X s0 caller heap stop rows R heap rn G1(N.le_refl _) ltac:(lia) ltac:(change(w2n heap+40<=w2n tab1);lia) ltac:(lia)
Cell DomH St ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia) Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb)))) ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap /\q=rn)) in *.
pose proof(HA stop Hc)as AlC.
assert(RegC:storage_regions_inv caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold contained_word in Ca;lia. }
assert(InvC:xgroup_inv X s0 caller stop rows' R out)by exact(conj G2 RegC).
assert(ASc:accounts_state caller stop acc(prot_regions rows' R X)(acc_vals rows')).
{ apply(accounts_state_frame_extend s caller heap stop acc _ _ _ _ AS ltac:(lia) DomC BeC);[|intros v(r & H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Xb|(rec & r & [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- left;right;left;exact Xb.
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg);change(w2n tab1<=w2n b0)in H;lia.
- right;lia. }
unfold ensure_publish in Pub.
destruct(returning_sequence(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid & CallP & Back).
destruct(call_none _ _ _ _ CallP)as(b2 & ls2 & rt2 & v2 & z2 & EntryP & BodyP & ->).
pose proof EntryP as(vs2 & Args2 & Look2 & _).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mc),set_decl in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in * end.
destruct(accounts_publish en2 z2 stop acc(prot_regions rows' R X)(acc_vals rows')key heap v2 ASc(prot_bounds X s0 caller stop rows' R out InvC)
ltac:(intros a0 Qa;destruct(Q a0 Qa)as(b0 & n0 & Xb & Ca);exists b0,n0;split;[right;left;exact Xb|exact Ca]) Fit Hc AlC Bd9 ltac:(lia) Mc
eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity) BodyP)as(stop2 & Ht2 & At2 & Bound2 & AS2 & Keep2).
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2 & _ & Be2 & _).
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as <-.
pose proof(run_keeps_key(strlit "bal_accounts")after_builder_name Entries(function_body guestFn_htab_set,en2)(proj1 Mc) setter_keeps_accounts _ _ BodyP)as GA.
assert(Fz:state_frame(set_locals(locals caller)z2)=state_frame z2)by reflexivity.
exists stop2,rows';split;[lia|split;[intros rec r H;left;exact H|split;[exists rn;right;split;reflexivity|]]].
assert(Fin:state_frame u=state_frame z2).
{ rewrite FrU,(return_state _ _ _ _ Back);reflexivity. }
split.
- apply(xinv_frame X s0 z2);[transitivity(state_frame u);[reflexivity|exact Fin]|].
split;[exact(xgroup_prot_frame X s0 caller z2 stop stop2 rows' R G2 ltac:(lia) Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- assert(AI:accounts_inv z2 stop2 acc rows' R X)by(split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]]).
lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)stop2 acc rows' R X);
replace(state_frame T)with(state_frame z2)by(rewrite <-Fin;reflexivity) end.
exact AI.
Qed.

Example ensure_body_exact:function_body guestFn_bal_ensure_account=
DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]
(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)ensure_allocate).
Proof. vm_compute;reflexivity. Qed.
Lemma return_value_eval {F}(st t:state 64 F) e w:evaluate(panLang.Return e,st)=(Some(panSem.Return w),t) ->eval st e=Some w.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval st e)as[x|];[destruct(_<=?_)|];intro E;injection E as E _;congruence. Qed.
Lemma accounts_outer {F}(s:state 64 F) heap acc rows R X:
accounts_state s heap acc(prot_regions rows R X)(acc_vals rows) ->outer_values s acc(acc_vals rows).
Proof.
intros[(ks & ns & ord & half & _ & _ & Empty & _)|(Owned & Rows)];[left;exact Empty|].
exact(live_outer_values s acc heap 20 24 _ _ Owned Rows).
Qed.

(* The whole bal_ensure_account(addr) on the account storage group. *)
Theorem xgroup_ensure_account {F} X(s0 s t:state 64 F) heap rows R out acc key ptr:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\acc_vals rows' ptr /\
xgroup_inv X s0 t heap' rows' R out /\accounts_inv t heap' acc rows' R X.
Proof.
intros Inv AI M K Q Fit Run.
pose proof AI as(Acc & Base & AS).
rewrite ensure_body_exact in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")acc)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
pose proof(accounts_outer s heap acc rows R X AS)as Outer.
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(I1:xgroup_inv X s0 s1 heap rows R out)by exact(xinv_frame X s0 s s1 heap rows R out F1 Inv).
assert(A1:accounts_inv s1 heap acc rows R X)by(change(accounts_inv(state_frame s1)heap acc rows R X);rewrite F1;exact AI).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(K1:has_word s1(strlit "addr")key)by(unfold has_word,s1;rewrite local_after_set by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(return_value_eval _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(return_frame _ _ _ _ Gd)as Fu.
exists heap,rows;split;[lia|split;[intros rec r H;exact H|split;[exact Own|split]]].
+ apply(xinv_frame X s0 s1);[exact Fu|exact I1].
+ lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)heap acc rows R X);
replace(state_frame T)with(state_frame s1)by(rewrite <-Fu;reflexivity) end.
exact A1.
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(return_not_none _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(xgroup_ensure_allocate X s0 s1 u heap rows R out acc key ptr I1 A1 M1 K1 Q Fit Tail)as(heap' & rows' & Le & Incl & Own & I2 & A2).
exists heap',rows';split;[exact Le|split;[exact Incl|split;[exact Own|split]]].
+ apply(xinv_frame X s0 u);[reflexivity|exact I2].
+ lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)heap' acc rows' R X);
replace(state_frame T)with(state_frame u)by reflexivity end.
exact A2.
Qed.
End Qz11b7.

Module Qz11b8.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Import Qz11b3.

Import Qz678 Qz68e Qz65b Qz671.
Import Qz11b4.

Import Base.
Import Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6 Qz5fa Qzbfc Qz10fa Qz8b8.
Import Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a Qz6af Qz2be Qz2b6 Qz82.
Import Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655 Qz3b8 Qz32b.
Import Qz11b5 Qz11b4 Qz11b3 Qz11b2.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101 Qz17a Qz17b ProtectedGlobal.
Import Qz26 Qz1046 Qz173 Qz3b5 Qz12b.
Import Qz656 Qz67b Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef.
Import Qz11b7 Qz11b1.


Import Qz380 Qzf7 Qz381 Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da.
Import Qz3b2 Qz2c2 Qz3b4 Qz49 Qz4c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* bal_accounts with its arrays named. *)
Definition accounts_at {F}(s:state 64 F)(heap acc:word 64)(owns:word 64->N->Prop)(vals:word 64->Prop)(ks ns ord:word 64) half:=
let cap:=2*half in
(insertion_table_layout s acc ks ns ord(n2w 0)20 24 cap /\node_header s acc(n2w 0)(n2w 1)cap 24 /\root_known_empty s acc /\1<=half /\
aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n heap /\separated_segments owns acc 24 ks ns ord cap) \/
(exists pos next,separated_segments owns acc 24 ks ns ord cap /\ready_routed_table s acc ks ns ord 20 24 cap pos next /\
0<w2n next<=cap /\w2n next=2*w2n pos /\1<=half /\aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n heap /\
owned_terminal_table s acc(n2w 20*n2w 8)%w vals).
Lemma accounts_at_intro {F}(s:state 64 F) heap acc owns vals:
accounts_state s heap acc owns vals ->exists ks ns ord half,accounts_at s heap acc owns vals ks ns ord half.
Proof.
intros[(ks & ns & ord & half & A)|((ks & ns & ord & half & pos & next & A) & Rows)];exists ks,ns,ord,half;[left;exact A|right].
destruct A as(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9);exists pos,next;exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9 Rows))))))))).
Qed.
Lemma accounts_at_elim {F}(s:state 64 F) heap acc owns vals ks ns ord half:
accounts_at s heap acc owns vals ks ns ord half ->accounts_state s heap acc owns vals.
Proof.
intros[A|(pos & next & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & Rows)];[left;exists ks,ns,ord,half;exact A|right].
split;[exists ks,ns,ord,half,pos,next;exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8 A9))))))))|exact Rows].
Qed.


Lemma accounts_at_segments {F}(s:state 64 F) heap acc owns vals ks ns ord half:
sourceBase<=w2n acc ->accounts_at s heap acc owns vals ks ns ord half ->
forall c k,table_segment acc ks ns ord(2*half)24 c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n heap /\(forall b n,owns b n ->segment_apart c k b n).
Proof.
intros Base A c k Seg.
assert(Pack:exists pos,insertion_table_layout s acc ks ns ord pos 20 24(2*half) /\1<=half /\w2n ord+(2*half+1)*8<=w2n heap /\separated_segments owns acc 24 ks ns ord(2*half)).
{ destruct A as[(L & _ & _ & Mn & _ & _ & _ & E & Sp)|(pos & next & Sp & ((L & _) & _) & _ & _ & Mn & _ & _ & _ & E & _)];
[exists(n2w 0);exact(conj L(conj Mn(conj E Sp)))|exists pos;exact(conj L(conj Mn(conj E Sp)))]. }
destruct Pack as(pos & L & Mn & E & Sp).
pose proof(table_segments_fit s acc ks ns ord pos 20 24(2*half)heap L E c k Seg)as Fit.
pose proof L as((TR & NR & OR) & KF & KN & _).
split;[unfold table_segment in Seg;unfold sourceBase in Base;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia|].
split;[unfold table_segment in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia|split;[exact Fit|]].
intros b n Ob;destruct(Sp b n Ob)as(H1 & H2 & H3 & H4).
unfold table_segment in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold segment_apart in *;lia.
Qed.

(* Only the four segments need to be unchanged; owns' must stay apart from them. *)
Lemma accounts_at_frame {F}(s t:state 64 F) heap stop acc owns owns' vals vals' ks ns ord half:
accounts_at s heap acc owns vals ks ns ord half ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall c k a,table_segment acc ks ns ord(2*half)24 c k ->contained_word c k a ->memory t a=memory s a) ->
separated_segments owns' acc 24 ks ns ord(2*half) ->(forall v,vals v ->vals' v) ->
accounts_at t stop acc owns' vals' ks ns ord half.
Proof.
intros A Le Dom Be Same Sep' Incl.
assert(Hdr:forall a,w2n acc<=w2n a ->w2n a+8<=w2n acc+88 ->memory t a=memory s a)
by(intros a L H;apply(Same acc 88 a);[left;split;reflexivity|unfold contained_word;lia]).
destruct A as[(L & Hd & Em & Mn & Ak & An & Ao & E & Sp)|(pos & next & Sp & Ready & Nx & Tw & Mn & Ak & An & Ao & E & Rows)].
- left.
destruct(empty_header_frame s t heap stop acc 20 24 owns ltac:(exists ks,ns,ord,half;exact(conj L(conj Hd(conj Em(conj Mn(conj Ak(conj An(conj Ao(conj E Sp))))))))) Le Dom Hdr)
as(ks' & ns' & ord' & h' & L' & Hd' & Em' & Mn' & Ak' & An' & Ao' & E' & Spx).
assert(Ek:ks'=ks /\ns'=ns /\ord'=ord /\h'=half).
{ pose proof L as(_ & _ & _ & _ & _ & _ & _ & K32 & N40 & _ & O48);pose proof L' as(_ & _ & _ & _ & _ & _ & _ & K32' & N40' & _ & O48').
destruct K32 as[_ A1];destruct K32' as[_ A2];destruct N40 as[_ B1];destruct N40' as[_ B2];destruct O48 as[_ C1];destruct O48' as[_ C2].
destruct(Hd 80 _(or_intror(or_intror(or_introl eq_refl))))as[_ D1];destruct(Hd' 80 _(or_intror(or_intror(or_introl eq_refl))))as[_ D2].
unfold gas_cell in *;rewrite Hdr in A2,B2,C2,D2 by(rewrite frame_slot_offset by(pose proof(w2n_lt ns);destruct L as((TR & _) & _);lia);lia).
rewrite A1 in A2;rewrite B1 in B2;rewrite C1 in C2;rewrite D1 in D2.
injection A2 as ->;injection B2 as ->;injection C2 as ->.
apply(f_equal(fun w=>match w with panSem.Word x=>w2n x end))in D2;cbn beta iota in D2.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite !w2n_n2w in D2;change(dimword 64)with 18446744073709551616 in D2.
destruct L as((TR & NR & OR) & _);change(w2n heap_limit)with 2952790016 in OR.
pose proof L' as((_ & _ & OR') & _);change(w2n heap_limit)with 2952790016 in OR'.
rewrite !N.mod_small in D2 by lia;lia. }
destruct Ek as(-> & -> & -> & ->);exact(conj L'(conj Hd'(conj Em'(conj Mn'(conj Ak'(conj An'(conj Ao'(conj E' Sep')))))))).
- right;exists pos,next;split;[exact Sep'|].
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(W:table_key_width 20)by(left;left;reflexivity).
assert(Ready2:ready_routed_table t acc ks ns ord 20 24(2*half)pos next).
{ apply(frame_routed_table s t acc ks ns ord 20 24 3(2*half)pos next Ready ltac:(lia) Ak eq_refl W Dom Be).
intros b len a Seg Cw;exact(Same b len a Seg Cw). }
split;[exact Ready2|repeat split;try assumption;try lia].
pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(owned_table_records s acc ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Incl.
assert(C:forall k,k+8<=32 ->memory t(node_field_word ns i(n2w k))=memory s(node_field_word ns i(n2w k))).
{ intros k Bk;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply(Same ns((2*half+1)*32));[right;right;left;split;reflexivity|].
unfold contained_word;rewrite(bounded_node_field ns i(n2w k)(2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O.
split;lia. }
apply(Records i v I);unfold node_link in Tag,Val|-*;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.

Definition widen_ok(heap:word 64)(rows:word 64->table_instance->Prop)(R Y:word 64->N->Prop):=
forall b n,Y b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n heap /\(forall b' n',R b' n' ->segment_apart b n b' n') /\
forall rec r,rows rec r ->(forall c k,instance_segments r c k ->segment_apart b n c k) /\segment_apart b n rec 24.
Lemma x_widen {F} X Y(s0 s:state 64 F) heap rows R out:
xgroup_inv X s0 s heap rows R out ->widen_ok heap rows R Y ->xgroup_inv(fun b n=>X b n \/Y b n)s s heap rows R out.
Proof.
intros((G & XS & _) & Reg) W;split;[split;[exact G|split]|exact Reg].
- intros b n[Xb|Yb];[exact(XS b n Xb)|exact(W b n Yb)].
- intros b n a _ _;reflexivity.
Qed.
Lemma x_narrow {F} X Y(s0 s1 z:state 64 F) heap rows R out:
xgroup_inv(fun b n=>X b n \/Y b n)s1 z heap rows R out ->frozen X s0 s1 ->xgroup_inv X s0 z heap rows R out.
Proof.
intros((G & XS & Fz) & Reg) F0;split;[split;[exact G|split]|exact Reg].
- intros b n Xb;exact(XS b n(or_introl Xb)).
- intros b n a Xb Ca;rewrite(Fz b n a(or_introl Xb)Ca);exact(F0 b n a Xb Ca).
Qed.




Lemma apart_flip b n c k:segment_apart b n c k ->segment_apart c k b n.
Proof. unfold segment_apart;lia. Qed.
Lemma separated_from_parts(owns:word 64->N->Prop) acc ks ns ord cap:
(forall b n,owns b n ->forall c k,table_segment acc ks ns ord cap 24 c k ->segment_apart c k b n) ->separated_segments owns acc 24 ks ns ord cap.
Proof.
intros H b n O;unfold table_outside_segment.
split;[apply apart_flip,(H b n O);left;split;reflexivity|split;[apply apart_flip,(H b n O);right;left;split;reflexivity|split;[apply apart_flip,(H b n O);right;right;left;split;reflexivity|apply apart_flip,(H b n O);right;right;right;split;reflexivity]]].
Qed.
Example write_lookup_keeps_accounts:keeps_key(strlit "bal_accounts")after_builder_name write_lookup=true.
Proof. vm_compute;reflexivity. Qed.

(* The whole add_storage_write(addr, slot, idx, new_value) on the account storage group. *)



Example remove_keeps_accounts:keeps_key(strlit "bal_accounts")after_builder_name(function_body guestFn_remove_storage_write)=true.
Proof. vm_compute;reflexivity. Qed.

(* remove_storage_write with the writable accounts table carried along. *)
Theorem xgroup_remove_with_accounts {F} X(s0 s z:state 64 F) heap rows R out acc key slot idx ret:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
evaluate(function_body guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->
xgroup_inv X s0 z heap rows R out /\accounts_inv z heap acc rows R X.
Proof.
intros Inv(Acc & Base & AS) M K SL I Run.
destruct(accounts_at_intro _ _ _ _ _ AS)as(ks & ns & ord & half & AT).
set(Y:=table_segment acc ks ns ord(2*half)24).
assert(W:widen_ok heap rows R Y).
{ intros c k Seg;destruct(accounts_at_segments s heap acc _ _ ks ns ord half Base AT c k Seg)as(C1 & C2 & C3 & Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(x_widen X Y s0 s heap rows R out Inv W)as Inv'.
pose proof(xgroup_remove_storage_write _ s s z rows heap R out acc key slot idx ret Inv' M Acc(accounts_outer s heap acc rows R X AS)K SL I Run)as I4.
pose proof Inv as((_ & _ & Fz) & _).
pose proof I4 as((_ & XS4 & Fz4) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
split;[exact(x_narrow X Y s0 s z heap rows R out I4 Fz)|].
destruct accounts_key_preserved as(Entries & Good).
pose proof(run_keeps_key(strlit "bal_accounts")after_builder_name Entries(function_body guestFn_remove_storage_write,s)(proj1 M)remove_keeps_accounts _ _ Run)as GA.
split;[rewrite GA;exact Acc|split;[exact Base|]].
apply(accounts_at_elim _ _ _ _ _ ks ns ord half).
apply(accounts_at_frame s z heap heap acc _ _ _ _ ks ns ord half AT(N.le_refl _)Dom Be);[intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca)| |intros v H;exact H].
destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sp)|(pos & next & Sp & _)];exact Sp.
Qed.
End Qz11b8.

Module Qz11b9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1094 Qz6fe Qz628 Qz14b Qz629 Qz54 Qz64e Qz64f Qze1 Qz5 Qz3 Qz81 Qze3.

Definition builder_storage_changes :=
[strlit "idx_start_storage";strlit "add_storage_write";strlit "remove_storage_write"].
Definition builder_storage_readers := [strlit "htab_item";strlit "u256_eq"].
Definition builder_storage_call f :=
(listed_builder_call builder_storage_readers f ||
listed_builder_call builder_storage_changes f)%bool.




Lemma builder_storage_readers_preserve {F} root (start:state 64 F) P :
code start=guest_table ->
returning_frame_calls root start P (listed_builder_call builder_storage_changes) ->
returning_frame_calls root start P builder_storage_call.
Proof.
intros Code Writes f vs cmd ls rt IsCall Lookup on off result At Exec Kept.
unfold builder_storage_call in IsCall.
apply Bool.orb_true_iff in IsCall as [Read|Write].
2:{ exact(Writes f vs cmd ls rt Write Lookup on off result At Exec Kept). }
unfold listed_builder_call in Read.
apply existsb_exists in Read as (name & Listed & Name).
apply bool_decide_spec in Name;subst name.
change(List.In f [strlit "htab_item";strlit "u256_eq"])in Listed.
assert(Frame:state_frame off=state_frame on);[|now rewrite Frame].
destruct Listed as [<-|[<-|[]]].
- lookup_merge_table_body Lookup (function_body guestFn_htab_item).
exact(pure_frame (function_body guestFn_htab_item) eq_refl on off _
(path_code _ _ Code _ _ At) Exec).
- lookup_merge_table_body Lookup (function_body guestFn_u256_eq).
exact(pure_frame (function_body guestFn_u256_eq) eq_refl on off _
(path_code _ _ Code _ _ At) Exec).
Qed.
End Qz11b9.

Module Qz11ba.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Import Qz11b3.

Import Qz678 Qz68e Qz65b Qz671.
Import Qz11b4.

Import Base.
Import Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6 Qz5fa Qzbfc Qz10fa Qz8b8.
Import Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a Qz6af Qz2be Qz2b6 Qz82.
Import Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655 Qz3b8 Qz32b.
Import Qz11b5 Qz11b4 Qz11b3 Qz11b2.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101 Qz17a Qz17b ProtectedGlobal.
Import Qz26 Qz1046 Qz173 Qz3b5 Qz12b.
Import Qz656 Qz67b Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef.
Import Qz11b7 Qz11b1.


Import Qz380 Qzf7 Qz381 Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da.
Import Qz3b2 Qz2c2 Qz3b4 Qz49 Qz4c.
Import Qz11b8 Qz11b9 Qz6fe Qz64f Qz1094.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The frame predicate carried by the builder storage scan. *)



Example add_decl:exists ps sh,FLOOKUP guest_table(strlit "add_storage_write")=Some(ps,(function_body guestFn_add_storage_write,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Example remove_decl_full:exists ps sh,FLOOKUP guest_table(strlit "remove_storage_write")=Some(ps,(function_body guestFn_remove_storage_write,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.

(* The storage changes called from storage_outer_tail keep the storage frame predicate. The
   per-call key provenance (address and slot cells inside the protected tx tables X) is the
   entry premise at each reached add/remove; idx_start_storage is a separate frame obligation. *)



(* Hence the whole storage outer tail keeps the predicate along normal exits. *)
End Qz11ba.

Module Qz11bb.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Import Qz11b3.

Import Qz678 Qz68e Qz65b Qz671.
Import Qz11b4.

Import Base.
Import Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6 Qz5fa Qzbfc Qz10fa Qz8b8.
Import Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a Qz6af Qz2be Qz2b6 Qz82.
Import Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655 Qz3b8 Qz32b.
Import Qz11b5 Qz11b4 Qz11b3 Qz11b2.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101 Qz17a Qz17b ProtectedGlobal.
Import Qz26 Qz1046 Qz173 Qz3b5 Qz12b.
Import Qz656 Qz67b Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef.
Import Qz11b7 Qz11b1.


Import Qz380 Qzf7 Qz381 Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da.
Import Qz3b2 Qz2c2 Qz3b4 Qz49 Qz4c.
Import Qz11b8 Qz11b9 Qz6fe Qz64f Qz1094.

Import Qz11ba Qz4b7.
Import list.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Section U256Steps.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).

(* Writes confined to an interval inside one non-header protected region. *)
Theorem xgroup_inv_interval_write(s t:state 64 F) rows heap R out b len lo n:
xgroup_inv X s0 s heap rows R out ->R b len ->len<>24 ->w2n b<=lo ->lo+n<=w2n b+len ->
memaddrs t=memaddrs s ->be t=be s ->globals t=globals s ->(forall x,outside_interval lo n x ->memory t x=memory s x) ->
xgroup_inv X s0 t heap rows R out.
Proof.
intros(State & Below & Data & Disj & Formed & Ro & Hp & Al & Limit) Rb Len Lo Hi Dom Endian Glob Same.
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Heads:forall l,R l 24 ->forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w).
{ intros l Rl off I;apply Same.
destruct(Below l 24 Rl)as(_ & _ & L3).
assert(Off:w2n(l+n2w off)%w=w2n l+off)by(apply header_cells_word;[cbn in I;lia|change(dimword 64)with 18446744073709551616;lia]).
destruct(Disj l 24 b len Rl Rb)as[(_ & E)|Ap];[congruence|].
unfold outside_interval,segment_apart in *;rewrite Off;cbn in I;lia. }
split;[|split;[exact Below|split;[|split;[exact Disj|split;[|split;[exact Ro|split;[unfold heap_ptr_at;rewrite Glob;exact Hp|split;[exact Al|exact Limit]]]]]]]].
- apply(xgroup_frame_regions X s0 s t heap heap rows R R State(N.le_refl _)Dom Endian(fun _ _ H=>H)(fun _ _ H=>or_introl H)).
intros x Bx Out;apply Same;pose proof(Out b len Rb)as O;unfold outside_bytes,outside_interval in *;lia.
- intros l d u c Rl Sl;apply(Data l d u c Rl).
destruct(Below l 24 Rl)as(_ & _ & L3).
apply(sep_list_kept t s out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off I;symmetry;exact(Heads l Rl off I).
- intros l Rl;destruct(Formed l Rl)as(d & u & c & Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_ & _ & L3).
apply(sep_list_kept s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
exact(Heads l Rl).
Qed.

Theorem xgroup_write_upsert_u256(s u:state 64 F) rows heap R out l idx nv ret:
xgroup_inv X s0 s heap rows R out ->mapped s ->R l 24 ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord l) ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
evaluate(write_upsert,s)=(Some(panSem.Return ret),u) ->
exists stop R',w2n heap<=w2n stop /\(forall b len,R b len ->R' b len) /\xgroup_inv X s0 u stop rows R' out.
Proof.
intros Inv M Rl L I V Shp Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z2 & u6 & Args & Look & Body & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite L,I in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),upsert_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Me:mapped en)by exact M.
assert(Ie:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
destruct(xgroup_inv_upsert X s0 en z2 rows heap R out l idx val Ie Rl Me eq_refl eq_refl eq_refl Body)
as(stop & base & slots & ptr & -> & Grow & Inv2 & Rb & Start & End & Slots & Incl).
set(s6:=set_var(strlit "e")(ValWord ptr)(set_locals(locals s)z2))in *.
assert(I6:xgroup_inv X s0 s6 stop rows(upsert_regions R heap base slots)out)by(apply(xinv_frame X s0 z2);[reflexivity|exact Inv2]).
assert(He:has_word s6(strlit "e")ptr)by(unfold has_word,s6;apply local_at_set).
assert(V6:FLOOKUP(locals s6)(strlit "new_value")=Some nv)by(unfold s6;rewrite local_after_set by discriminate;exact V).
clearbody s6.
destruct(returning_sequence(Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0))) _ _ _ eq_refl Tail)as(u7 & Store & Ret).
assert(A:eval s6(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])=Some(ValWord(ptr+n2w 8)%w))by exact(increment_eval s6(strlit "e")ptr(n2w 8)He).
pose proof I6 as(_ & Below6 & _).
destruct(Below6 base(slots*40)Rb)as(_ & _ & B3).
pose proof(w2n_lt stop)as HS.
assert(Width:forall w,eval s6(Var Local(strlit "new_value"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s6)(strlit "new_value")=Some w)in Read.
rewrite V6 in Read;injection Read as <-.
pose proof(length_flatten_eq_size_of_shape nv ltac:(rewrite Shp;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shp;reflexivity. }
destruct(bounded_store_effect _ _ s6 u7 None(ptr+n2w 8)%w 32 A ltac:(rewrite frame_slot_offset by lia;lia) Width Store)as(GlobS & Other).
destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Glob.
assert(P8:w2n(ptr+n2w 8)%w=w2n ptr+8)by(rewrite frame_slot_offset by lia;reflexivity).
pose proof(xgroup_inv_interval_write s6 u7 rows stop _ out base(slots*40)(w2n(ptr+n2w 8)%w)32 I6 Rb ltac:(lia) ltac:(lia) ltac:(lia) Dom Endian Glob Other)as I7.
rewrite(return_state _ _ _ _ Ret).
exists stop,(upsert_regions R heap base slots);split;[exact Grow|split;[exact Incl|]].
apply(xinv_frame X s0 u7);[reflexivity|exact I7].
Qed.

Theorem xgroup_write_lookup_u256(s z:state 64 F) rows rec0 r heap R out key idx nv ret:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qzc08.table_stride r)key 32 ->
evaluate(write_lookup,s)=(Some(panSem.Return ret),z) ->
exists stop R' r',w2n heap<=w2n stop /\(forall b len,R b len ->R' b len) /\table_address r'=tab /\xgroup_inv X s0 z stop(replace_row rows rec0 r')R' out.
Proof.
intros tab Inv H0 M T K I V Shp Rel Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")tab)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
assert(Ien:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0 & u2 & E0 & Run2 & ->);cbn[eval]in E0;injection E0 as <-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in *.
assert(F2:state_frame s2=state_frame s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:xgroup_inv X s0 s2 heap rows R out)by(apply(xinv_frame X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite local_after_set by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply local_at_set).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)
by(intros k Nm Nl;unfold s2;rewrite local_after_set by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(returning_sequence write_choice write_upsert _ _ _ eq_refl Run2)as(u3 & Choice & Up).
unfold write_choice in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[Qz11ac.loc]in Choice.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
- (* missing row *)
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3 & _ & _ & _ & _ & _ & C3 & _).
assert(T2:has_word s2(strlit "t")tab)by(unfold has_word;rewrite Os2 by discriminate;exact T).
assert(K2:has_word s2(strlit "slot")key)by(unfold has_word;rewrite Os2 by discriminate;exact K).
destruct(xgroup_write_miss_resident X s0 s2 u3 rows rec0 r heap R out key I2 H0 M2 T2 K2 Rel Choice)
as(stop1 & R1 & r1 & Grow1 & Incl1 & Addr1 & I3 & Rh & Lu3 & Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
destruct(xgroup_write_upsert_u256 u3 u2(replace_row rows rec0 r1)stop1 R1 out heap idx nv ret I3 M3 Rh Lu3 Iu3 Vu3 Shp Up)as(stop & R' & Grow & Incl & I4).
exists stop,R',r1;split;[lia|split;[intros b' len' H;exact(Incl _ _(Incl1 _ _ H))|split;[exact Addr1|]]].
apply(xinv_frame X s0 u2);[reflexivity|exact I4].
- (* existing row: l := m.1 *)
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))
by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as <-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:outer_values en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(linked_outer_values en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity) Row Owned). }
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in *.
assert(I3:xgroup_inv X s0 s3 heap rows R out)by(apply(xinv_frame X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply local_at_set).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact V).
clearbody s3.
destruct(xgroup_write_upsert_u256 s3 u2 rows heap R out x idx nv ret I3 M3 Rx Lu3 Iu3 Vu3 Shp Up)as(stop & R' & Grow & Incl & I4).
exists stop,R',r;split;[exact Grow|split;[exact Incl|split;[reflexivity|]]].
apply(xinv_frame X s0 u2);[reflexivity|exact(xreplace_row_self_inv X s0 _ _ _ _ _ rec0 r I4 H0)].
Qed.
End U256Steps.
End Qz11bb.

Module Qz11bc.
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
Import Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Import Qz11b3.

Import Qz678 Qz68e Qz65b Qz671.
Import Qz11b4.

Import Base.
Import Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6 Qz5fa Qzbfc Qz10fa Qz8b8.
Import Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a Qz6af Qz2be Qz2b6 Qz82.
Import Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655 Qz3b8 Qz32b.
Import Qz11b5 Qz11b4 Qz11b3 Qz11b2.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101 Qz17a Qz17b ProtectedGlobal.
Import Qz26 Qz1046 Qz173 Qz3b5 Qz12b.
Import Qz656 Qz67b Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef.
Import Qz11b7 Qz11b1.


Import Qz380 Qzf7 Qz381 Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da.
Import Qz3b2 Qz2c2 Qz3b4 Qz49 Qz4c.
Import Qz11b8 Qz11b9 Qz6fe Qz64f Qz1094.

Import Qz11ba Qz4b7.
Import list.

Import Qz11bb.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* x_resident without alignment of the key: only the keys array is aligned. *)
Lemma x_resident_any {F} X(s0 s:state 64 F) heap rows R out rec r key:
xgroup_inv X s0 s heap rows R out ->rows rec r ->
(forall a,query_words key 32 a ->exists b n,X b n /\contained_word b n a) ->
resident_table_query(table_address r)heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(array_capacity(table_arrays_at r))(Qzc08.table_stride r)key 32.
Proof.
intros(((Rows & _) & XS & _) & (_ & _ & _ & _ & _ & _ & _ & Limit)) H Q.
destruct(Rows rec r H)as(_ & _ & (B32 & Row & _ & _) & _).
pose proof Row as((_ & _ & Wide & (_ & Aks & _ & _ & End & pos & next & live & slots & Lay & _)) & _).
pose proof Lay as((TR & NR & OR) & KF & KN & _).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR,Limit.
assert(Cell:forall a,query_words key 32 a ->w2n a+8<=w2n heap /\forall c k,instance_segments r c k ->outside_array a c k).
{ intros a Qa;destruct(Q a Qa)as(b & n & Xb & Ca);destruct(XS b n Xb)as(B1 & B2 & B3 & _ & Rw);destruct(Rw rec r H)as(Sg & _).
split;[unfold contained_word in Ca;lia|intros c k Seg;pose proof(Sg c k Seg)as Ap;unfold segment_apart,contained_word,outside_array in *;lia]. }
apply aligned_iff in Aks.
assert(Q0:query_words key 32(byte_align(byte_offset key 0)))by(exists 0;split;[lia|reflexivity]).
assert(W0:w2n(byte_align(byte_offset key 0))=w2n key/8*8).
{ unfold byte_align;rewrite w2n_align,byte_offset_value by(pose proof(w2n_lt key);lia);rewrite N.add_0_r;reflexivity. }
destruct(Cell _ Q0)as(K8 & _);rewrite W0 in K8.
assert(Kd:w2n key<w2n key/8*8+8)by(pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.mod_lt(w2n key)8 ltac:(lia));lia).
assert(Fit:w2n key+32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Wj:forall j,j<32 ->w2n(byte_align(byte_offset key j))=(w2n key+j)/8*8)by(intros j J;exact(query_cell_address key 32 j Fit J)).
assert(Top:w2n key+32<=w2n heap).
{ assert(Q31:query_words key 32(byte_align(byte_offset key 31)))by(exists 31;split;[lia|reflexivity]).
destruct(Cell _ Q31)as(T8 & _);rewrite Wj in T8 by lia.
pose proof(N.div_mod(w2n key+31)8 ltac:(lia));pose proof(N.mod_lt(w2n key+31)8 ltac:(lia));lia. }
split;[intros a Qa;destruct(Cell a Qa)as(A8 & Out);split;[exact A8|exact(Out _ 88(or_introl(conj eq_refl eq_refl)))]|split;[exact Top|split]].
- set(len:=(array_capacity(table_arrays_at r)+1)*Qzc08.table_stride r) in *.
set(ks:=array_keys(table_arrays_at r)) in *.
change(w2n ks mod 2^3=0)in Aks;change(2^3)with 8 in Aks.
assert(Lm:len mod 8=0).
{ unfold len,Qzc08.table_stride;rewrite N.mul_comm,<-N.mul_assoc,N.mul_comm,N.Div0.mod_mul;reflexivity. }
assert(Lp:0<len)by(unfold len;unfold Qzc08.table_stride in *;nia).
destruct(classical_dec(w2n key+32<=w2n ks \/w2n ks+len<=w2n key))as[Ok|Bad];[exact Ok|exfalso].
destruct(N.le_gt_cases(w2n ks)(w2n key))as[Lo|Hi].
+ destruct(Cell _ Q0)as(_ & Out);pose proof(Out ks len(or_intror(or_introl(conj eq_refl eq_refl))))as O;unfold outside_array in O.
rewrite W0 in O.
pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.mod_lt(w2n key)8 ltac:(lia)).
pose proof(N.div_mod(w2n ks)8 ltac:(lia));pose proof(N.div_mod len 8 ltac:(lia)).
assert(D1:w2n ks/8<=w2n key/8)by(apply N.Div0.div_le_mono;lia).
assert(D3:(w2n ks+len)/8=w2n ks/8+len/8).
{ replace(w2n ks+len)with((w2n ks/8+len/8)*8)by lia;rewrite N.div_mul by lia;reflexivity. }
lia.
+ set(j:=w2n ks-w2n key).
assert(J:j<32)by(unfold j;lia).
assert(Wq:query_words key 32(byte_align(byte_offset key j)))by(exists j;split;[exact J|reflexivity]).
destruct(Cell _ Wq)as(_ & Out);pose proof(Out ks len(or_intror(or_introl(conj eq_refl eq_refl))))as O;unfold outside_array in O.
rewrite Wj in O by exact J;unfold j in O.
replace(w2n key+(w2n ks-w2n key))with(w2n ks)in O by lia.
pose proof(N.div_mod(w2n ks)8 ltac:(lia));lia.
- intros a Qa;destruct(Cell a Qa)as(_ & Out).
split;[exact(Out _ 88(or_introl(conj eq_refl eq_refl)))|split;[exact(Out _ _(or_intror(or_introl(conj eq_refl eq_refl))))|split;[exact(Out _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))|exact(Out _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))]]].
Qed.

Theorem xgroup_add_storage_any {F} X(s0 s z:state 64 F) heap rows R out acc key slot idx nv ret:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->w2n key+20<=dimword 64 ->
(forall a,query_words slot 32 a ->exists b n,X b n /\contained_word b n a) ->
evaluate(function_body guestFn_add_storage_write,s)=(Some(panSem.Return ret),z) ->
exists heap' rows' R',w2n heap<=w2n heap' /\(forall b n,R b n ->R' b n) /\(forall rec,(exists r,rows rec r) ->exists r,rows' rec r) /\
xgroup_inv X s0 z heap' rows' R' out /\accounts_inv z heap' acc rows' R' X.
Proof.
intros Inv AI M K SL I V Shp QK FitK QS Run.
rewrite write_body_shape in Run;cbv[Qz11ac.loc]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Call1 & Tail & ->).
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct val as[[w]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Ien:xgroup_inv X s0 en heap rows R out)by exact(xinv_frame X s0 s en heap rows R out eq_refl Inv).
assert(Aen:accounts_inv en heap acc rows R X)by(change(accounts_inv(state_frame en)heap acc rows R X);exact AI).
destruct(xgroup_ensure_account X s0 en z1 heap rows R out acc key w Ien Aen M eq_refl QK FitK Call1)as(heap1 & rows1 & Le1 & Inc1 & (r & Hr) & I1 & A1).
lazymatch type of Tail with evaluate(_,?x)=_=>set(s2:=x)in * end.
assert(I2:xgroup_inv X s0 s2 heap1 rows1 R out)by exact(xinv_frame X s0 z1 s2 heap1 rows1 R out eq_refl I1).
assert(A2:accounts_inv s2 heap1 acc rows1 R X)by(change(accounts_inv(state_frame s2)heap1 acc rows1 R X);exact A1).
assert(Ad2:FLOOKUP(locals s2)(strlit "ad")=Some(ValWord w))by(unfold s2;apply local_at_set).
assert(Os2:forall k,k<>strlit "ad" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s2;rewrite local_after_set by exact Nk;reflexivity).
assert(M2:mapped s2)by(split;[change(code z1=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ Call1))))))));exact(proj1 M)|
change(memaddrs z1=ordinaryDomain);rewrite(proj1(evaluate_invariants _ _ _ _ Call1));exact(proj2 M)]).
clearbody s2.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv & last & Read & Rest & ->).
pose proof I2 as(((Rows2 & _) & _ & _) & _);destruct(Rows2 w r Hr)as(Gr & Mr & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite Ad2 in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read.
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as <-.
set(s3:=set_var(strlit "t")(Val(Word(table_address r)))s2)in *.
assert(I3:xgroup_inv X s0 s3 heap1 rows1 R out)by exact(xinv_frame X s0 s2 s3 heap1 rows1 R out eq_refl I2).
assert(A3:accounts_inv s3 heap1 acc rows1 R X)by(change(accounts_inv(state_frame s3)heap1 acc rows1 R X);exact A2).
assert(M3:mapped s3)by exact M2.
assert(T3:has_word s3(strlit "t")(table_address r))by(unfold has_word,s3;apply local_at_set).
assert(K3:has_word s3(strlit "slot")slot)by(unfold has_word,s3;rewrite local_after_set,Os2 by discriminate;exact SL).
assert(Id3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact I).
assert(V3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact V).
clearbody s3.
destruct A3 as(Acc3 & Base3 & AS3);destruct(accounts_at_intro _ _ _ _ _ AS3)as(ks & ns & ord & half & AT).
set(Y:=table_segment acc ks ns ord(2*half)24).
assert(W:widen_ok heap1 rows1 R Y).
{ intros c k Seg;destruct(accounts_at_segments s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(C1 & C2 & C3 & Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(x_widen X Y s0 s3 heap1 rows1 R out I3 W)as I3'.
pose proof(x_resident_any _ s3 s3 heap1 rows1 R out w r slot I3' Hr
ltac:(intros a Qa;destruct(QS a Qa)as(b0 & n0 & Xb & Ca);exists b0,n0;split;[left;exact Xb|exact Ca]))as Rel.
destruct(xgroup_write_lookup_u256 _ s3 s3 last rows1 w r heap1 R out slot idx nv ret I3' Hr M3 T3 K3 Id3 V3 Shp Rel Rest)
as(stop & R' & r' & Le & InclR & Addr & I4).
pose proof I3 as((_ & _ & Fz3) & _).
pose proof I4 as((_ & XS4 & Fz4) & _).
pose proof(x_narrow X Y s0 s3 last stop _ R' out I4 Fz3)as I5.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom4 & _ & Be4 & _).
set(rows2:=replace_row rows1 w r') in *.
assert(AT4:accounts_at last stop acc(prot_regions rows2 R' X)(acc_vals rows2)ks ns ord half).
{ apply(accounts_at_frame s3 last heap1 stop acc _ _ _ _ ks ns ord half AT Le Dom4 Be4).
- intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca).
- apply separated_from_parts;intros b0 n0 O c k Seg.
destruct(XS4 c k(or_intror Seg))as(_ & _ & _ & ApR & ApRows).
destruct O as[Rb|[Xb|(rec & q & H & [S'|(-> & ->)])]].
+ exact(ApR b0 n0 Rb).
+ destruct(accounts_at_segments s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(_ & _ & _ & Ap);exact(Ap b0 n0(or_intror(or_introl Xb))).
+ exact(proj1(ApRows rec q H)b0 n0 S').
+ exact(proj2(ApRows rec q H)).
- intros v(q & Hq);destruct(classical_dec(v=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact Hq]]. }
destruct accounts_key_preserved as(Entries & Good).
pose proof(run_keeps_key(strlit "bal_accounts")after_builder_name Entries(write_lookup,s3)(proj1 M3)write_lookup_keeps_accounts _ _ Rest)as GA.
exists stop,rows2,R';split;[lia|split;[exact InclR|split]].
- intros rec(q & Hq);destruct(classical_dec(rec=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact(Inc1 rec q Hq)]].
- split.
+ apply(xinv_frame X s0 last);[reflexivity|exact I5].
+ assert(AI4:accounts_inv last stop acc rows2 R' X)by(split;[rewrite GA;exact Acc3|split;[exact Base3|exact(accounts_at_elim _ _ _ _ _ _ _ _ _ AT4)]]).
lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)stop acc rows2 R' X);
replace(state_frame T)with(state_frame last)by reflexivity end.
exact AI4.
Qed.
End Qz11bc.

Module Qz11bd.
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
Import alignment.
Import Ast.
Import Parameters.

Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef.
Import Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159 Qz81 Qze1 Qz1c7.
Import Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e Qz631 Qz630 Qz628 Qze3.
Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz5ad Qz158 Qz189 Qz16b Qz647 Qz649.
Import Qz648 Qz54 Qz64a Qz50e Qz607 Qz3ab Qz5af Qz54b Qz64b Qz64c Qz334 Qz5b9.
Import Qz64d Qz515 Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672.
Import Qz670 Qz66f Qz662 Qz673 Qzd4 Qz153 Qz184 Qz674 Qz14e Qz521 Qz151 Qz527.
Import Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qz675 Qz8bf Qz690 Qz66e Qz671 Qz8c0.
Import Qz693 Qz676 Qzcb4 Qz6a5.
Import Qz6a6 Qz8c5 Qz6a4 Qz385 Qz63 Qz5ba Qz6aa Qz1c6 Qz4d Qz9f Qzcb5.
Import Qzcb6 Qz17c Qz6a3 Qzcb7 Qz5ac Qzd5a Qz102e Qz103a Qzd60 Qzc0c Qzc08.
Import Qzc09 Qzc06 Qz10bf Qze97 Qz107e Qzd5d Qz10e1 Qze96 Qze98 Qzd5f Qz10ee Qz1154.
Import Qze7 Qz156 Qz8f Qz88a Qz9d Qz64 Qz103d Qzf0 Qz73 Qz1c Qz103e Qz14b.
Import Qz26 Qz1045 Qz1046 Qz8c Qz1d0 Qz710 Qz1044 Qz679 Qz1048 Qzbfc Qz173 Qz1049.
Import Qza1 Qz17b Qze8d Qz104a Qz471 Qz2ac Qz104b Qz1051 Qz488 Qz107a Qz1052.
Import Qz318 Qz44a Qz10e6 Qz31e Qz31f Qz10d0 Qz1152 Qz651 Qz1153 Qz10e7 Qz107f Qz107b.
Import Qz1055 Qz1079 Qzebc Qz1076 Qz682 Qzdc9 Qze0 Qz1080 Qz1056 Qzefe Qzf83 Qzcd8.
Import Qzef0 Qzed5 Qzeed Qzeef Qze99 ProtectedGlobal Qz87 Qz4e Qz76 Qz335.
Import Qz88 Qz11c Qz7b Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207.
Import Qzc Qz7f Qz365 Qz175 Qzd0 Qzdf Qz393 Qz35d Qz364 Qz65.
Import Qz2 Qz394 Qzde Qz395 Qz396 Qz82 Qz7 Qz1c5 Qz398 Qz38b Qz30a.
Import Qz68 Qzc3 Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f Qz3a0.
Import Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9 Qz3e8.
Import Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449 Qz411.
Import Qz440 Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31b Qz2f2 Qz319 Qz454 Qz455 Qz5f9 Qz382 Qz17a Qz31a Qz31c Qz31d.
Import Qzf7 Qz602 Qz3ac Qz333 Qz3ae Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz3b3 Qz5fa.
Import Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz3ad Qz1c2 Qz41 Qz5e Qz16 Qz10 Qzd1.
Import Qz95a Qzfd Qz103f Qz1040 Qz1041 Qzfe9 Qz10f4 Qz105e Qz10f5 Qzfe7 Qz10f6 Qz10f7.
Import Qz10f8 Qz10fb Qz10fc Qz10ff Qz70 Qz75 Qz8e Qz62 Qz90 Qz6b.
Import Qz47 Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69 Qz9a.
Import Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz64e Qz64f Qz650 Qz655 Qz3b8 Qz32b.
Import Qz67a Qz656 Qz67b Qz657 Qz67c Qz67d Qz14a Qz67e Qz627 Qz56f Qz67f Qz152.
Import Qz591 Qz680 Qz681 Qzef Qz8c3 Qz63e Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0.
Import Qz15a Qz8d5 Qz8d6 Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8dd.
Import Qz8de Qz8f3 Qzbfe Qzbff Qzbfd Qz663 Qzc00 Qzc01 Qzc02 Qzc04 Qzc05 Qz61c.
Import Qzed2 Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation setter:=(function_body guestFn_htab_set).

(* The live bal_idx_stor table: a ready instance at the global's address with 60-byte keys, apart
   from the protected regions and from the 64-byte key buffer. *)
Definition storage_index_live {F}(s:state 64 F) hp buf(owns:word 64->N->Prop):=
exists r,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\table_bytes r=60 /\
instance_ready s hp r /\apart_from(with_builder_buffer owns buf)r.
Definition index_live_at {F}(h0 buf:word 64)(owns:word 64->N->Prop)(s:state 64 F):=
exists hp,heap_ptr_at s hp /\aligned 3 hp /\w2n h0<=w2n hp<=w2n heap_limit /\storage_index_live s hp buf owns.
Definition owns_kept {F}(owns:word 64->N->Prop)(s t:state 64 F):=
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.




(* bal_init installs bal_idx_stor as an empty live table apart from everything below the entry heap
   and from the key buffer. *)



Example storage_allocation_keeps_index:
forallb(Qz17c.entry_ok(builder_index_name true)builder_fill_member)(functions guestAst)=true /\
keeps_key(builder_index_name true)builder_fill_member(index_record_alloc true)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example storage_set_heap_observer:
forallb(excluded_entry setter_header Qz332.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma storage_setter_heap_range {F}(initial s en:state 64 F):
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial(index_record_alloc true)s ->
heap_in_range s ->reached(index_record_alloc true)s setter en ->heap_in_range en.
Proof.
intros M Base Root Range At.
assert(Rel:releases_in_range_from(index_record_alloc true)s 0).
{ intros p u args body ls sh w R;exact(source_release_marks initial M Base p u args body ls sh w(reached_trans _ _ _ _ _ _ Root R)). }
refine(generic_heap_observer(index_record_alloc true)s 0(path_code _ _(proj1 M)_ _ Root)
(eq_trans(path_base_address _ _ _ _ Root)Base)Rel setter_header storage_set_heap_observer Range ltac:(reflexivity) setter en At eq_refl(N.le_0_l _)).
Qed.

Section Live.
Context {F:Type}(initial:state 64 F)(root:prog 64)(start:state 64 F)(h0 buf:word 64)(owns:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call initial root start.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->segment_apart b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Reader:forall(vs:list(panSem.v 64)) b ls rt(u v:state 64 F)val,lookup_code guest_table(strlit "get_pre_tx_storage")vs=Some(b,(ls,rt)) ->
reached root start b u ->evaluate(b,u)=(Some(panSem.Return val),v) ->index_live_at h0 buf owns u ->
index_live_at h0 buf owns v /\owns_kept owns u v.

Definition live_ok p:=forall(s t:state 64 F)rv,reached root start p s ->has_word s(strlit "kb")buf ->
index_live_at h0 buf owns s ->evaluate(p,s)=(Some(panSem.Return rv),t) ->index_live_at h0 buf owns t /\owns_kept owns s t.

Lemma buffer_fit:w2n buf+64<=dimword 64.
Proof. pose proof(w2n_lt h0);lia. Qed.




Lemma live_alloc:live_ok(index_record_alloc true).
Proof.
intros s t rv At K Live Run.
pose proof(reached_trans _ _ _ _ _ _ Root At)as RootA.
pose proof(path_mapped _ _ _ _ M RootA)as Ms;pose proof(proj1 Ms)as C.
destruct Live as(hp & H & A & (Lo & Max) & r & Name & Width & Ready & Apart).
destruct(builder_index_allocation_returned_setter true s t rv C Run)as(en & z & ret & Site & SetRun & End).
destruct(builder_fill_setter_source true s en C Site)as(tab & key & val & Table & T & Kk & V).
rewrite(proj2(reached_keeps_key _ _(proj1 storage_allocation_keeps_index)_ _ _ _ C(proj2 storage_allocation_keeps_index)Site)),Name in Table;injection Table as <-.
pose proof(builder_allocation_setter_key true s en buf C K Site)as Arg.
destruct(observed_output_floor table_set_entry_observer(index_record_alloc true)s en setter(w2n hp)
setter_floor_checked C ltac:(vm_compute;reflexivity)(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h & Ptr & Grow & Limit).
assert(SB:sourceBase<=w2n hp)by lia.
destruct(storage_setter_heap_range initial s en M Base RootA(ex_intro _ hp(conj H(conj SB(conj Max A))))Site)
as(h' & P & _ & _ & Al).
rewrite Ptr in P;injection P as <-.
assert(Live:instance_ready en h r).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(reached_domain _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(_ & _ & B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Ap2.
apply(builder_allocation_setter_older_words true s en hp buf Ms H Max K buffer_fit Site a);unfold contained_word in Cell;unfold segment_apart in Ap2;lia. }
assert(Bounds:forall b len,with_builder_buffer owns buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len[O|(-> & ->)];[specialize(Owned b len O)|];lia. }
destruct(returning_builder_index_set_bounded_width en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit ltac:(lia)Live Apart
Bounds BufAl buffer_fit T Arg V SetRun)
as(top & arrays & Hp & Ag & Span & New & Away2 & _ & Words).
assert(Glob:FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true)).
{ exact(run_keeps_key _ _(proj1 storage_allocation_keeps_index)(index_record_alloc true,s)C(proj2 storage_allocation_keeps_index)_ _ Run). }
split.
- exists top;split;[change(heap_ptr_at(state_frame t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|]]].
exists(replace_arrays r arrays);split;[rewrite Glob;exact Name|split;[exact Width|split;[|exact Away2]]].
change(instance_ready(state_frame t)top(replace_arrays r arrays));rewrite End;exact New.
- intros b len x O Cell;change(memory(state_frame t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
pose proof(Away b len O)as Ap2;specialize(Owned b len O).
apply(builder_allocation_setter_older_words true s en hp buf Ms H Max K buffer_fit Site x);unfold contained_word in Cell;unfold segment_apart in Ap2;lia.
Qed.






End Live.

(* idx_start_storage keeps bal_idx_stor live and every protected cell, given the same for its
   get_pre_tx_storage call. *)
End Qz11bd.

Module Qz11be.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import Qzd5d Qzdf6 Qzd65 Qz670 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5.
Import Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff.
Import Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876.
Import Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f.
Import Qz31e Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184.
Import Qz64a Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f.
Import Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe.
Import Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c.
Import Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55.
Import Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac.
Import Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3.
Import Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57.
Import Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7.
Import Qzd5a Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qzd5e.
Import Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2 Qz197.
Import Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzd66 Qze99 Qze97 Qz1055 Qzeed Qzebc.
Import Qzef0 Qz1056 Qz1078 Qz1077 Qz1076 Qz1067 Qzcdb Qz630 Qz1079 Qzf83 Qz107d.
Import Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075 Qzfe2 Qz64f Qz629 Qz649 Qzefe.
Import Qz0 Qzef Qz378 Qz632 Qz3de Qzcfc Qz40 Qz56 Qz42 Qz2ef Qz50.
Import Qz154 Qz384 Qz74 Qz150 Qz51 Qz1c7 Qz62f Qz62d Qz631 Qz645.
Import Qz646 Qz640 Qz5ae Qz158 Qz189 Qz16b Qz647 Qz648 Qz50e Qz607 Qz5af Qz54b.
Import Qz64b Qz64c Qz334 Qz5b9 Qz64d Qz515 Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz672 Qz66f Qz673 Qz153 Qz674 Qz14e Qz521 Qz151 Qz527.
Import Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qz675 Qz8bf Qz690 Qz66e Qz671 Qz8c0.
Import Qz693 Qzcb4 Qz385.
Import Qz5ba Qz4d Qz9f Qzcb5 Qzcb6 Qz6a3 Qz5ac Qz102e Qz103a Qz10bf Qz107e.
Import Qz10e1 Qze96 Qze98 Qz10ee Qz1154 Qze7 Qz156 Qz88a Qz9d Qz64 Qz103d Qzf0.
Import Qz73 Qz1c Qz103e Qz14b Qz26 Qz1045 Qz1046 Qz1d0 Qz710 Qz1044 Qz679 Qz1048.
Import Qzbfc Qz1049 Qza1 Qz17b Qze8d Qz104a Qz471 Qz104b Qz1051 Qz488 Qz107a.
Import Qz1052 Qz10e6 Qz31f Qz10d0 Qz1152 Qz651 Qz1153 Qz10e7 Qz107f Qz107b Qz682 Qzdc9.
Import Qz1080 Qzcd8 Qzed5 Qzeef Qz87 Qz4e Qz76 Qz335 Qz88 Qz11c.
Import Qz7b Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz175 Qzd0 Qzdf Qz393 Qz35d Qz364 Qz65 Qz2 Qz394.
Import Qzde Qz395 Qz396 Qz82 Qz1c5 Qz398 Qz38b Qz30a Qz68 Qzc3 Qz399.
Import Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f Qz3a0 Qz3a1 Qz3a2 Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f.
Import Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449 Qz411 Qz440 Qz44e Qz41a.
Import Qz44d Qz44b Qz2f0 Qz2f1 Qz332 Qz454 Qz5f9 Qz17a Qz31a Qz31c Qz31d Qz602.
Import Qz3ae Qz5bd Qz5be Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz41 Qz5e Qz16 Qz10.
Import Qzd1 Qz95a Qzfd Qz103f Qz1040 Qz1041 Qzfe9 Qz10f4 Qz105e Qz10f5 Qzfe7 Qz10f6.
Import Qz10f7 Qz10f8 Qz10fb Qz10fc Qz10ff Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz47 Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69.
Import Qz9a Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz64e Qz650 Qz655 Qz67a Qz656.
Import Qz67b Qz657 Qz67c Qz67d Qz14a Qz67e Qz627 Qz56f Qz67f Qz152 Qz591.
Import Qz680 Qz681 Qz63e Qz873 Qz5b2 Qz5b6 Qz5b0 Qz15a Qz8d5 Qz8d6 Qz3ba.
Import Qz8cc Qz8d8 Qz3b7 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04.
Import Qzc05 Qz61c Qzed2 Qz10e4 Qz11bd Qz157 Qz169 Qz167 Qz80 Qz12f Qz16a.
Import Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz187 Qz188 Qz500 Qz501.
Import Qz166 Qz509 Qz507 Qz165 Qz50d Qz50c Qz164 Qz514 Qz163 Qz51c Qz505.
Import Qze9d Qze94 Qze95 Qze9e Qze9f Qz582 Qzea2 Qzdf2 Qzd84 Qz52c Qz54d.
Import Qzea3 Qzea4 Qzea5 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qzee1 Qzee4 Qzee9 Qzec2.
Import Qzed4 Qzcd5 Qze9c Qzef9 Qzefd Qzefa Qz8c2 Qz8c4.
Import Qz19 Qz14c Qzf4 Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520.
Import Qz6e7 Qz6ee Qz6ed Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3.
Import Qz51d Qz6f2 Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866.
Import Qz6f4 Qzd83 Qzd85 Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qz577 Qz572.
Import Qzea9 Qzeab Qzeac Qzd9b Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1.
Import Qzebb Qzfda Qz5f7 Qz323 Qz2e0 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae.
Import Qz104f Qz1050.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).




(* get_pre_tx_storage keeps every cell of a protected region set P that lies above the block
   scratch, below the entry heap, apart from the block read table, and apart from every storage
   cache table the witness read writes. *)



Definition reader_protected(owns:word 64->N->Prop)buf ix(b:word 64)n:=with_builder_buffer owns buf b n \/instance_segments ix b n.

Example storage_index_global_closed:
forallb(Qz17c.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name true)after_builder_name get_body=true.
Proof. vm_compute;split;reflexivity. Qed.

(* Hence the reader keeps bal_idx_stor live and every owned cell, the reader premise of
   storage_index_live_body. *)
End Qz11be.

Module Qz11bf.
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
Import alignment.
Import Ast.
Import Parameters.

Import SourceSemantics.
Import Base.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a.
Import Qz9d Qz64 Qz103d Qzf0 Qz73 Qz1c Qz103e Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1045 Qz1044 Qz10f5 Qz105e Qz112f Qz1198 Qz119b.
Import Qz119c Qz119d Qz119e Qzc08 Qzebc Qz68b Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f.
Import Qzeed Qz682 Qze96 Qz675 Qzc06 Qz150 Qz14e Qz683 Qzead Qz151 Qz527 Qz184.
Import Qz189 Qz16b Qz18 Qz10f4 Qzfe7 Qzfe9 Qz1199 Qz1048 Qz112a Qz110e Qz6a4 Qz676.
Import Qz66f Qz672 Qz5ad Qz68f Qz693 Qz5ae Qz5a4 Qz158 Qz119a Qz10f9 Qz662 Qz81.
Import Qze1 Qz5ff Qz1e Qz54 Qz62d Qz640 Qz63e Qz115e Qz11ab.
Import Qz67 Qzc3 Qzfbb Qz67c Qz67e Qz680 Qz11ac Qz11ad Qz11ae Qzefe.
Import Qz64c Qz334 Qz3ab Qzed5 Qz11b0 Qzc Qz10 Qz157 Qz169 Qz167.
Import Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68 Qzde Qz16a Qz86 Qz155 Qz9e.
Import Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187 Qz188 Qz501 Qz502 Qz7 Qz19.
Import Qz503 Qz52f Qz52d Qz521 Qz530 Qz536 Qz53c Qz535 Qz549 Qz54a Qz52e.
Import Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505 Qz528 Qz52c Qz531 Qz51e Qz54c.
Import Qz54d Qz54e Qz54f Qz550 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c Qz582 Qz577 Qz572 Qzec4 Qzec5.
Import Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f Qzed8 Qzec3 Qzebf Qzea5 Qzeda.
Import Qz5a2 Qzedb Qz513 Qz514 Qz552 Qzed9 Qzedc Qzea4.
Import Qz500 Qz166 Qz14b Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164 Qz50e.
Import Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e Qze97 Qzea2 Qzdf2 Qzd65.
Import Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7 Qzd9b Qzec8 Qzed6 Qzed7 Qzedd.
Import Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d Qzee1 Qzeb2 Qzee2 Qz663 Qz66e.
Import Qz11af Qz11a7 Qz58a Qz17f Qz18c Qz590 Qz591 Qz524.
Import Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5 Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3.
Import Qzebd Qzee5 Qze99 Qz11a1 Qz11a2 Qz11b1 Qz6a5 Qz55 Qz56 Qz42 Qz2ef.
Import Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330 Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648 Qz64a Qz607 Qz5af Qz64b.
Import Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz673.
Import Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677 Qz6a3 Qz11b2 Qz11b3 Qz678.
Import Qz68e Qz65b Qz671 Qz11b4 Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6.
Import Qz5fa Qzbfc Qz10fa Qz8b8 Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a.
Import Qz6af Qz2be Qz2b6 Qz82 Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655.
Import Qz3b8 Qz32b Qz11b5 Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101.
Import Qz17a Qz17b ProtectedGlobal Qz26 Qz1046 Qz173 Qz3b5 Qz12b Qz656 Qz67b.
Import Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef Qz11b7 Qz380 Qzf7 Qz381.
Import Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da Qz3b2 Qz2c2 Qz3b4.
Import Qz49 Qz4c Qz11b8 Qz11b9 Qz6fe Qz1094 Qz11ba Qz4b7 Qz11bb Qz11bc Qz8bf Qz690.
Import Qz8c0 Qzcb4 Qz6a6 Qz8c5.
Import Qz385 Qz63 Qz6aa Qz9f Qzcb5 Qzcb6 Qzcb7 Qz5ac Qzd5a Qz102e.
Import Qz103a Qzd60 Qzc09 Qz10bf Qz107e Qzd5d Qz10e1 Qze98 Qzd5f Qz10ee Qz1154 Qz1049.
Import Qza1 Qze8d Qz104a Qz471 Qz104b Qz488 Qz107a Qz1052 Qz44a Qz10e6 Qz10d0.
Import Qz1152 Qz1153 Qz10e7 Qz107f Qz107b Qz1055 Qz1079 Qz1076 Qzdc9 Qz1080 Qz1056 Qzf83.
Import Qzcd8 Qzef0 Qzeef Qz87 Qz4e Qz76 Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365.
Import Qz175 Qzd0 Qz393 Qz35d Qz364 Qz65 Qz2 Qz394 Qz395 Qz396.
Import Qz398 Qz38b Qz30a Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f.
Import Qz3a0 Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0.
Import Qz2f1 Qz332 Qz31b Qz2f2 Qz319 Qz454 Qz455 Qz5f9 Qz31a Qz31c Qz31d Qz602.
Import Qz3ac Qz333 Qz3ae Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz3b3 Qz5fb Qz331 Qz5fc.
Import Qz5fd Qz316 Qz3ad Qz1c2 Qz41 Qz5e Qz16 Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69 Qz9a.
Import Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz8c3 Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0.
Import Qz8d5 Qz8d6 Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8dd Qz8de.
Import Qz8f3 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04 Qzc05 Qz61c Qzed2.
Import Qz10e4 Qz11bd Qzdf6 Qz957 Qzaff Qzb00 Qzaea Qz6ac Qz6ad Qz876 Qz877 Qz88f.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz8d4 Qz8cb Qz8ec.
Import Qz8eb Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz883 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81.
Import Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz8f2 Qzc0b Qzd59.
Import Qzcca Qzd4f Qzd52 Qzd5b Qzc07 Qzd5e Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz197.
Import Qzcee Qzd14 Qz8e9 Qzd13 Qzddb Qzd66 Qz1078 Qz1077 Qz1067 Qzcdb Qz107d.
Import Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075 Qzfe2 Qz0 Qz3de Qzcfc.
Import Qzee9 Qzec2 Qzcd5 Qze9c Qzef9 Qzefd Qzefa Qz8c2 Qz8c4.
Import Qz14c Qzf4 Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520.
Import Qz6e7 Qz6ee Qz6ed Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3.
Import Qz51d Qz6f2 Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866.
Import Qz6f4 Qzd83 Qzd85 Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qzea9 Qzeab.
Import Qzeac Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1 Qzebb Qzfda Qz5f7.
Import Qz323 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae Qz104f Qz1050 Qz11be.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.




(* The storage frame predicate together with a live bal_idx_stor instance laid out apart from the
   storage regions, the records, X, the key buffer and the accounts table. *)






Lemma joint_ready_frame {F}(s z:state 64 F)heap heap' ix:
instance_ready s heap ix ->w2n heap<=w2n heap' ->memaddrs z=memaddrs s ->be z=be s ->
(forall b n a,instance_segments ix b n ->contained_word b n a ->memory z a=memory s a) ->instance_ready z heap' ix.
Proof.
intros(L & Wd & Wide & C)Grow Dom Be Same;split;[exact L|split;[exact Wd|split;[exact Wide|]]].
exact(table_contents_frame s z heap heap' _ _ _(table_lanes ix)_ C Grow Wd eq_refl Dom Be Same).
Qed.

(* add_storage_write keeps the joint layout. *)



(* remove_storage_write keeps the joint layout. *)
End Qz11bf.

Module Qz11c0.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import Qzd5d Qzdf6 Qzd65 Qz670 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5.
Import Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff.
Import Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876.
Import Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f.
Import Qz31e Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184.
Import Qz64a Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f.
Import Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe.
Import Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c.
Import Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55.
Import Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac.
Import Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3.
Import Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57.
Import Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7.
Import Qzd5a Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qzd5e.
Import Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2 Qz197.
Import Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzd66 Qze99 Qze97 Qz1055 Qzeed Qzebc.
Import Qzef0 Qz1056 Qz1078 Qz1077 Qz1076 Qz1067 Qzcdb Qz630 Qz1079 Qzf83 Qz107d.
Import Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075 Qzfe2 Qz64f Qz629 Qz649 Qzefe.
Import Qz0 Qzef Qz378 Qz632 Qz3de Qzcfc Qz40 Qz56 Qz42 Qz2ef Qz50.
Import Qz154 Qz384 Qz74 Qz150 Qz51 Qz1c7 Qz62f Qz62d Qz631 Qz645.
Import Qz646 Qz640 Qz5ae Qz158 Qz189 Qz16b Qz647 Qz648 Qz50e Qz607 Qz5af Qz54b.
Import Qz64b Qz64c Qz334 Qz5b9 Qz64d Qz515 Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz672 Qz66f Qz673 Qz153 Qz674 Qz14e Qz521 Qz151 Qz527.
Import Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qz675 Qz8bf Qz690 Qz66e Qz671 Qz8c0.
Import Qz693 Qzcb4 Qz385.
Import Qz5ba Qz4d Qz9f Qzcb5 Qzcb6 Qz6a3 Qz5ac Qz102e Qz103a Qz10bf Qz107e.
Import Qz10e1 Qze96 Qze98 Qz10ee Qz1154 Qze7 Qz156 Qz88a Qz9d Qz64 Qz103d Qzf0.
Import Qz73 Qz1c Qz103e Qz14b Qz26 Qz1045 Qz1046 Qz1d0 Qz710 Qz1044 Qz679 Qz1048.
Import Qzbfc Qz1049 Qza1 Qz17b Qze8d Qz104a Qz471 Qz104b Qz1051 Qz488 Qz107a.
Import Qz1052 Qz10e6 Qz31f Qz10d0 Qz1152 Qz651 Qz1153 Qz10e7 Qz107f Qz107b Qz682 Qzdc9.
Import Qz1080 Qzcd8 Qzed5 Qzeef Qz87 Qz4e Qz76 Qz335 Qz88 Qz11c.
Import Qz7b Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz175 Qzd0 Qzdf Qz393 Qz35d Qz364 Qz65 Qz2 Qz394.
Import Qzde Qz395 Qz396 Qz82 Qz1c5 Qz398 Qz38b Qz30a Qz68 Qzc3 Qz399.
Import Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f Qz3a0 Qz3a1 Qz3a2 Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f.
Import Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449 Qz411 Qz440 Qz44e Qz41a.
Import Qz44d Qz44b Qz2f0 Qz2f1 Qz332 Qz454 Qz5f9 Qz17a Qz31a Qz31c Qz31d Qz602.
Import Qz3ae Qz5bd Qz5be Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz41 Qz5e Qz16 Qz10.
Import Qzd1 Qz95a Qzfd Qz103f Qz1040 Qz1041 Qzfe9 Qz10f4 Qz105e Qz10f5 Qzfe7 Qz10f6.
Import Qz10f7 Qz10f8 Qz10fb Qz10fc Qz10ff Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz47 Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69.
Import Qz9a Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz64e Qz650 Qz655 Qz67a Qz656.
Import Qz67b Qz657 Qz67c Qz67d Qz14a Qz67e Qz627 Qz56f Qz67f Qz152 Qz591.
Import Qz680 Qz681 Qz63e Qz873 Qz5b2 Qz5b6 Qz5b0 Qz15a Qz8d5 Qz8d6 Qz3ba.
Import Qz8cc Qz8d8 Qz3b7 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04.
Import Qzc05 Qz61c Qzed2 Qz10e4 Qz11bd Qz157 Qz169 Qz167 Qz80 Qz12f Qz16a.
Import Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz187 Qz188 Qz500 Qz501.
Import Qz166 Qz509 Qz507 Qz165 Qz50d Qz50c Qz164 Qz514 Qz163 Qz51c Qz505.
Import Qze9d Qze94 Qze95 Qze9e Qze9f Qz582 Qzea2 Qzdf2 Qzd84 Qz52c Qz54d.
Import Qzea3 Qzea4 Qzea5 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qzee1 Qzee4 Qzee9 Qzec2.
Import Qzed4 Qzcd5 Qze9c Qzef9 Qzefd Qzefa Qz8c2 Qz8c4.
Import Qz19 Qz14c Qzf4 Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520.
Import Qz6e7 Qz6ee Qz6ed Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3.
Import Qz51d Qz6f2 Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866.
Import Qz6f4 Qzd83 Qzd85 Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qz577 Qz572.
Import Qzea9 Qzeab Qzeac Qzd9b Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1.
Import Qzebb Qzfda Qz5f7 Qz323 Qz2e0 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae.
Import Qz104f Qz1050 Qz11be.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

Lemma ready_frame {F}(s t:state 64 F)hp ix:state_frame t=state_frame s ->instance_ready s hp ix ->instance_ready t hp ix.
Proof.
intros Fr(L & W & Wide & C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _(table_lanes ix)_ C(N.le_refl _)W eq_refl).
- change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Fr;reflexivity.
- change(be(state_frame t)=be(state_frame s));rewrite Fr;reflexivity.
- intros b n cell _ _;change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Fr;reflexivity.
Qed.

(* Every segment of a ready instance lies at or above its header. *)
Lemma ready_segments_above {F}(s:state 64 F)hp ix:
instance_ready s hp ix ->forall b n,instance_segments ix b n ->w2n(table_address ix)<=w2n b.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & Shape)b n Seg.
assert(L:exists pos,insertion_table_layout s(table_address ix)(array_keys(table_arrays_at ix))(array_nodes(table_arrays_at ix))
(array_order(table_arrays_at ix))pos(table_bytes ix)(Qzc08.table_stride ix)(array_capacity(table_arrays_at ix))).
{ destruct Shape as[(L & _ & _)|(pos & next & ((L & _) & _) & _)];[exists(n2w 0)|exists pos];exact L. }
destruct L as(pos & (TR & NR & OR) & K & KR & _).
unfold instance_segments,array_segments,table_segment in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Section Fixed.
Context {F:Type}(initial:state 64 F)(en:state 64 F)(h0 buf addr hp bs bo out:word 64)(r ix:table_instance)(owns:word 64->N->Prop)(lower:N).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call initial index_body en.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->segment_apart b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Apart:forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64.
Hypothesis Al:aligned 3 hp.
Hypothesis Range:w2n h0<=w2n hp<=w2n heap_limit.
Hypothesis Width:table_bytes ix=60.
Hypothesis Sep:apart_from(with_builder_buffer owns buf)ix.
Hypothesis Getter:forall getter(mid:state 64 F)val,reached index_body en get_body getter ->
in_index hp bs bo out r getter ->has_word getter(strlit "addr")addr ->
FLOOKUP(globals getter)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready getter hp ix ->
evaluate(get_body,getter)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
index_live_at h0 buf owns mid /\owns_kept owns getter mid.
























End Fixed.

(* At a system-reached idx_start_storage entry, bal_idx_stor stays live and every owned cell is
   kept. The get_pre_tx_storage reader is discharged at its actual call site; what remains are
   entry-state facts: the read row and its cache premise (as in returning_builder_index), the live
   index instance, its separation from the read table, its position above the block scratch, and
   the witness cache sites for the protected regions. *)
End Qz11c0.

Module Qz11c1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc0d Qz1074 Qz887 Qz888 Qz889 Qz63 Qz4f Qz159 Qzc08 Qzc06 Qz670 Qz184 Qzd4 Qz17c Qz18 Qz5 Qz3 Qzc09 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma witness_cache_pointer_eval {F}(s:state 64 F)hp ws item:
witness_storage_cache s hp ws item ->eval s cache_source=Some(ValWord(table_address item)).
Proof.
intros(Name & (Domain & WordAt) & _).
unfold cache_source;cbn[eval extra.OPT_MMAP];rewrite Name.
change(mem_load One(ws+n2w 32)%w(memaddrs s)(memory s)(structs s)=
Some(ValWord(table_address item))).
cbn[mem_load mem_load_f];destruct(classical_dec _)as[Read|Not];[exact(f_equal(fun x=>Some(Val x))WordAt)|contradiction].
Qed.

Theorem decoder_retains_witness_cache {F}(s t:state 64 F)hp fp sp ws item ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
sourceBase<=w2n ws ->witness_storage_cache s hp ws item ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws item.
Proof.
intros M A O WsLow (Binding & (Domain & WordAt) & Size & Older & Ready) Run.
destruct(public_decoder_heap_floor s t hp fp sp ret M A O Run)as(stop & Ptr & Grow & Max).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
assert(Frame:forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low Fit;apply(public_decoder_old_heap s t hp fp sp ret a M A O Run Fit).
intro Bad;rewrite Bad in Low;change(88<=24)in Low;lia. }
destruct decoder_keeps_ws as(C & Safe).
exists stop;split;[exact Ptr|split;[exact(conj Grow Max)|]].
split;[rewrite(run_keeps_key _ _ C (function_body guestFn_decode_witness_to_mpt,s)(proj1 M) Safe _ _ Run);exact Binding|].
split.
- split;[now rewrite Dom|unfold gas_cell in *;rewrite Frame;[exact WordAt| |]].
+ rewrite frame_slot_offset by(pose proof(w2n_lt(table_address item));lia).
unfold sourceBase in WsLow;lia.
+ assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header))as Room.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes item) _
Contents Grow Width eq_refl Dom Endian _).
intros b len a Region Cell.
pose proof(table_contents_segments s hp _ _ _ _ Contents Base Wide b len Region)as(Low & _ & Fit).
unfold contained_word in Cell;apply Frame;lia.
Qed.
End Qz11c1.

Module Qz11c2.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzc0d Qz11c1 Qz1073 Qz1074 Qz1077 Qz1067 Qz31f Qz32b Qz649 Qz31e Qz650 Qz64f Qz318 Qze1 Qz54 Qz5 Qz3 Qz81 Qz1 Qzc08 Qz159 Qz10e4.













Definition separated_witness_cache {F}(s:state 64 F)ws tab regions :=
exists hp item,heap_ptr_at s hp /\table_address item=tab /\
witness_storage_cache s hp ws item /\apart_from regions item.

Theorem reached_cache_layout_supplies_storage_sites {F}(suffix:state 64 F)regions:
code suffix=guest_table ->
(forall cache,reached after_storage_mark suffix cache_body cache ->
exists ws tab,separated_witness_cache cache ws tab regions /\
forall en,reached cache_body cache (function_body guestFn_htab_set)en ->
separated_witness_cache en ws tab regions) ->
storage_cache_sites suffix regions.
Proof.
intros Code Owned cache en tab Origin Read At T.
destruct(storage_cache_dominates_setter suffix en Code At)as(entry & Entry & Path).
pose proof(path_code _ _ Code _ _ Entry)as CodeEntry.
destruct(Owned entry Entry)as(ws & target & Current & AtSetter).
destruct(scoped_storage_cache_setter_source entry en CodeEntry Path)as(ptr & key & value & Pointer & Arg & _).
destruct(Current)as(h & q & H & Address & Cache & Split).
pose proof(witness_cache_pointer_eval entry h ws q Cache)as ByRecord.
rewrite Address,Pointer in ByRecord;injection ByRecord as <-.
unfold has_word in T,Arg;rewrite T in Arg;injection Arg as <-.
destruct(AtSetter en Path)as(hp & item & Ptr & Name & Prev & Apart).
exists hp,item;split;[exact Ptr|split;[exact Name|split;[|exact Apart]]].
apply(fresh_instance_is_reusable en hp item).
exact(proj2(proj2(proj2(proj2 Prev)))).
Qed.
End Qz11c2.

Module Qz11c3.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0 Qzfc Qz5 Qz81 Qze1 Qz318 Qz44a Qz54 Qz64f Qz64e.

Section Prefix.
Context (mark:prog 64->bool) (closed:funname->bool).

Definition checked_mark_terminal (p:prog 64) :=
match p with
| Call None f _|Call(Some(_,None))f _=>closed f
| Seq head tail=>excludes_site mark closed head && excludes_site mark closed tail
| _=>false end.

Fixpoint checked_marked_prefix p :=
if mark p then checked_mark_terminal p else
match p with
| Dec _ _ _ q=>checked_marked_prefix q
| Seq head tail=>excludes_site mark closed head && checked_marked_prefix tail
| DecCall _ _ f _ q=>closed f && checked_marked_prefix q
| _=>false end.

Hypothesis Table:forallb(excluded_entry mark closed)(functions guestAst)=true.

Local Lemma excluded_path_has_no_mark {F} p(s:state 64 F)q u:
code s=guest_table ->excludes_site mark closed p=true ->reached p s q u ->mark q=true ->False.
Proof. intros C E At Mark;pose proof(excluded_reach _ _ Table _ _ _ _ C E At);congruence. Qed.

Local Lemma marked_prefix_stops {F} p(s:state 64 F)q u:
code s=guest_table ->checked_mark_terminal p=true ->reached p s q u ->mark q=true ->
caller_path mark q u p s.
Proof.
intros C E At Mark;destruct(reach_first _ _ _ _ At)as[(-> & ->)|(v & st & Step & Rest)];[now constructor|].
exfalso;destruct Step;cbn[checked_mark_terminal]in E;try discriminate E.
- apply Bool.andb_true_iff in E as[Head _].
exact(excluded_path_has_no_mark _ _ _ _ C Head Rest Mark).
- apply Bool.andb_true_iff in E as[_ Tail].
eapply excluded_path_has_no_mark;[|exact Tail|exact Rest|exact Mark].
rewrite(evaluate_code_invariant _ _ _ _ H);exact C.
- assert(Allowed:closed f=true).
{ destruct kind as[[dst hh]|];[destruct hh|];try discriminate E;exact E. }
exact(excluded_path_has_no_mark body (set_locals ls(dec_clock s)) _ _ C
(excluded_body _ _ Table _ _ _ _ _ _ C H Allowed)Rest Mark).
Qed.

Theorem checked_mark_is_caller_prefix {F} p(s:state 64 F)q u:
checked_marked_prefix p=true ->code s=guest_table ->reached p s q u ->mark q=true ->
caller_path mark q u p s.
Proof.
revert s;induction p;intros start Check Code At Mark;
cbn[checked_marked_prefix]in Check;destruct(mark _)eqn:Here in Check;
try solve[exact(marked_prefix_stops _ _ _ _ Code Check At Mark)];try discriminate Check.
all:destruct(reach_first _ _ _ _ At)as[(Eq & Id)|(v & st & Edge & Rest)];
[rewrite <-Eq in Mark;congruence|].
- inversion Edge;subst.
eapply after_dec;[exact Here|eassumption|reflexivity|exact(IHp (set_var m val start) Check Code Rest Mark)].
- apply Bool.andb_true_iff in Check as[Head Tail].
inversion Edge;subst.
+ exfalso;eapply excluded_path_has_no_mark;eassumption.
+ eapply after_seq;try eassumption.
apply IHp2;[exact Tail| |exact Rest|exact Mark].
lazymatch goal with Run:evaluate(_,_)= (None,_)|-_ =>
rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code
end.
- apply Bool.andb_true_iff in Check as[Allowed Tail].
inversion Edge;subst.
+ exfalso;eapply excluded_path_has_no_mark;[| |exact Rest|exact Mark];[exact Code|].
eapply excluded_body;[exact Table|exact Code|eassumption|exact Allowed].
+ eapply after_bind;try eassumption;try reflexivity.
apply IHp;[exact Tail| |exact Rest|exact Mark].
lazymatch goal with Run:evaluate(_,_)=(Some(panSem.Return _),?fin)|-_ =>
change(code fin=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code
end.
Qed.
End Prefix.

Section Frame.
Context {F:Type}(mark:prog 64->bool)(allow:funname->bool)
(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).

Hypothesis Code:code start=guest_table.
Hypothesis Calls:returning_frame_calls root start P allow.

Theorem checked_caller_prefix_frame target u p s:
caller_path mark target u p s ->
checked_frame_control (fun _=>false) allow (before_mark mark p)=true ->
reached root start p s ->P(state_frame s) ->P(state_frame u).
Proof.
intros Path;induction Path as[On|k sh e q st v Off E Val Path IH|
a q st mid Off Run Path IH|k sh f args q st body ls rt v mid Off Entry Run Val Ret Path IH].
- intros _ _ Initial;exact Initial.
- cbn[before_mark];rewrite Off;intros Check At Initial.
apply IH;[exact Check|eapply reached_child;[exact At|apply dec_run;assumption]|exact Initial].
- cbn[before_mark];rewrite Off;cbn[checked_frame_control];intros Check At Initial.
apply Bool.andb_true_iff in Check as[Head Tail].
apply IH;[exact Tail|eapply reached_child;[exact At|apply seq_right_run;exact Run]|].
exact(checked_normal_frame_control root start P Code (fun _=>false) allow Calls
ltac:(intros;discriminate) a Head st mid None
(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) Run Logic.I Initial).
- cbn[before_mark];rewrite Off;cbn[checked_frame_control];intros Check At Initial.
apply Bool.andb_true_iff in Check as[Allowed Tail].
apply IH;[exact Tail|eapply reached_child;[exact At|eapply continuation_run;eassumption]|].
assert(Entered:reached root start body(set_locals ls(dec_clock st))).
{ eapply reached_child;[exact At|eapply bound_run;exact Entry]. }
destruct Entry as(vs & _ & Lookup & _);rewrite(path_code _ _ Code _ _ At)in Lookup.
exact(Calls f vs body ls rt Allowed Lookup _ _ v Entered Run Initial).
Qed.
End Frame.
End Qz11c3.

Module Qz11c4.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz11c2 Qz1073 Qz1074 Qz11c3 Qzfc Qze0 Qz1187 Qz318 Qz31f Qz32b Qz649 Qz31e Qz54 Qz64f Qze1 Qz44a Qz81 Qz5 Qz3 Qz32a.

Definition witness_cache_read_call f :=
(bool_decide(f=strlit "htab_get") || bool_decide(f=strlit "decode_witness_to_mpt"))%bool.

Local Definition cache_publish :=
match cache_tail with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ tail))=>tail|_=>Skip end.
Local Definition cache_publish_call :=
match cache_publish with Seq head _=>head|_=>Skip end.
Local Definition cache_publish_return :=
match cache_publish with Seq _ tail=>tail|_=>Skip end.
Local Definition cache_publication_gate (p:prog 64):=
match p with
| Seq(Call _ f [Var Local tab;Var Local key;_])(panLang.Return(Var Local arg))=>
bool_decide(f=strlit "htab_set" /\tab=strlit "t" /\key=strlit "root" /\arg=strlit "node")
| _=>false end.

Local Example cache_publication_sites :
guest_sites cache_publication_gate cache_body=[cache_publish;cache_publish].
Proof. vm_compute;reflexivity. Qed.

Local Example cache_publication_prefix_checked :
forallb(excluded_entry cache_publication_gate cache_helper)(functions guestAst)=true /\
checked_marked_prefix cache_publication_gate cache_helper cache_body=true /\
excludes_before_gate cache_publication_gate cache_writer cache_helper cache_body=true /\
checked_frame_control (fun _=>false) witness_cache_read_call
(before_mark cache_publication_gate cache_body)=true /\
checked_marked_prefix cache_writer cache_helper cache_publish_call=true /\
excludes_site cache_writer cache_helper cache_publish_return=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem witness_cache_frame_before_setter {F}(cache en:state 64 F)P:
code cache=guest_table ->
returning_frame_calls cache_body cache P witness_cache_read_call ->
P(state_frame cache) ->
reached cache_body cache (function_body guestFn_htab_set)en ->
P(state_frame en).
Proof.
intros Code Calls Initial At.
destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents
cache_body cache en (function_body guestFn_htab_set) Code eq_refl eq_refl At eq_refl)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]);[discriminate|].
assert(Write:cache_writer site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];exact Name. }
destruct cache_publication_prefix_checked as(Closed & PathCheck & Gate & CutCheck & CallCheck & RetCheck).
destruct(reaches_through_gate cache_publication_gate cache_writer cache_helper
(proj1 cache_operands_checked) cache_body cache site caller Code Gate Site Write)
as(p & gate & Marker & Visit & Local).
pose proof(checked_mark_is_caller_prefix cache_publication_gate cache_helper Closed
cache_body cache p gate PathCheck Code Visit Marker)as Path.
pose proof(checked_caller_prefix_frame cache_publication_gate witness_cache_read_call
cache_body cache P Code Calls _ _ _ _ Path CutCheck (reached_root _ _) Initial)as Kept.
pose proof(reached_selected cache_publication_gate cache_body cache gate p Code Visit Marker)as Known.
rewrite cache_publication_sites in Known.
assert(Target:p=cache_publish)by(destruct Known as[<-|[<-|[]]];reflexivity).
subst p.
change(reached(Seq cache_publish_call cache_publish_return)gate site caller)in Local.
destruct(reach_first _ _ _ _ Local)as[(Eq & Id)|(q & st & Step & Rest)];[rewrite <-Eq in Write;discriminate Write|].
pose proof(path_code _ _ Code _ _ Visit)as GateCode.
inversion Step;subst.
- lazymatch type of Rest with reached _ ?st _ _ =>
pose proof(checked_mark_is_caller_prefix cache_writer cache_helper (proj1 cache_operands_checked)
cache_publish_call st site caller CallCheck GateCode Rest Write)as Stop end.
unfold cache_publish_call,cache_publish,cache_tail,cache_body in Stop.
cbn[function_body guestFn_ws_storage_trie body]in Stop.
inversion Stop;subst;exact Kept.
- lazymatch goal with Run:evaluate(cache_publish_call,_)=(None,?st)|-_ =>
pose proof(excluded_reach _ _ (proj1 cache_operands_checked) _ st _ _
(eq_trans(evaluate_code_invariant _ _ _ _ Run)GateCode) RetCheck Rest)as No end.
congruence.
Qed.
End Qz11c4.

Module Qz11c5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc0d Qzc08 Qzc09 Qz673 Qz670 Qz662 Qz17c Qz1074 Qz159 Qz4f Qz1 Qz4a Qz184 Qzd4 Qz18 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition witness_cache_regions ws (owns:word 64->N->Prop) b len :=
(b=ws /\len=40) \/owns b len.

Example cache_setter_retains_ws :
forallb(Qz17c.entry_ok (strlit "ws") cache_helper)(functions guestAst)=true /\
keeps_key (strlit "ws") cache_helper (function_body guestFn_htab_set)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem witness_cache_setter_retains_regions {F}(s t:state 64 F)hp ws item owns key value ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
sourceBase<=w2n ws ->witness_storage_cache s hp ws item ->apart_from owns item ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owned_query 32 (witness_cache_regions ws owns) key ->
has_word s(strlit "t")(table_address item) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop arrays,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws(replace_arrays item arrays) /\apart_from owns(replace_arrays item arrays) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low (Ws & (Domain & Pointer) & Width & Older & Ready) Away Bounds (Fit & Cover) T K V Run.
set(regions:=witness_cache_regions ws owns).
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header))as Room.
assert(Apart:apart_from regions item).
{ intros b len c n [(-> & ->)|Own] Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(instance_span s hp item _ _ Ready Seg));lia. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|Own];[unfold sourceBase in Low;lia|exact(Bounds b len Own)]. }
assert(Group:instance_group s hp regions[item]).
{ split;[intros r [<-|[]];exact(conj Ready Apart)|intros p q [<-|[]] [<-|[]];congruence]. }
assert(Query:forall a,query_words key(table_bytes item)a ->
exists b len,other_segments regions [] b len /\contained_word b len a).
{ intros a Kind;rewrite Width in Kind;destruct(Cover a Kind)as(b & len & R & Cell).
exists b,len;exact(conj(or_introl R)Cell). }
destruct(insert_in_table_group s t hp regions item [] key value ret Group
(fun _ In=>ltac:(contradiction)) RegionBounds Query ltac:(now rewrite Width)
H A Limit M T K V Run)as(stop & arrays & Ptr & Align & Span & Final & Keep).
destruct(proj1 Final(replace_arrays item arrays)(or_introl eq_refl))as(New & SeparatedRanges).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & _).
exists stop,arrays;split;[exact Ptr|split;[exact Align|split;[exact Span|]]].
split.
- split.
+ rewrite(run_keeps_key _ _ (proj1 cache_setter_retains_ws) (function_body guestFn_htab_set,s)
(proj1 M)(proj2 cache_setter_retains_ws) _ _ Run);exact Ws.
+ split;[split;[now rewrite Dom|]|exact(conj Width(conj Older New))].
unfold gas_cell in *;rewrite(Keep ws 40 _ (or_introl(or_introl(conj eq_refl eq_refl)))).
* exact Pointer.
* unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[intros b len c n O St;exact(SeparatedRanges b len c n(or_intror O) St)|].
intros b len a O Cell;exact(Keep b len a(or_introl(or_intror O))Cell).
Qed.
End Qz11c5.

Module Qz11c6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc0d Qz8d4 Qz884 Qz88e Qz889 Qz888 Qz2e9 Qzfc Qze0 Qz320 Qz5ba Qz1c6 Qz76 Qz63 Qz4f Qz159 Qz41a Qz3ab Qz8ee Qz280 Qzbfc Qz6a3 Qz184 Qz81 Qz54 Qz18 Qz5 Qz3 Qz17c Qz4a Qzc08 Qzc06 Qz2ac Qze50 Qz55 Qz51 Qze3 Qzd4 Qzc09.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Abbreviation root:=(function_body guestFn_state_init).

Definition world_initializer_tail :=
match root with Seq _ tail=>tail|_=>Skip end.

Lemma world_initializer_tail_checked :
root=Seq(allocate_global_bytes(strlit "ws")40)world_initializer_tail /\
prefix_target public_root_mark [] world_initializer_tail=Some root_binding.
Proof. split;reflexivity. Qed.

Local Lemma block_creation_uses_frontier {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(block_creation,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord hp).
Proof.
intros M H Limit Run.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields
s t ret eq_refl Run)as(mid & Alloc & Fields).
destruct(allocate_global_layout s mid (strlit "bs")80 hp (proj1 M) H Limit eq_refl Alloc)
as(_ & _ & _ & Globals).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (block_state_fields,mid)(proj1 Mm)
ltac:(vm_compute;reflexivity) _ _ Fields).
change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord hp)).
rewrite Globals,FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem state_init_witness_cache_at_frontier {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
exists hp ws bs item,heap_ptr_at t hp /\w2n hp<=w2n heap_limit /\
sourceBase<=w2n ws /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
heap_ptr_at s ws /\witness_storage_cache t hp ws item.
Proof.
intros M A Run;pose proof A as(ws & fp & sp & Ptr & Geo).
pose proof Geo as(Low & Limit & _).
destruct(returning_sequence (allocate_global_bytes(strlit "ws")40) world_initializer_tail
s t ret eq_refl Run)as(mid & Alloc & Tail).
destruct(allocate_global_layout s mid (strlit "ws")40 ws (proj1 M)(proj1 Ptr) Limit eq_refl Alloc)
as(Room & Top & Al & Globals).
set(next:=heap_next ws(n2w 40))in *.
assert(H:heap_ptr_at mid next)by(unfold heap_ptr_at;rewrite Globals,!FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws))by(rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
pose proof(Qz280.allocate_world_state s mid M A Alloc)as Am.
destruct(checked_prefix_path _ _ _ _ (proj2 world_initializer_tail_checked) _ mid mid t ret
(reached_root _ _) Tail)as(pre & last & Path & At & _ & Decode).
destruct(before_mark_state _ _ _ _ _ Path)as(cut & Cut & Data).
set(prefix:=before_mark public_root_mark world_initializer_tail)in Cut.
pose proof(f_equal snd Data)as G;change(globals cut=globals pre)in G.
assert(Ar:guest_arenas pre).
{ destruct(arena_check_sound _ block_setup_env_sound prefix ltac:(vm_compute;reflexivity)
mid cut _ Mm Am Cut Logic.I)as(h & f & p & Ps & O).
exists h,f,p;split;[unfold arena_pointers in *;now rewrite <-G|exact O]. }
assert(Funded:allocated_through(w2n ws+40)(globals pre)).
{ rewrite <-G.
exact(table_run_floor mid cut prefix _ _ ltac:(vm_compute;reflexivity) Mm
(ex_intro _ next(conj H(conj Room Top))) Cut (or_introl eq_refl)). }
assert(Placed:FLOOKUP(globals pre)(strlit "ws")=Some(ValWord ws)).
{ rewrite <-G, (run_keeps_key _ _ world_state_unchanged_by_tables
(before_mark public_root_mark world_initializer_tail,mid)(proj1 Mm) ltac:(vm_compute;reflexivity) _ _ Cut).
exact Ws. }
pose proof(path_mapped _ _ _ _ Mm At)as Mp.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Decode)
as(vs & body & ls & rt & rv & fin & end_ & Args & Lookup & Enter & Get & Post & Initialise & End & _).
rewrite(proj1 Mp)in Lookup.
pose proof(block_setup_env_sound (strlit "decode_witness_to_mpt") eq_refl
vs body ls rt Lookup (dec_clock pre) fin rv Mp Ar Get)as Af.
assert(Decl:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=
Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct Ar as(h & f & p & Arenas & Order).
destruct Funded as(h' & P & Bound & Max).
rewrite(proj1 Arenas)in P;injection P as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(public_decoder_heap_floor entry fin h f p rv Mp Arenas Order Get)as (upper & U & Ug & Um).
destruct Af as(tab & f' & p' & AP & O).
unfold heap_ptr_at in U;rewrite(proj1 AP)in U;injection U as <-.
destruct O as(TabLow & TabMax & _ & _ & _ & TabAl & _).
lazymatch type of Initialise with evaluate(_,?st)=_=>set(fields:=st) in * end.
change(evaluate(world_state_fields,fields)=(Some(panSem.Return ret),end_))in Initialise.
rewrite witness_cache_initializer_shape in Initialise.
set(install_root:=Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))in Initialise.
destruct(returning_sequence install_root witness_cache_initializer fields end_ ret eq_refl Initialise)
as(cache & Store & RunCache).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & StoreG).
assert(CacheWs:FLOOKUP(globals cache)(strlit "ws")=Some(ValWord ws)).
{ destruct decoder_keeps_ws as(C & Checked).
rewrite StoreG;change(FLOOKUP(globals fin)(strlit "ws")=Some(ValWord ws)).
rewrite(run_keeps_key _ _ C (function_body guestFn_decode_witness_to_mpt,entry)(proj1 Mp) Checked _ _ Get).
exact Placed. }
assert(Mcache:mapped cache).
{ exact(mapped_preserved _ _ _ _ Store (mapped_preserved _ _ _ _ Get Mp)). }
destruct(witness_cache_installed_before_block cache end_ ws tab ret Mcache
ltac:(unfold heap_ptr_at;rewrite StoreG;exact(proj1 AP)) TabAl TabLow TabMax CacheWs ltac:(lia) RunCache)
as(z & heap & item & Where & (final & Block & Efinal) & HZ & AZ & Span & Zws & Slot & Address & Size & Ready).
pose proof(path_mapped _ _ _ _ Mcache Where)as Mz.
assert(Witness:witness_storage_cache z heap ws item).
{ unfold witness_storage_cache;rewrite Address.
split;[exact Zws|split;[exact Slot|split;[exact Size|split;[|exact Ready]]]].
eapply N.le_trans;[exact Bound|exact Ug]. }
destruct(block_creation_retains_witness_cache z final heap ws item ret Mz HZ (proj2 Span) Witness Block)
as(hp & Hf & Hg & Cache).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Decode)as(done & Whole & Last).
rewrite Tail in Whole;injection Whole as <-.
assert(Transfer:memory_globals t=memory_globals final).
{ transitivity(memory_globals last);[exact Last|].
change(memory_globals(state_frame last)=memory_globals(state_frame final)).
rewrite End,Efinal;reflexivity. }
assert(Dom:memaddrs t=memaddrs final).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as At0.
pose proof(proj1(evaluate_invariants _ _ _ _ Block))as At1.
rewrite At0,At1,(proj2 Mz),(proj2 M);reflexivity. }
assert(Byte:be t=be final).
{ pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as WholeByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Alloc))))as AllocByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Get))))as DecodeByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Store))))as StoreByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Block))))as BlockByte.
change(be cache=be fin)in StoreByte;change(be fin=be pre)in DecodeByte.
rewrite WholeByte,BlockByte,(reached_byte_order _ _ _ _ Where),StoreByte,DecodeByte,
(reached_byte_order _ _ _ _ At),AllocByte;reflexivity. }
pose proof(f_equal fst Transfer)as Mem;change(memory t=memory final)in Mem.
pose proof(f_equal snd Transfer)as Gl;change(globals t=globals final)in Gl.
pose proof(block_creation_uses_frontier z final heap ret Mz HZ (proj2 Span) Block)as Bs.
destruct Cache as(Fws & (D & W) & Width & Older & Base & Key & Wide & Layout).
exists hp,ws,heap,item;split;[unfold heap_ptr_at;now rewrite Gl|split;[exact(proj2 Hg)|]].
split;[exact Low|split;[now rewrite Gl|split;[|]]].
{ intros b len Seg;exact(proj2(instance_span z heap item b len Ready Seg)). }
split;[exact(proj1 Ptr)|].
split;[now rewrite Gl|split;[split;[now rewrite Dom|unfold gas_cell;now rewrite Mem]|]].
split;[exact Width|split;[exact Older|split;[exact Base|split;[exact Key|split;[exact Wide|]]]]].
apply(table_contents_frame final t hp hp _ _ _ (table_lanes item) _ Layout (N.le_refl _) Key eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End Qz11c6.

Module Qz11c7.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz624 Qz625 Qz927 Qz7c1 Qz3ae Qz2f2 Qz318 Qz44a Qz1e Qz81 Qze1 Qz5 Qz3 Qz7 Qz453 Qz44e Qz18 Qz44b Qz63 Qz4f Qz159 Qz3ab Qz173 Qz44d Qz8e8 Qz332 Qz31e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition digit_startup_calls (f:funname):=
before_database_calls f || bool_decide(f=strlit "u256_ws_init").

Definition digit_startup_prefix:=
[first_initializer;sha_start;sponge_start;mpt_ssz_start;mpt_start;workspace_start].

Fixpoint digit_startup_prefix_checked observer prefix:=
match prefix with
| []=>true
| p::tail=>negb(observer(List.fold_right Seq after_workspace prefix)) &&
excludes_site observer digit_startup_calls p && digit_startup_prefix_checked observer tail
end.

Definition digit_observer_checked observer:=
negb(observer Qz1e.entry_call) &&
List.forallb(excluded_entry observer digit_startup_calls)(functions guestAst) &&
digit_startup_prefix_checked observer digit_startup_prefix &&
List.forallb(excluded_entry observer writer_family)(functions guestAst).

Local Lemma split_digit_startup {F} mark a b(s u:state 64 F)p:
List.forallb(excluded_entry mark digit_startup_calls)(functions guestAst)=true ->
code s=guest_table ->mark(Seq a b)=false ->
excludes_site mark digit_startup_calls a=true ->mark p=true ->
reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\ reached b t p u.
Proof.
intros Closed C Off Excluded At Visit.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Rest)];[congruence|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed _ _ _ _ C Excluded Rest);congruence.
- eauto.
Qed.

Theorem reached_digit_workspace {F}(start u:state 64 F) observer p:
mapped start ->base_addr start=n2w sourceBase ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
digit_observer_checked observer=true ->observer p=true ->
reached Qz1e.entry_call start p u ->
exists digits,heap_ptr_at(startup_mpt_state start)digits /\
FLOOKUP(globals u)workspace_key=Some(ValWord digits) /\
allocated_through(w2n digits+640)(globals u).
Proof.
intros M Base Zero Checked Mark Visit.
unfold digit_observer_checked in Checked.
repeat rewrite andb_true_iff in Checked.
destruct Checked as(((Entry & Early) & Prefix) & Writers).
apply negb_true_iff in Entry.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(List.fold_right Seq after_workspace digit_startup_prefix)entry p u)in Tail.
cbn[List.fold_right digit_startup_prefix]in Tail.
cbn[digit_startup_prefix_checked digit_startup_prefix List.fold_right]in Prefix.
repeat rewrite andb_true_iff in Prefix.
destruct Prefix as((O1 & X1) & (O2 & X2) & (O3 & X3) & (O4 & X4) & (O5 & X5) & (O6 & X6) & _).
apply negb_true_iff in O1,O2,O3,O4,O5,O6.
assert(Me:mapped entry)by exact M.
destruct(split_digit_startup observer first_initializer _ entry u p Early (proj1 Me) O1 X1 Mark Tail)
as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem Me)as Ma.
destruct(split_digit_startup observer sha_start _ a u p Early (proj1 Ma) O2 X2 Mark T1)
as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
destruct(split_digit_startup observer sponge_start _ b u p Early (proj1 Mb) O3 X3 Mark T2)
as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb)as Mc.
destruct(split_digit_startup observer mpt_ssz_start _ c u p Early (proj1 Mc) O4 X4 Mark T3)
as(d & Ssz & T4).
pose proof(mapped_preserved _ _ _ _ Ssz Mc)as Md.
destruct(split_digit_startup observer mpt_start _ d u p Early (proj1 Md) O5 X5 Mark T4)
as(e & Mpt & T5).
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Mm.
destruct(split_digit_startup observer workspace_start _ e u p Early (proj1 Mm) O6 X6 Mark T5)
as(f & Init & Rest).
assert(Before:evaluate(before_workspace,a)=(None,e)).
{ unfold before_workspace;eapply normal_sequence;[exact Sha|].
eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption. }
destruct(before_workspace_arenas _ _ None Ma (first_initializer_arenas entry a Me Base Mem) Before Logic.I)
as(digits & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),
(startup_preserves_workspace first_initializer entry a (proj1 Me) eq_refl Mem);exact Zero. }
destruct(install_workspace e f digits (proj1 Mm) H Hi Ze Init)as(Room & Max & Ptr & Stable).
exists digits;split.
- unfold startup_mpt_state;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];
rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u Rest)|].
pose proof(mapped_preserved _ _ _ _ Init Mm)as Mf.
refine(runtime_heap_floor after_workspace f (w2n digits+640)(proj1 Mf) _ observer Writers
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(exists(heap_next digits(n2w 640));auto) p u Rest Mark).
intros q y args Path Call.
pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_workspace f _ _ (proj1 Mf)
ltac:(vm_compute;reflexivity) Path)as Bad.
destruct q;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];discriminate Bad.
Qed.

Example state_init_digit_observer : digit_observer_checked state_init_mark=true.
Proof. vm_compute;reflexivity. Qed.
End Qz11c7.

Module Qz11c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qz11c6 Qzc0d Qz88f Qz883 Qz77f Qz18 Qz63 Qz159 Qz4f Qzc08 Qz81 Qz5 Qz3 Qz679 Qz40 Qz88d Qz7 Qz8f Qz6ad Qz890 Qz453 Qz330 Qz32b Qz1e Qze1 Qz2ac Qz23 Qz173 Qzd3b Qzb00 Qz3b8 Qz4fa Qz2e9 Qz8ea Qz56 Qz55 Qz54 Qze50 Qzc06 Qz184 Qzd4 Qze2d Qz927 Qz44f Qz450 Qz11c7 Qz625 Qz318 Qz8e9 Qzc46 Qzc3d Qzc3f Qzc3e Qze2f.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.





Definition witness_cache_after_workspaces {F}(start:state 64 F)(ws:word 64):=
w2n sponge_frontier<=w2n ws /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n ws) /\
(exists digits,heap_ptr_at(startup_mpt_state start)digits /\w2n digits+640<=w2n ws) /\
(exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n ws).

Theorem initialized_attempt_witness_cache input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->
exists hp ws bs item,heap_ptr_at st hp /\w2n hp<=w2n heap_limit /\sourceBase<=w2n ws /\
FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache st hp ws item /\
(forall nib digits,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->
heap_ptr_at(startup_mpt_state start)digits ->w2n nib+64<=w2n digits).
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D). }
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:initialized_attempt_tail<>discard "state_init" state_setup_args)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
pose proof(path_code _ _ (proj1 M) _ _ P)as C.
assert(Fn:FLOOKUP guest_table(strlit "state_init")=
Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(returned_discard_has_clock _ _ _ _ Returned). }
destruct(state_init_witness_cache_at_frontier (set_locals ls(dec_clock pre)) last v
(path_mapped _ _ _ _ M At) (installed_initializer_arenas input ctxt s0 k D _ At) Run)
as(hp & ws & bs & item & Ptr & Bound & Low & Named & Older & Incoming & Own).
destruct(state_init_cache_workspace_order_with_startup_nibble start (set_locals ls(dec_clock pre)) M
(declaration_base _ _ _ D) At)as(base & Frame & Sponge & Key & (nib & StartupNib & _ & NibRoom & NibBeforeDigits)).
unfold heap_ptr_at in Frame,Incoming;rewrite Incoming in Frame;injection Frame as <-.
destruct(reached_digit_workspace start (set_locals ls(dec_clock pre)) state_init_mark
(function_body guestFn_state_init) M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) state_init_digit_observer state_init_signature At)
as(digits & Origin & _ & (ptr & Here & Room & _)).
rewrite Incoming in Here;injection Here as <-.
assert(Workspace:witness_cache_after_workspaces start ws).
{ split;[exact Sponge|split;[exact Key|split]].
- exists digits;exact(conj Origin Room).
- exists nib;exact(conj StartupNib NibRoom). }
exists hp,ws,bs,item;split;[exact Ptr|split;[exact Bound|split;[exact Low|split;[exact Named|split;[exact Older|]]]]].
split;[exact Workspace|split;[exact Own|]].
intros buf first Binding First;rewrite StartupNib in Binding;injection Binding as <-.
exact(NibBeforeDigits first First).
Qed.


Lemma witness_cache_frame_data {F}(s t:state 64 F)hp ws item:
memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->globals t=globals s ->
witness_storage_cache s hp ws item ->witness_storage_cache t hp ws item.
Proof.
intros Dom Byte Mem Globals (Ws & (Domain & Pointer) & Width & Older & Base & Key & Wide & Layout).
split;[now rewrite Globals|split;[split;[now rewrite Dom|unfold gas_cell;now rewrite Mem]|]].
split;[exact Width|split;[exact Older|split;[exact Base|split;[exact Key|split;[exact Wide|]]]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Layout (N.le_refl _) Key eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End Qz11c8.

Module Qz11c9.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzc0d Qzd3a Qzc54 Qz362 Qz8f3 Qzb5b Qzb1e Qz927 Qzd2e Qz44f Qz5d5 Qz81 Qze1 Qz2ac Qz54 Qz5 Qz3 Qz1 Qz159 Qz4f Qz184 Qzd4 Qzc08 Qzc06 Qz670 Qzc09 Qz17c Qz889 Qz318 Qz1e Qz23 Qzc3f Qz3ab Qz4a Qz8eb.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example payload_header_keeps_witness_pointer :
keeps_key(strlit "ws")outside_state_init payload_header_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_payload_header_keeps_witness_cache input ctxt s0 k en fin hdr si pl arr n ret lower floor ws (bs:word 64) item lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->
heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->witness_storage_cache en hdr ws item ->
block_witness_forest en ws bs lo hi ->
w2n sponge_frontier<=floor ->floor<=w2n ws ->
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=floor) ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->w2n bs+8<=w2n hdr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists hp,heap_ptr_at fin hp /\w2n hdr<=w2n hp<=w2n heap_limit /\witness_storage_cache fin hp ws item /\
block_witness_forest fin ws bs lo hi /\
(forall a,floor<=w2n a ->w2n a+8<=w2n hdr ->memory fin a=memory en a).
Proof.
intros D start Site Hp Limit Table Si Obj PlLo PlHi Arr Count Bound Order Room Indexed
(Ws & (Domain & Pointer) & Size & Older & Ready) Forest Floor WsFloor KeyFloor SegBelow Below Prior Saved Run Time.
assert(Code:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(path_code _ _ Code _ _ Site)as C.
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(SegBelow _ _ Header)as End.
assert(Pair:forall a first second,floor<=w2n a ->w2n a+16<=w2n hdr ->
remembered_pair en a first second ->remembered_pair fin a first second).
{ intros a first second Lo Hi Values.
assert(Placement:descriptor_order start hdr a)
by(right;intros key H;specialize(KeyFloor key H);lia).
exact(returning_header_pair input ctxt s0 k en fin hdr si pl arr n ret lower a first second
D Site Hp Limit Table Si Obj PlLo PlHi Arr Count Bound Order Room Indexed
Values ltac:(lia) Hi Placement Prior Saved Run Time). }
assert(Keep:forall a,floor<=w2n a ->w2n a+8<=w2n hdr ->memory fin a=memory en a).
{ intros a Lo Hi;destruct(N.leb_spec(w2n a+16)(w2n hdr))as[Fits|Last].
- destruct(memory en a)as[first]eqn:A;destruct(memory en(a+n2w 8)%w)as[second]eqn:B.
exact(proj1(Pair a first second Lo Fits(conj A B))).
- set(prev:=(a-n2w 8)%w).
assert(Offset:w2n prev=w2n a-8).
{ unfold prev;rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(8<=w2n a);lia]. }
assert(Next:(prev+n2w 8)%w=a).
{ apply w2n_11;rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia. }
destruct(memory en prev)as[first]eqn:A;destruct(memory en a)as[second]eqn:B.
assert(Values:remembered_pair en prev first second).
{ split;[exact A|rewrite Next;exact B]. }
pose proof(proj2(Pair prev first second ltac:(lia) ltac:(lia) Values))as LastWord.
change(memory fin(prev+n2w 8)%w=Word second)in LastWord.
rewrite Next in LastWord;exact LastWord. }
destruct(returning_payload_header_floor en fin (w2n hdr) ret C
(ex_intro _ hdr(conj Hp(conj(N.le_refl _)Limit))) Run)as(hp & Ptr & Grow & Max).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (payload_header_body,en) C
payload_header_keeps_witness_pointer _ _ Run)as Key.
exists hp;split;[exact Ptr|split;[exact(conj Grow Max)|split;[|]]].
2:{ split;[|exact Keep].
pose proof(run_keeps_key _ _ (proj1 block_pointer_after_init) (payload_header_body,en) C
eq_refl _ _ Run)as KeepBlock.
exact(block_witness_forest_frame en fin ws bs hdr lo hi Forest Hp
(ex_intro _ hp(conj Ptr(conj Grow Max)))KeepBlock Key (fun a Lower Upper=>Keep a ltac:(lia) Upper)). }
split;[now rewrite Key|].
split.
- split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Pointer| |]].
+ rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
+ rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
- split;[exact Size|split;[exact Older|]].
pose proof Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame en fin hdr hp _ _ _ (table_lanes item) _
Contents Grow Width eq_refl Dom Byte _).
intros b len a Part Cell.
pose proof(proj1(instance_span en hdr item b len Ready Part))as L.
pose proof(SegBelow b len Part)as R.
unfold contained_word in Cell;apply Keep;lia.
Qed.
End Qz11c9.

Module Qz11ca.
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
Theorem setup_attempt_descriptors_above_sponge input ctxt s0 k d c p u:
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
(exists lo arr count,w2n sponge_frontier+16<=lo /\valid_input_witness_rows b si arr count lo /\w2n arr+16*count<=w2n fin).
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
{ lia. }
split;[|lia].
apply(valid_input_witness_rows_frame c b si arr fin count (w2n base) ltac:(lia) ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.

Qed.
End Qz11ca.

Module Qz11cb.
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
Import Qzbc5 Qzbbf Qzbc6 Qzbc7 Qz876 Qz927 Qz7cb.
Import Qzbe9 Qzbed Qzbec Qzbf6 Qzbf7 Qzbf8 Qz88f Qz6ad Qz881 Qzbe6 Qzc45 Qzbe4 Qzc43 Qzc1c Qz930 Qzc1b Qzc3f.
Import Qz11ca.
Theorem initialized_witness_registry_floor input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start initialized_attempt_tail u ->
exists si pl fin key,has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n si+96<=w2n pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_through(w2n fin)(globals u) /\decoded_tx_descriptors u pl fin /\
(exists lo ws bs,w2n sponge_frontier+16<=lo /\block_witness_forest u ws bs lo(w2n si) /\
exists tab arr count,memory u ws=panSem.Word tab /\owned_witness_database u tab arr count lo(w2n si) /\
w2n arr+16*count<=w2n ws /\sourceBase<=w2n tab /\(0<count ->sourceBase<=w2n arr) /\
protected_registered_database u ws tab arr (w2n si)count lo(w2n si) /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n digits+640<=w2n si) /\
(forall hash,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si)).
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz1e.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_attempt_descriptors_above_sponge input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
pose proof(valid_input_witness_rows_frame b db si arr fin count lo ltac:(lia) Extent Slots Rows)
as(Small & RowPtr & RowCount & RowData & RowOrder).
destruct(setup_decodes_registered_witness db u si arr sponge_state_address sponge_pad_address out
count m lo (w2n si) (w2n fin) initialized_attempt_tail
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia) Extent RowOrder
As Ap ltac:(lia) ltac:(lia) ltac:(lia) SiSpan Rdb Mk)
as(tab & z0 & finish & en & last0 & hash & decoded & _ & Route & Code & _ & _ & _ & _ & _ & _ &
ws & bs & Forest & Pointer & Registry & RegistryRange & RegistryLow & RowsLow & Protect).
pose proof(setup_tail_state finish u Code Route)as Equal;subst finish.
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,key;split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[exact Gap|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Fl|]]]]].
split.
- apply(transport_decoded_descriptors b u pl fin fin Desc (N.le_refl _));intros;apply Keep;lia.
- exists lo,ws,bs;split;[exact Lo|split;[exact Forest|]].
exists tab,arr,count.
assert(HashFit:forall hash,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si).
{ intros hash_ptr Binding.
change(FLOOKUP(globals(startup_mpt_state(set_clock k s0)))(strlit "mpt_hash_scratch")=Some(ValWord hash_ptr))in Binding.
rewrite OutStart in Binding;injection Binding as <-;exact OutRoom. }
exact(conj Pointer(conj Registry(conj RegistryRange(conj RegistryLow(conj RowsLow(conj Protect(conj DigitFit HashFit))))))).
Qed.
End Qz11cb.

Module Qz11cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qz11c6 Qzc0d Qz88f Qz883 Qz77f Qz18 Qz63 Qz159 Qz4f Qzc08 Qz81 Qz5 Qz3 Qz679 Qz40 Qz88d Qz7 Qz8f Qz6ad Qz890 Qz453 Qz330 Qz32b Qz1e Qze1 Qz2ac Qz23 Qz173 Qzd3b Qzb00 Qz3b8 Qz4fa Qz2e9 Qz8ea Qz56 Qz55 Qz54 Qze50 Qzc06 Qz184 Qzd4 Qze2d Qz927 Qz44f Qz450 Qz11c7 Qz625 Qz318 Qz8e9 Qzc46 Qzc3d Qzc3f Qzc3e Qze2f.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Import Qz11c8 Qz11cb.
Theorem reached_header_witness_workspace input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start header_binding h ->
exists hp ws bs item,heap_ptr_at h hp /\w2n hp<=w2n heap_limit /\sourceBase<=w2n ws /\
FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache h hp ws item /\
(exists lo hi,w2n sponge_frontier+16<=lo /\w2n sponge_frontier+16<=hi /\block_witness_forest h ws bs lo hi /\registered_witness_layout start h ws lo hi).
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D). }
destruct header_scan_checked as(U & Check & Read).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Site)as(st & Origin & Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Origin)as(hp & ws & bs & item & Ptr & Bound & Low & Bs & Older & Workspaces & Own & NibOrder).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Check (proj1 Ms) Route))as(t & Run & Mg).
pose proof(read_only_sound _ (@no_reads_sound _) _ Read _ _ _ (proj1 Ms) Run)as Same.
assert(Gl:globals h=globals st)by(rewrite <-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite <-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
assert(Dom:memaddrs h=memaddrs st)by(rewrite(proj2(path_mapped _ _ _ _ M Site)),(proj2 Ms);reflexivity).
assert(Byte:be h=be st)by(rewrite(reached_byte_order _ _ _ _ Site),(reached_byte_order _ _ _ _ Origin);reflexivity).
exists hp,ws,bs,item;split;[unfold heap_ptr_at;now rewrite Gl|split;[exact Bound|split;[exact Low|]]].
split;[now rewrite Gl|split;[exact Older|split;[exact Workspaces|]]].
split;[exact(witness_cache_frame_data st h hp ws item Dom Byte Mem Gl Own)|].
destruct(initialized_witness_registry_floor input ctxt s0 k st D Origin)
as(si & pl & fin & key & _ & _ & _ & _ & StartKey & Sponge & KeyEnd & _ & _ & lo & world & block & Lo & Forest &
tab & arr & count & Db & _ & Extent & _ & _ & Registry & DigitFit & HashFit).
assert(Where:FLOOKUP(globals st)(strlit "ws")=Some(ValWord world)).
{ destruct(block_witness_forest_at_state st world block lo(w2n si)Forest)
as(bound & kinds & live & root & W & _);exact W. }
rewrite(proj1 Own)in Where;injection Where as <-.
assert(Block:FLOOKUP(globals st)(strlit "bs")=Some(ValWord block))by exact(proj1 Forest).
rewrite Bs in Block;injection Block as <-.
exists lo,(w2n si);split;[exact Lo|split;[lia|split]].
- unfold block_witness_forest,protected_witness_forest in *;rewrite Mem,Gl;exact Forest.
- assert(Layout:registered_witness_layout start st ws lo(w2n si)).
{ split;[lia|split].
- intros ptr Named.
change(FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key))in StartKey.
change(FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord ptr))in Named.
rewrite StartKey in Named;injection Named as <-;exact KeyEnd.
- split;[exact DigitFit|split].
+ intros nib Binding;destruct(proj1(proj2(proj2 Workspaces)))as(digits & StartupDigits & _).
pose proof(NibOrder nib digits Binding StartupDigits);pose proof(DigitFit digits StartupDigits);lia.
+ split;[exact HashFit|exists tab,arr,count;exact(conj Db(conj Extent Registry))]. }
exact(registered_witness_layout_frame start st h ws lo(w2n si) Layout Dom Byte
ltac:(now rewrite Mem) (fun a _ _=>ltac:(now rewrite Mem))).
Qed.
End Qz11cc.

Module Qz11cd.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz11c8 Qz11c9 Qzc0d Qzc4a Qz8f5 Qz8ea Qz362 Qz8f4 Qz8f3 Qz8eb Qz17c Qzc53 Qz5d5 Qz31b Qz318 Qz44a Qze1 Qz81 Qz5 Qz3 Qz1 Qz159 Qz4f Qzc08 Qz173 Qz1e Qzc3f.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Import Qze2f Qzc08 Qz11cc Qz44f.

Definition initialized_witness_bounds (lo hi:N):Prop:=
w2n sponge_frontier+16<=lo /\w2n sponge_frontier+16<=hi.




Theorem initialized_header_witness_cache_return_with_registry input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists out hp ws bs item,reached Qz1e.entry_call start constructor_tail out /\
reached constructor_tail out (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at out hp /\w2n hp<=w2n heap_limit /\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache out hp ws item /\sponge_block_table out hp /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest out ws bs lo hi /\registered_witness_layout start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(Code:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(initialized_header_descriptor_binding input ctxt s0 k sys D Sys)
as(h & hdr & si & pl & arr & n & Site & Route & H & Max & Table & Si & Obj &
PlLo & PlHi & Arr & Count & Bound & Order & Room & Values).
destruct(reached_header_witness_workspace input ctxt s0 k h D Site)
as(heap & ws & bs & item & Ptr & _ & _ & Bs & Older & Workspaces & Cache & lo & hi & Low & High & Forest & Registry).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Table as(bs' & read & Block & _ & _ & Below & Fit & _).
rewrite Bs in Block;injection Block as <-.
assert(C:code h=guest_table)by exact(path_code _ _ Code _ _ Site).
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)
h (function_body guestFn_process_unchecked_system_transaction)sys)in Route.
destruct(reach_first _ _ _ _ Route)as[(Bad & _)|(q & b & Edge & Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=
Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup)as -> end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) payload_header_body
(set_locals ls(dec_clock h)) (function_body guestFn_process_unchecked_system_transaction)
sys C (proj2 header_excludes_system) Tail)as No;discriminate No.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;
destruct E as(vs & Args & Lookup & _) end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_ && _)%bool in Lookup;
[injection Lookup as PC Binds Res;subst;try clear Res|discriminate Lookup].
lazymatch goal with Run:evaluate(payload_header_body,?entry)=(Some(panSem.Return ?rv),?fin) |- _=>
set(en:=entry)in *;set(ret:=rv)in *;set(last:=fin)in *;rename Run into Main
end.
assert(At:reached Qz1e.entry_call start payload_header_body en)
by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(Arg:has_word en(strlit "si")si)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Tail)as Time;change(clock sys<=clock last)in Time.
pose proof(proj2(proj2(proj2 Forest)))as RegistryCeiling.
destruct(returning_payload_header_keeps_witness_cache input ctxt s0 k en last hdr si pl arr n ret lower hi ws bs item lo hi
D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Cache Forest
(proj1 Registry) RegistryCeiling (proj1(proj2 Registry)) Older ltac:(lia) Prior Saved Main ltac:(lia))
as(hp & Hp & Span & New & Graph & Keep).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)last)).
exists out,hp,ws,bs,item;split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[exact Hp|split;[exact(proj2 Span)|]].
split.
+ change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(payload_header_body,en)C eq_refl _ _ Main);exact Bs.
+ split;[exact Older|split;[exact Workspaces|split;[exact New|]]].
pose proof(returning_validated_header_table input ctxt s0 k en last hdr si pl arr n ret lower
D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Prior Saved Main ltac:(lia))as BlockTable.
split.
* change(sponge_block_table last hp).
exact(sponge_block_table_frame last last hdr hp BlockTable (proj1 Span)
eq_refl eq_refl (fun _ _ _=>eq_refl)).
* exists lo,hi;split;[exact(conj Low High)|split;[exact Graph|]].
assert(WsFit:w2n ws+8<=w2n hdr).
{ pose proof Cache as(_ & _ & _ & Record & _).
pose proof(Older (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Space;lia. }
destruct(evaluate_invariants _ _ _ _ Main)as(Domain & _ & Endian & _).
change(registered_witness_layout start last ws lo hi).
exact(registered_witness_layout_frame start en last ws lo hi Registry Domain Endian
(Keep ws RegistryCeiling WsFit) (fun a Low High=>Keep a Low ltac:(lia))).
Qed.
End Qz11cd.

Module Qz11ce.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz11cd Qz11c8 Qzc0d Qzc7f Qzc80 Qz1c6 Qzc76 Qzc77 Qz8f4 Qz8f3 Qz5d5 Qz3ab Qz18 Qz1e Qz81 Qze1 Qz44a Qz2ac Qze3 Qz159 Qz4f Qzc08 Qzc06 Qz670 Qzc09 Qz4a Qz184 Qzd4 Qze50 Qz23 Qz450 Qz17c Qz8eb Qz318 Qz889 Qz44f Qz5 Qz3 Qz63 Qzc75 Qzc72 Qz6ad Qzc3f.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Lemma witness_cache_word_frame {F}(s t:state 64 F)hp stop ws item:
witness_storage_cache s hp ws item ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
witness_storage_cache t stop ws item.
Proof.
intros(Ws & (D & W) & Size & Older & Ready) Grow Dom Byte Same Keep.
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header))as End.
split;[now rewrite Same|split].
- split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact W| |]].
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
pose proof Ready as(B & K & S & R).
split;[exact B|split;[exact K|split;[exact S|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes item) _ R Grow K eq_refl Dom Byte _).
intros b len a Part Cell;pose proof(instance_span s hp item b len Ready Part)as Span.
unfold contained_word in Cell;apply Keep;lia.
Qed.

Local Example constructor_hash_shape :
Qz8f4.constructor_tail=Seq Skip block_hash_allocation.
Proof. vm_compute;reflexivity. Qed.

Local Lemma constructor_route_after_skip {F}(s sys:state 64 F):
reached Qz8f4.constructor_tail s (function_body guestFn_process_unchecked_system_transaction)sys ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys.
Proof.
rewrite constructor_hash_shape.
intros Visit;destruct(reach_first _ _ _ _ Visit)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(p & u & SkipStep & _)];[discriminate Bad|inversion SkipStep].
- match goal with Run:evaluate(Skip,_)=(None,_)|-_ =>
rewrite evaluate_eqn in Run;injection Run as <-;exact Tail
end.
Qed.

Local Example hash_prefix_retains_witness_pointer:
keeps_key(strlit "ws")outside_state_init block_hash_allocation=true.
Proof. vm_compute;reflexivity. Qed.
Local Example hash_prefix_retains_block_pointer:
keeps_key(strlit "bs")after_init_name block_hash_allocation=true.
Proof. vm_compute;reflexivity. Qed.

Import Qze2f.

Theorem initialized_witness_cache_at_versioned input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists t hp ws bs item,reached Qz1e.entry_call start vvh_site t /\
reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\heap_ptr_at t hp /\w2n hp<=w2n heap_limit /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache t hp ws item /\sponge_block_table t hp /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest t ws bs lo hi /\registered_witness_layout start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(initialized_header_witness_cache_return_with_registry input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(out & hp & ws & bs & item & Ctor & Desc & H & Max & Bs & Older & Workspace & Cache & Read & lo & hi & SourceLow & Forest & Registry).
assert(At:reached Qz1e.entry_call start block_hash_allocation out).
{ rewrite constructor_hash_shape in Ctor.
eapply reached_child;[exact Ctor|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(constructor_route_after_skip out sys Desc)as Route.
destruct(system_versioned_table_frame_with_route start out sys hp lower M (declaration_base _ _ _ D)
At Route (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Read Prior Saved Cut)
as(t & Vvh & Prefix & End & Arenas & (stop & Ptr & Grow & Limit) & _ & Keep & Table).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Dom:memaddrs t=memaddrs out).
{ rewrite(proj2(path_mapped _ _ _ _ M Vvh)),(proj2(path_mapped _ _ _ _ M At));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ C
hash_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C
hash_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact Vvh|split;[exact End|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(witness_cache_word_frame out t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+ exact(sponge_block_table_frame t t hp stop Table Grow eq_refl eq_refl (fun _ _ _=>eq_refl)).
+ exists lo,hi;split;[exact SourceLow|split].
* refine(block_witness_forest_frame out t ws bs hp lo hi Forest H
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(registered_witness_layout_frame start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.


Local Example versioned_prefix_retains_witness_pointer:
keeps_key(strlit "ws")outside_state_init vvh_site=true.
Proof. vm_compute;reflexivity. Qed.
Local Example versioned_prefix_retains_block_pointer:
keeps_key(strlit "bs")after_init_name vvh_site=true.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_witness_cache_at_validation input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists t hp ws bs item,reached Qz1e.entry_call start validation_site t /\
reached validation_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\heap_ptr_at t hp /\w2n hp<=w2n heap_limit /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache t hp ws item /\sponge_block_table t hp /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest t ws bs lo hi /\registered_witness_layout start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(initialized_witness_cache_at_versioned input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(b & hp & ws & bs & item & Vvh & End & Ab & H & Max & Bs & Older & Workspace & Cache & Read & lo & hi & SourceLow & Forest & Registry).
destruct(system_validation_table_frame_with_route start b sys hp M Vvh End Ab
(ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Read)
as(t & At & Prefix & Rest & Arenas & (stop & Ptr & Grow & Limit) & _ & Keep & Table).
pose proof(path_code _ _ (proj1 M) _ _ Vvh)as C.
assert(Dom:memaddrs t=memaddrs b).
{ rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2(path_mapped _ _ _ _ M Vvh));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ C
versioned_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C
versioned_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact At|split;[exact Rest|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(witness_cache_word_frame b t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+ exact(sponge_block_table_frame t t hp stop Table Grow eq_refl eq_refl (fun _ _ _=>eq_refl)).
+ exists lo,hi;split;[exact SourceLow|split].
* refine(block_witness_forest_frame b t ws bs hp lo hi Forest H
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(registered_witness_layout_frame start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
End Qz11ce.

Module Qz11cf.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz11c2 Qz11c4 Qzc0d Qz11c1 Qz11c5 Qz1073 Qz1074 Qz673 Qz670 Qz1 Qzc08 Qz629 Qz1067 Qz64f Qz18 Qz5 Qz81 Qz2ac Qz159 Qz63 Qz54 Qz3 Qz682 Qze1 Qze3 Qz1077 Qz1076 Qze96 Qzc06 Qz189 Qze97.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz5f7 Qz5d5 Qz8b8 Qz1e.
Theorem cache_reader_frames_at_decoder {F}(cache:state 64 F)ws tab regions:
mapped cache ->sourceBase<=w2n ws ->
(forall en,reached cache_body cache (function_body guestFn_decode_witness_to_mpt) en ->guest_arenas en) ->
returning_frame_calls cache_body cache
(fun s=>separated_witness_cache s ws tab regions) witness_cache_read_call.
Proof.
intros M Low Arenas f vs p ls rt Call Lookup en fin rv At Run Keep.
unfold witness_cache_read_call in Call;apply Bool.orb_true_iff in Call as[Eq|Eq];
apply bool_decide_spec in Eq;subst f.
- lookup_merge_table_body Lookup (function_body guestFn_htab_get).
rewrite(get_return_frame en fin rv (path_code _ _ (proj1 M) _ _ At) Run);exact Keep.
- lookup_merge_table_body Lookup (function_body guestFn_decode_witness_to_mpt).
destruct Keep as(hp & item & H & Address & Own & Apart).
destruct(Arenas _ At)as(h & fp & sp & P & O).
change(heap_ptr_at en hp)in H;unfold heap_ptr_at in H;rewrite(proj1 P)in H;injection H as <-.
destruct(decoder_retains_witness_cache en fin h fp sp ws item rv (path_mapped _ _ _ _ M At)
P O Low Own Run)as(stop & Ptr & Grow & Cache).
exists stop,item;exact(conj Ptr(conj Address(conj Cache Apart))).
Qed.

Theorem initialized_decoder_cache_sites {F}(start suffix:state 64 F)regions lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start after_storage_mark suffix ->lower<=clock(snd(evaluate(after_storage_mark,suffix))) ->
mapped suffix ->
(forall cache,reached after_storage_mark suffix cache_body cache ->
exists ws tab,sourceBase<=w2n ws /\separated_witness_cache cache ws tab regions) ->
storage_cache_sites suffix regions.
Proof.
intros Map Base U P Seen Time M Layout;apply(reached_cache_layout_supplies_storage_sites suffix regions(proj1 M)).
intros cache At;destruct(Layout cache At)as(ws & tab & Low & Ready).
pose proof(path_mapped _ _ _ _ M At)as Mc.
exists ws,tab;split;[exact Ready|].
intros en Path;apply(witness_cache_frame_before_setter cache en
(fun s=>separated_witness_cache s ws tab regions)(proj1 Mc));[|exact Ready|exact Path].
apply(cache_reader_frames_at_decoder cache ws tab regions Mc Low).
intros u Site;pose proof(reached_trans _ _ _ _ _ _ At Site)as Inner.
apply(consumer_arenas start u (function_body guestFn_decode_witness_to_mpt) lower Map Base U P eq_refl(reached_trans _ _ _ _ _ _ Seen Inner)).
pose proof(reached_return_time _ _ _ _ Inner)as Bound;pose proof(evaluate_clock (function_body guestFn_decode_witness_to_mpt) u)as ClockBound.
destruct(evaluate(function_body guestFn_decode_witness_to_mpt,u))as[res fin]eqn:R;specialize(ClockBound res fin eq_refl);exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ Bound ClockBound)).
Qed.
End Qz11cf.

Module Qz11d0.
Import Qz11cf.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import Qzd5d Qzdf6 Qzd65 Qz670 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5.
Import Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff.
Import Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876.
Import Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f.
Import Qz31e Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184.
Import Qz64a Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f.
Import Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe.
Import Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c.
Import Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55.
Import Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac.
Import Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3.
Import Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57.
Import Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7.
Import Qzd5a Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qzd5e.
Import Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2 Qz197.
Import Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzd66 Qze99 Qze97 Qz1055 Qzeed Qzebc.
Import Qzef0 Qz1056 Qz1078 Qz1077 Qz1076 Qz1067 Qzcdb Qz630 Qz1079 Qzf83 Qz107d.
Import Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075 Qzfe2 Qz64f Qz629 Qz649 Qzefe.
Import Qz0 Qzef Qz378 Qz632 Qz3de Qzcfc Qz40 Qz56 Qz42 Qz2ef Qz50.
Import Qz154 Qz384 Qz74 Qz150 Qz51 Qz1c7 Qz62f Qz62d Qz631 Qz645.
Import Qz646 Qz640 Qz5ae Qz158 Qz189 Qz16b Qz647 Qz648 Qz50e Qz607 Qz5af Qz54b.
Import Qz64b Qz64c Qz334 Qz5b9 Qz64d Qz515 Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz672 Qz66f Qz673 Qz153 Qz674 Qz14e Qz521 Qz151 Qz527.
Import Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qz675 Qz8bf Qz690 Qz66e Qz671 Qz8c0.
Import Qz693 Qzcb4 Qz385.
Import Qz5ba Qz4d Qz9f Qzcb5 Qzcb6 Qz6a3 Qz5ac Qz102e Qz103a Qz10bf Qz107e.
Import Qz10e1 Qze96 Qze98 Qz10ee Qz1154 Qze7 Qz156 Qz88a Qz9d Qz64 Qz103d Qzf0.
Import Qz73 Qz1c Qz103e Qz14b Qz26 Qz1045 Qz1046 Qz1d0 Qz710 Qz1044 Qz679 Qz1048.
Import Qzbfc Qz1049 Qza1 Qz17b Qze8d Qz104a Qz471 Qz104b Qz1051 Qz488 Qz107a.
Import Qz1052 Qz10e6 Qz31f Qz10d0 Qz1152 Qz651 Qz1153 Qz10e7 Qz107f Qz107b Qz682 Qzdc9.
Import Qz1080 Qzcd8 Qzed5 Qzeef Qz87 Qz4e Qz76 Qz335 Qz88 Qz11c.
Import Qz7b Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz175 Qzd0 Qzdf Qz393 Qz35d Qz364 Qz65 Qz2 Qz394.
Import Qzde Qz395 Qz396 Qz82 Qz1c5 Qz398 Qz38b Qz30a Qz68 Qzc3 Qz399.
Import Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f Qz3a0 Qz3a1 Qz3a2 Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f.
Import Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449 Qz411 Qz440 Qz44e Qz41a.
Import Qz44d Qz44b Qz2f0 Qz2f1 Qz332 Qz454 Qz5f9 Qz17a Qz31a Qz31c Qz31d Qz602.
Import Qz3ae Qz5bd Qz5be Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz41 Qz5e Qz16 Qz10.
Import Qzd1 Qz95a Qzfd Qz103f Qz1040 Qz1041 Qzfe9 Qz10f4 Qz105e Qz10f5 Qzfe7 Qz10f6.
Import Qz10f7 Qz10f8 Qz10fb Qz10fc Qz10ff Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz47 Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69.
Import Qz9a Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz64e Qz650 Qz655 Qz67a Qz656.
Import Qz67b Qz657 Qz67c Qz67d Qz14a Qz67e Qz627 Qz56f Qz67f Qz152 Qz591.
Import Qz680 Qz681 Qz63e Qz873 Qz5b2 Qz5b6 Qz5b0 Qz15a Qz8d5 Qz8d6 Qz3ba.
Import Qz8cc Qz8d8 Qz3b7 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04.
Import Qzc05 Qz61c Qzed2 Qz10e4 Qz11bd Qz157 Qz169 Qz167 Qz80 Qz12f Qz16a.
Import Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz187 Qz188 Qz500 Qz501.
Import Qz166 Qz509 Qz507 Qz165 Qz50d Qz50c Qz164 Qz514 Qz163 Qz51c Qz505.
Import Qze9d Qze94 Qze95 Qze9e Qze9f Qz582 Qzea2 Qzdf2 Qzd84 Qz52c Qz54d.
Import Qzea3 Qzea4 Qzea5 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qzee1 Qzee4 Qzee9 Qzec2.
Import Qzed4 Qzcd5 Qze9c Qzef9 Qzefd Qzefa Qz8c2 Qz8c4.
Import Qz19 Qz14c Qzf4 Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520.
Import Qz6e7 Qz6ee Qz6ed Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3.
Import Qz51d Qz6f2 Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866.
Import Qz6f4 Qzd83 Qzd85 Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qz577 Qz572.
Import Qzea9 Qzeab Qzeac Qzd9b Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1.
Import Qzebb Qzfda Qz5f7 Qz323 Qz2e0 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae.
Import Qz104f Qz1050 Qz11be Qz11c0 Qz11c2 Qz11c4 Qzc0d Qz11c1 Qz11c5 Qz884 Qz6a2.
Import Qz2da Qz2dc Qz2dd Qz2de Qz2f3 Qz313 Qz314 Qz315 Qz35 Qz324 Qz325 Qz11cd.
Import Qz11c8 Qzc76 Qze50 Qz889 Qzc72 Qzc3f Qze2f Qz11ce.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

Local Lemma cache_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.

(* The cells the witness storage cache depends on: the ws record and the cache table segments. *)
Definition cache_cells(ws:word 64)item(b:word 64)n:=(b=ws /\n=40) \/instance_segments item b n.

Lemma witness_cache_segment_frame {F}(s t:state 64 F)hp stop ws item:
witness_storage_cache s hp ws item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall b n a,cache_cells ws item b n ->contained_word b n a ->memory t a=memory s a) ->
witness_storage_cache t stop ws item.
Proof.
intros(Ws & (D & W) & Size & Older & (L & Wd & Wide & C))Grow Dom Be G Keep.
split;[rewrite G;exact Ws|split;[split|split;[exact Size|split;[exact Older|]]]].
- rewrite Dom;exact D.
- unfold gas_cell in *;rewrite(Keep ws 40);[exact W|left;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(table_address item));lia);lia.
- split;[exact L|split;[exact Wd|split;[exact Wide|]]].
exact(table_contents_frame s t hp stop _ _ _(table_lanes item)_ C Grow Wd eq_refl Dom Be(fun b n a Seg Cell=>Keep b n a(or_intror Seg)Cell)).
Qed.
Lemma witness_cache_frame_eq {F}(s t:state 64 F)hp ws item:
state_frame t=state_frame s ->witness_storage_cache s hp ws item ->witness_storage_cache t hp ws item.
Proof.
intros Fr Cache;apply(witness_cache_segment_frame s t hp hp ws item Cache(N.le_refl _)).
- change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Fr;reflexivity.
- change(be(state_frame t)=be(state_frame s));rewrite Fr;reflexivity.
- change(FLOOKUP(globals(state_frame t))(strlit "ws")=FLOOKUP(globals(state_frame s))(strlit "ws"));rewrite Fr;reflexivity.
- intros b n a _ _;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Fr;reflexivity.
Qed.

(* get_pre_tx_storage keeps a protected region set P, with the storage cache sites for P derived
   from the cache layout at the reader entry: the witness storage cache instance is apart from P
   and from the block read table, and reaches each ws_storage_trie entry unchanged. *)






Section Cached.
Context {F:Type}(initial:state 64 F)(en:state 64 F)(h0 buf addr hp bs bo out ws:word 64)(r ix item:table_instance)(owns:word 64->N->Prop)(lower:N).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call initial index_body en.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->segment_apart b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Apart:forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64.
Hypothesis CacheBuf:forall b n,cache_cells ws item b n ->segment_apart b n buf 64.
Hypothesis Al:aligned 3 hp.
Hypothesis Range:w2n h0<=w2n hp<=w2n heap_limit.
Hypothesis Width:table_bytes ix=60.
Hypothesis Sep:apart_from(with_builder_buffer owns buf)ix.
Hypothesis Getter:forall getter(mid:state 64 F)val,reached index_body en get_body getter ->
in_index hp bs bo out r getter ->has_word getter(strlit "addr")addr ->
FLOOKUP(globals getter)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready getter hp ix ->
witness_storage_cache getter hp ws item ->
evaluate(get_body,getter)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
index_live_at h0 buf owns mid /\owns_kept owns getter mid.
























End Cached.

(* storage_index_system_live with the reader_protected cache-site premise replaced by its
   provenance: the witness storage cache instance at the idx_start_storage entry is apart from
   the protected regions, the read table and the key buffer, and the instance reaches each
   ws_storage_trie entry unchanged. *)
End Qz11d0.

Module Qz11d1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz1093 Qz1094 Qz628 Qz656 Qz3b8 Qz657 Qz10da Qz658 Qz14b Qz54 Qz318 Qz5 Qz3 Qze1 Qz81 Qze3 Qz1e.

Definition storage_item_seq :=
match storage_scan_body with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition storage_item_if :=
match storage_item_seq with Seq p _=>p|_=>Skip end.
Definition storage_item_index :=
match storage_item_if with If _ p _=>p|_=>Skip end.
Definition storage_item_advance :=
match storage_item_seq with Seq _ q=>q|_=>Skip end.
Definition storage_item_guard : exp 64 :=
Cmp NotEqual (RField 0(Var Local(strlit "e"))) (Const(n2w 0)).
Definition storage_item_args : list(exp 64) :=
[Var Local(strlit "inner");Var Local(strlit "j")].
Definition storage_index_marker (p:prog 64):=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "idx_start_storage")|_=>false end.
Definition storage_item_index_route := [binding_tail;seq_first;conditional_yes].

Example storage_item_index_checked :
unique_route storage_item_index_route storage_index_marker storage_scan_body storage_item_index /\
scope_route storage_item_index_route storage_index_marker builder_incorporation_call.
Proof. vm_compute;repeat split;reflexivity. Qed.




Lemma storage_item_scan_shape :
storage_scan_body=DecCall(strlit "e")(Comb[One;One;One])(strlit "htab_item")
storage_item_args storage_item_seq.
Proof. reflexivity. Qed.

Lemma storage_item_seq_shape : storage_item_seq=Seq storage_item_if storage_item_advance.
Proof. reflexivity. Qed.

Lemma storage_item_if_shape : storage_item_if=If storage_item_guard storage_item_index Skip.
Proof. reflexivity. Qed.

Local Abbreviation item_body:=(function_body guestFn_htab_item).
Local Opaque guest_table guestAst.

Theorem scoped_storage_index_from_item {F} scope(initial b caller:state 64 F):
scope_route storage_item_index_route storage_index_marker scope ->
code initial=guest_table ->reached Qz1e.entry_call initial scope b ->
reached scope b storage_item_index caller ->
exists x en finish slot value,
reached scope b storage_scan_body x /\
(exists ls rt,Qz81.entry_call x(strlit "htab_item")storage_item_args item_body ls rt /\
en=set_locals ls(dec_clock x)) /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);slot;value])),finish) /\
eval caller(RField 1(Var Local(strlit "e")))=Some slot /\
eval caller(RField 2(Var Local(strlit "e")))=Some value /\
state_frame caller=state_frame x /\
(forall k,k<>strlit "e" ->FLOOKUP(locals caller)k=FLOOKUP(locals x)k).
Proof.
intros Scope Code Root Site.
pose proof(path_code _ _ Code _ _ Root)as C.
pose proof(proj1 storage_item_index_checked)as Route.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ Route Scope Code Root Site)
as(x & At & p1 & y1 & A1 & B1 & p2 & y2 & A2 & B2 & p3 & y3 & A3 & B3 & Id & End).
change(Some storage_item_seq=Some p1)in A1;injection A1 as <-.
change(Some storage_item_if=Some p2)in A2;injection A2 as <-.
change(Some storage_item_index=Some p3)in A3;injection A3 as <-;subst y3.
rewrite storage_item_if_shape in B3;inversion B3;subst.
rewrite storage_item_seq_shape in B2;inversion B2;subst.
rewrite storage_item_scan_shape in B1;inversion B1;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>
destruct H as(vs & Args & Look & Tick);unfold lookup_code in Look;
rewrite(path_code _ _ C _ _ At),item_decl in Look;
destruct(_ && _)%bool in Look;discriminate Look end.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof H as Call;destruct H as(vs & Args & Look & Tick);
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ At),item_decl in Look;
destruct(_ && _)%bool in Look;[injection Look as DeclBody Binds ReturnShape;subst body|discriminate Look] end.
match goal with Exec:evaluate(?p,?entry)=(Some(panSem.Return ?result),?z) |- _=>
pose proof Exec as Evaluated
end.
assert(Cx:code(set_locals ls(dec_clock x))=guest_table)by exact(path_code _ _ C _ _ At).
pose proof(pure_frame item_body eq_refl _ _ _ Cx Evaluated)as Frame.
destruct(item_result_fields _ _ _ Evaluated)as[Empty|(slot & value & Nonempty)].
+ lazymatch type of Empty with ?result=empty_item=>subst result end.
lazymatch goal with Test:eval _ storage_item_guard=Some(ValWord ?w) |- _=>
cbn[storage_item_guard eval set_var set_locals locals empty_item]in Test;
rewrite FLOOKUP_UPDATE in Test;
change(Some(ValWord(n2w 0))=Some(ValWord w))in Test;injection Test as <-
end.
lazymatch goal with Branch:(if _ then storage_item_index else Skip)=storage_item_index |- _=>
change(Skip=storage_item_index)in Branch;vm_compute in Branch;discriminate Branch
end.
+ lazymatch type of Nonempty with ?result=_=>subst result end.
exists x,(set_locals ls(dec_clock x)),u,slot,value.
split;[exact At|split;[exists ls;eexists;split;[exact Call|reflexivity]|]].
split;[eassumption|split;[|split]].
* cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* split;[exact Frame|].
intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _);congruence.
Qed.
End Qz11d1.

Module Qz11d2.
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
Import Qz11d1 Qz1094 Qz628 Qz327 Qz3b7 Qz32a Qz31f Qz318 Qz31e Qz54 Qzef Qz1 Qz1e Qz18 Qz5 Qz3 Qze1 Qz81 Qze3.

Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Definition storage_index_head(p:prog 64):=
match p with
|Dec k _ _ (Seq _ (Seq _ (Seq _ (DecCall _ _ f (Var Global tab::_) _))))=>
bool_decide(k=strlit "kb" /\f=strlit "htab_get" /\tab=strlit "bal_idx_stor")
|_=>false end.

Example storage_index_caller_checked:
origins_checked storage_index_head no_origin (message_named(strlit "idx_start_storage")) /\
excludes_site(disallowed_parent storage_index_head no_origin)(fun _=>true)storage_outer_tail=true /\
storage_index_head storage_outer_tail=false /\storage_index_head index_body=true /\
route_sites(strlit "idx_start_storage")=[storage_item_index] /\
FLOOKUP guest_table(strlit "idx_start_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(index_body,Comb[One;One;One;One])).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.
Theorem storage_index_caller {F}(initial s en:state 64 F):
code initial=guest_table ->reached Qz1e.entry_call initial storage_outer_tail s ->
reached storage_outer_tail s index_body en ->
exists caller addr key,
reached storage_outer_tail s storage_item_index caller /\
eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\
eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord key) /\
has_word en(strlit "addr")addr /\has_word en(strlit "key")key /\state_frame en=state_frame caller.
Proof.
intros Code Root At.
destruct storage_index_caller_checked as((Decl & Parents) & Allowed & Off & Mark & Only & Fn).
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(reached_incoming _ _ _ Decl Parents storage_outer_tail s en index_body C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "idx_start_storage")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ Code (reached_trans _ _ _ _ _ _ Root Site) IsCall)as Member.
change(List.In site(route_sites(strlit "idx_start_storage")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "idx_start_storage"=strlit "idx_start_storage" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"))]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel;subst;match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[addr ->]end.
match goal with H:snd (_,One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[key ->]end.
exists caller,addr,key;exact(conj Site(conj Addr(conj Key(conj eq_refl(conj eq_refl eq_refl))))).
Qed.
End Qz11d2.

Module Qz11d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz1094 Qz1093 Qz628 Qz656 Qz3b8 Qz657 Qz10da Qz658 Qz14b Qz54 Qz318 Qz5 Qz3 Qze1 Qz81 Qze3 Qz1e Qz18.

Definition storage_outer_item_seq :=
match storage_outer_body with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition storage_outer_item_if :=
match storage_outer_item_seq with Seq p _=>p|_=>Skip end.
Definition storage_outer_item_inner :=
match storage_outer_item_if with If _ p _=>p|_=>Skip end.
Definition storage_outer_advance :=
match storage_outer_item_seq with Seq _ q=>q|_=>Skip end.
Definition storage_outer_item_guard : exp 64 :=
Cmp NotEqual (RField 0(Var Local(strlit "s2"))) (Const(n2w 0)).
Definition storage_outer_item_args : list(exp 64) :=
[Var Local(strlit "outer");Var Local(strlit "i")].
Definition storage_inner_marker (p:prog 64):=
match p with Dec k _ _ _=>bool_decide(k=strlit "icap")|_=>false end.
Definition storage_outer_inner_route := [binding_tail;seq_first;conditional_yes;declaration_tail].

Example storage_outer_inner_checked :
unique_route storage_outer_inner_route storage_inner_marker storage_outer_body builder_storage_scan /\
scope_route storage_outer_inner_route storage_inner_marker builder_incorporation_call.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example storage_outer_scan_scope:
scope_route storage_outer_inner_route storage_inner_marker storage_outer_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma storage_outer_body_shape :
storage_outer_body=DecCall(strlit "s2")(Comb[One;One;One])(strlit "htab_item")
storage_outer_item_args storage_outer_item_seq.
Proof. reflexivity. Qed.

Lemma storage_outer_item_seq_shape :
storage_outer_item_seq=Seq storage_outer_item_if storage_outer_advance.
Proof. reflexivity. Qed.

Lemma storage_outer_item_if_shape :
storage_outer_item_if=If storage_outer_item_guard storage_outer_item_inner Skip.
Proof. reflexivity. Qed.

Lemma storage_outer_item_inner_shape :
storage_outer_item_inner=Dec(strlit "inner")One(RField 2(Var Local(strlit "s2")))builder_storage_scan.
Proof. reflexivity. Qed.

Local Abbreviation item_body:=(function_body guestFn_htab_item).
Local Opaque guest_table guestAst.

Theorem scoped_storage_inner_table_from_outer {F} scope(initial b scan:state 64 F):
scope_route storage_outer_inner_route storage_inner_marker scope ->
code initial=guest_table ->reached Qz1e.entry_call initial scope b ->
reached scope b builder_storage_scan scan ->
exists x en finish addr inner,
reached scope b storage_outer_body x /\
(exists ls rt,Qz81.entry_call x(strlit "htab_item")storage_outer_item_args item_body ls rt /\
en=set_locals ls(dec_clock x)) /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);addr;inner])),finish) /\
eval scan(RField 1(Var Local(strlit "s2")))=Some addr /\
FLOOKUP(locals scan)(strlit "inner")=Some inner /\
state_frame scan=state_frame x.
Proof.
intros Scope Code Root Site.
pose proof(path_code _ _ Code _ _ Root)as C.
pose proof(proj1 storage_outer_inner_checked)as Route.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ Route Scope Code Root Site)
as(x & At & p1 & y1 & A1 & B1 & p2 & y2 & A2 & B2 & p3 & y3 & A3 & B3
& p4 & y4 & A4 & B4 & Id & End).
change(Some storage_outer_item_seq=Some p1)in A1;injection A1 as <-.
change(Some storage_outer_item_if=Some p2)in A2;injection A2 as <-.
change(Some storage_outer_item_inner=Some p3)in A3;injection A3 as <-.
change(Some builder_storage_scan=Some p4)in A4;injection A4 as <-;subst y4.
rewrite storage_outer_item_inner_shape in B4;inversion B4;subst.
rewrite storage_outer_item_if_shape in B3;inversion B3;subst.
rewrite storage_outer_item_seq_shape in B2;inversion B2;subst.
rewrite storage_outer_body_shape in B1;inversion B1;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>
destruct H as(vs & Args & Look & Tick);unfold lookup_code in Look;
rewrite(path_code _ _ C _ _ At),item_decl in Look;
destruct(_ && _)%bool in Look;discriminate Look end.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof H as Call;destruct H as(vs & Args & Look & Tick);
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ At),item_decl in Look;
destruct(_ && _)%bool in Look;[injection Look as DeclBody Binds ReturnShape;subst body|discriminate Look] end.
match goal with Exec:evaluate(?p,?entry)=(Some(panSem.Return ?result),?z) |- _=>
pose proof Exec as Evaluated
end.
assert(Cx:code(set_locals ls(dec_clock x))=guest_table)by exact(path_code _ _ C _ _ At).
pose proof(pure_frame item_body eq_refl _ _ _ Cx Evaluated)as Frame.
destruct(item_result_fields _ _ _ Evaluated)as[Empty|(addr & inner & Nonempty)].
+ lazymatch type of Empty with ?result=empty_item=>subst result end.
lazymatch goal with Test:eval _ storage_outer_item_guard=Some(ValWord ?w) |- _=>
cbn[storage_outer_item_guard eval set_var set_locals locals empty_item]in Test;
rewrite FLOOKUP_UPDATE in Test;
change(Some(ValWord(n2w 0))=Some(ValWord w))in Test;injection Test as <-
end.
lazymatch goal with Branch:(if _ then storage_outer_item_inner else Skip)=storage_outer_item_inner |- _=>
change(Skip=storage_outer_item_inner)in Branch;rewrite storage_outer_item_inner_shape in Branch;discriminate Branch
end.
+ lazymatch type of Nonempty with ?result=_=>subst result end.
match goal with Field:eval _ (RField 2(Var Local(strlit "s2")))=Some ?v |- _=>
cbn[eval set_var set_locals locals]in Field;rewrite FLOOKUP_UPDATE in Field;injection Field as <-
end.
exists x,(set_locals ls(dec_clock x)),u,addr,inner.
split;[exact At|split;[exists ls;eexists;split;[exact Call|reflexivity]|]].
split;[eassumption|split;[|split]].
* cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
* cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* exact Frame.
Qed.
End Qz11d3.

Module Qz11d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz11d1 Qz11d3 Qz1094 Qz1093 Qz10dd Qz651 Qz1187 Qz32a Qz318 Qz1 Qz1e Qz18 Qz5 Qz3 Qze1 Qz81 Qze3.

Definition storage_inner_item_marker(p:prog 64):=
match p with
|DecCall _ _ f [Var Local k;_] _=>bool_decide(f=strlit "htab_item" /\k=strlit "inner")
|_=>false end.

Example storage_inner_bindings_checked:
forallb(excluded_entry storage_inner_item_marker builder_children)(functions guestAst)=true /\
forallb(excluded_entry storage_index_marker builder_children)(functions guestAst)=true /\
excludes_before_gate storage_inner_marker storage_inner_item_marker builder_children storage_outer_tail=true /\
excludes_before_gate storage_inner_marker storage_index_marker builder_children storage_outer_tail=true /\
local_path_check(strlit "inner")builder_children builder_storage_scan=true /\
local_path_check(strlit "s2")builder_children builder_storage_scan=true /\
guest_sites storage_inner_marker Qz1e.entry_call=[builder_storage_scan] /\
storage_inner_item_marker storage_scan_body=true /\storage_index_marker storage_item_index=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma initialized_storage_inner_site {F}(initial s:state 64 F)p:
code initial=guest_table ->reached Qz1e.entry_call initial p s ->
storage_inner_marker p=true ->p=builder_storage_scan.
Proof.
intros Code At Mark.
pose proof(reached_selected storage_inner_marker Qz1e.entry_call initial s p Code At Mark)as Member.
destruct storage_inner_bindings_checked as(_ & _ & _ & _ & _ & _ & Sites & _).
rewrite Sites in Member;destruct Member as[<-|[]];reflexivity.
Qed.
End Qz11d4.

Module Qz11d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz11d3 Qz1094 Qz1096 Qz1032 Qz184 Qz10dd Qz651 Qz318 Qz44a Qz1 Qz5 Qz3 Qze1 Qz81 Qze3.

Definition storage_outer_binding_marker(p:prog 64):=
match p with
|DecCall _ _ f [Var Local k;_] _=>bool_decide(f=strlit "htab_item" /\k=strlit "outer")
|_=>false end.

Example storage_outer_binding_checked:
forallb(excluded_entry storage_outer_binding_marker builder_children)(functions guestAst)=true /\
local_path_check(strlit "outer")builder_children prep_storage_scan=true /\
storage_outer_binding_marker storage_outer_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem captured_storage_outer_table {F}(s x:state 64 F)tx tab:
code s=guest_table ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
leaf_table_slot s tx 32 tab ->
reached storage_outer_tail s storage_outer_body x ->has_word x(strlit "outer")tab.
Proof.
intros Code Ts Slot At.
rewrite storage_tail_shape in At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(p & u & Edge & Rest)].
- assert(Ne:Dec(strlit "outer")One outer_table_arg prep_storage_scan<>storage_outer_body)
by(rewrite storage_outer_body_shape;discriminate).
congruence.
- inversion Edge;subst.
match goal with Read:eval s outer_table_arg=Some ?v |- _=>
change(eval s(field_load "ts" 32)=Some v)in Read;
rewrite(field_load_value s "ts" tx 32 tab Ts Slot)in Read;injection Read as <-
end.
destruct storage_outer_binding_checked as(Closed & Path & Mark).
unfold has_word.
rewrite(checked_local_at_site _ _ _ _ (set_var(strlit "outer")(ValWord tab)s) Closed Code Path _ _ Rest Mark).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz11d5.

Module Qz11d6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz658 Qz184 Qz153 Qz14a Qz152 Qz14e Qz150 Qz1 Qz4d Qz159 Qz3 Qzc08 Qzc06 Qz5ae Qz582 Qz527 Qz5a4 Qz189.
Open Scope N_scope.
Local Opaque evaluate.

Definition item_value_address : exp 64 :=
Op Add [table_arg 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)].

Lemma item_tail_reads_node_value {F}(s t:state 64 F) tab ord index leaf nodes ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
leaf_table_slot s tab 48 ord ->memory s(order_slot ord index)=Word leaf ->
leaf_table_slot s tab 40 nodes ->
evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t) ->
exists key,ret=panSem.RStruct [ValWord(n2w 1);key;Val(memory s(node_field_word nodes leaf(n2w 8)))].
Proof.
intros T I O Cell (Domain & Ptr) Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vl & u & Read & First & ->).
change(eval s(panLang.Load One item_leaf_address)=Some vl)in Read.
pose proof(item_ordinal_read _ _ _ _ _ T I O Cell vl Read)as ->.
set(a:=set_var(strlit "leaf")(ValWord leaf)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ First)as(stride & u2 & _ & Second & ->).
set(b:=set_var(strlit "stride")stride a)in *.
destruct(returned_decl _ _ _ _ _ _ _ Second)as(key & u3 & _ & Third & ->).
set(c:=set_var(strlit "keyp")key b)in *.
destruct(returned_decl _ _ _ _ _ _ _ Third)as(v & u4 & ReadValue & Return & ->).
assert(Tc:has_word c(strlit "t")tab)
by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|exact T]]]).
assert(Lc:has_word c(strlit "leaf")leaf)
by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(Address:eval c item_value_address=Some(ValWord(node_field_word nodes leaf(n2w 8)))).
{ unfold item_value_address;cbn[eval extra.OPT_MMAP].
rewrite(header_read_at c tab 40 nodes Tc Domain Ptr),Lc.
unfold node_field_word.
change(Some(ValWord(nodes+(leaf*n2w 32+(n2w 8+n2w 0)))%w)=
Some(ValWord(nodes+(leaf*n2w 32+n2w 8))%w)).
now rewrite(proj1 WORD_ADD_0). }
change(eval c(panLang.Load One item_value_address)=Some v)in ReadValue.
cbn[eval]in ReadValue;rewrite Address in ReadValue.
change(mem_load One(node_field_word nodes leaf(n2w 8))(memaddrs s)(memory s)(structs s)=Some v)
in ReadValue.
cbn[mem_load mem_load_f]in ReadValue.
destruct(classical_dec _)in ReadValue;[injection ReadValue as <-|discriminate ReadValue].
rewrite evaluate_eqn in Return;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in Return.
unfold c in Return;cbn[set_var set_locals locals]in Return;rewrite !FLOOKUP_UPDATE in Return.
cbn in Return;destruct(_<=?_)in Return;[injection Return as <- _|discriminate Return].
exists key;reflexivity.
Qed.

Theorem storage_item_returns_live_row {F}(s t:state 64 F) tab count keys stride ord index leaf nodes ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
leaf_table_slot s tab 24 count ->leaf_table_slot s tab 32 keys ->
leaf_table_slot s tab 8 stride ->leaf_table_slot s tab 48 ord ->
memory s(order_slot ord index)=Word leaf ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/
(w2n index<w2n count /\ret=panSem.RStruct [ValWord(n2w 1);ValWord(keys+leaf*stride)%w;
Val(memory s(node_field_word nodes leaf(n2w 8)))]).
Proof.
intros T I Count Keys Stride Order Cell Nodes Run.
destruct(item_return_cases _ _ _ _ _ _ T I Count Run)as[Empty|(Index & Tail)];[now left|right].
destruct(item_tail_key _ _ _ _ _ _ _ _ _ T I Keys Stride Order Cell Tail)as(value & Key).
destruct(item_tail_reads_node_value _ _ _ _ _ _ _ _ T I Order Cell Nodes Tail)as(key & Value).
split;[exact Index|rewrite Key in Value;injection Value as <- ->;exact Key].
Qed.
End Qz11d6.

Module Qz11d7.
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

Lemma storage_item_local_parameters {F}(x:state 64 F) table_name index_name ls rt:
code x=guest_table ->
Qz81.entry_call x(strlit "htab_item")
[Var Local table_name;Var Local index_name](function_body guestFn_htab_item)ls rt ->
exists tab i,has_word x table_name tab /\
FLOOKUP ls(strlit "t")=Some(ValWord tab) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros Code (vals & Args & Look & Clock);cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)table_name)as[a|]eqn:Base in Args;[|discriminate Args].
destruct(FLOOKUP(locals x)index_name)as[v|]eqn:Idx in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite Code,item_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[|discriminate Look].
injection Look as <- <-;apply Bool.andb_true_iff in Shape as(_ & Scan);apply bool_decide_spec in Scan.
inversion Scan;subst;match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[tab ->]end.
match goal with H:snd (_,One)=shape_of v |- _=>destruct(shaped_one v(eq_sym H))as(i & ->)end.
exists tab,i;split;[exact Base|split;reflexivity].
Qed.

Lemma storage_item_call_words {F}(x:state 64 F) table_name index_name ls rt tab:
code x=guest_table ->has_word x table_name tab ->
Qz81.entry_call x(strlit "htab_item")
[Var Local table_name;Var Local index_name](function_body guestFn_htab_item)ls rt ->
exists i,FLOOKUP ls(strlit "t")=Some(ValWord tab) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros Code Tab Call.
destruct(storage_item_local_parameters x table_name index_name ls rt Code Call)as(ptr & i & Ptr & Arg & Ord).
unfold has_word in Tab,Ptr;rewrite Tab in Ptr;injection Ptr as <-.
exists i;exact(conj Arg Ord).
Qed.
End Qz11d7.

Module Qz11d8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz11d2 Qz11d1 Qz11d3 Qz11d4 Qz11d5 Qz11d7 Qz11d6 Qz1094 Qz1093 Qzc08 Qzc06 Qz184 Qz153 Qz14e Qz673 Qz54 Qz1 Qz1e Qz18 Qz5 Qz3 Qze1 Qz81 Qze3.
Open Scope N_scope.




Definition storage_row_selected {F}(s:state 64 F) outer ptr : Prop :=
let r:=table_arrays_at outer in
exists count index leaf,
leaf_table_slot s(table_address outer)24 count /\w2n index<w2n count /\
memory s(order_slot(array_order r)index)=Word leaf /\
memory s(node_field_word(array_nodes r)leaf(n2w 8))=Word ptr.
End Qz11d8.

Module Qz11d9.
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
Import Qz11d1 Qz1094 Qz628 Qz327 Qz3b7 Qz32a Qz31f Qz318 Qz31e Qz54 Qzef Qz1 Qz1e Qz18 Qz5 Qz3 Qze1 Qz81 Qze3.

Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Qz11d2 Qz11d1 Qz108d Qz656 Qz3b8 Qz1093.

Definition add_site:prog 64:=match storage_item_index with
|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(If _ a _)))=>a|_=>Skip end.
Definition add_body:=function_body guestFn_add_storage_write.
Example add_site_checked:
origins_checked storage_write_entry no_origin(message_named(strlit "add_storage_write")) /\
excludes_site(disallowed_parent storage_write_entry no_origin)(fun _=>true)storage_outer_tail=true /\
storage_write_entry storage_outer_tail=false /\storage_write_entry add_body=true /\
route_sites(strlit "add_storage_write")=[add_site] /\
FLOOKUP guest_table(strlit "add_storage_write")=
Some([(strlit "addr",One);(strlit "slot",One);(strlit "idx",One);(strlit "new_value",Comb[One;One;One;One])],(add_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.
Theorem scoped_add_entry_caller {F} scope(initial s en:state 64 F):
excludes_site(disallowed_parent storage_write_entry no_origin)(fun _=>true)scope=true ->storage_write_entry scope=false ->
code initial=guest_table ->reached Qz1e.entry_call initial scope s ->
reached scope s add_body en ->
exists caller addr slot idx nv,
reached scope s add_site caller /\
eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\
eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord slot) /\
has_word en(strlit "addr")addr /\has_word en(strlit "slot")slot /\FLOOKUP(locals en)(strlit "idx")=Some(ValWord idx) /\
FLOOKUP(locals en)(strlit "new_value")=Some nv /\shape_of nv=Comb[One;One;One;One] /\state_frame en=state_frame caller.
Proof.
intros Allowed Off Code Root At.
destruct add_site_checked as((Decl & Parents) & _ & _ & Mark & Only & Fn).
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(reached_incoming _ _ _ Decl Parents scope s en add_body C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "add_storage_write")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ Code (reached_trans _ _ _ _ _ _ Root Site) IsCall)as Member.
change(List.In site(route_sites(strlit "add_storage_write")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "add_storage_write"=strlit "add_storage_write" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx");Var Local(strlit "post_v")]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "post_v")))as[pv|]eqn:Pv in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel;subst.
repeat match goal with H:list.LIST_REL _(_::_)(_::_)|- _=>inversion H;subst;clear H end.
match goal with H:snd (strlit "addr",One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[addr ->]end.
match goal with H:snd (strlit "slot",One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[slot ->]end.
match goal with H:snd (strlit "idx",One)=shape_of ix |- _=>destruct(shaped_one ix(eq_sym H))as[idx ->]end.
exists caller,addr,slot,idx,pv;split;[exact Site|split;[exact Addr|split;[exact Key|]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|reflexivity]]]]].
match goal with H:snd (strlit "new_value",_)=shape_of pv |- _=>exact(eq_sym H)end.
Qed.

Theorem add_entry_caller {F}(initial s en:state 64 F):
code initial=guest_table ->reached Qz1e.entry_call initial storage_outer_tail s ->
reached storage_outer_tail s add_body en ->
exists caller addr slot idx nv,
reached storage_outer_tail s add_site caller /\
eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\
eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord slot) /\
has_word en(strlit "addr")addr /\has_word en(strlit "slot")slot /\FLOOKUP(locals en)(strlit "idx")=Some(ValWord idx) /\
FLOOKUP(locals en)(strlit "new_value")=Some nv /\shape_of nv=Comb[One;One;One;One] /\state_frame en=state_frame caller.
Proof. exact(scoped_add_entry_caller storage_outer_tail initial s en (proj1(proj2 add_site_checked)) (proj1(proj2(proj2 add_site_checked)))). Qed.

Definition add_mark(p:prog 64):bool:=match p with Call _ f _=>bool_decide(f=strlit "add_storage_write")|_=>false end.
Definition add_route:=[binding_tail;seq_first;conditional_yes;binding_tail;declaration_tail;binding_tail;conditional_yes].
Example add_route_checked:
unique_route add_route add_mark storage_scan_body add_site /\scope_route add_route add_mark storage_outer_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma bind_child_locals {F}(s u:state 64 F) k sh f args q b key:
child_run(DecCall k sh f args q)s b u ->key<>k ->(forall bd ls rt,Qz81.entry_call s f args bd ls rt ->b=bd ->False) ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
intros Run Nk NotBody;inversion Run;subst.
- exfalso;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>exact(NotBody _ _ _ E eq_refl)end.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.



(* The add call is reached only through the idx_start_storage site of the same item, with
   s2 and e unchanged. *)
Theorem scoped_add_site_from_index {F} scope(initial s caller:state 64 F):
scope_route add_route add_mark scope ->
code initial=guest_table ->reached Qz1e.entry_call initial scope s ->
reached scope s add_site caller ->
exists c,reached scope s storage_item_index c /\
FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals c)(strlit "s2") /\
FLOOKUP(locals caller)(strlit "e")=FLOOKUP(locals c)(strlit "e").
Proof.
intros SR Code Root Site.
pose proof(path_code _ _ Code _ _ Root)as C.
destruct add_route_checked as(UR & _).
destruct(recover_scoped_route _ _ _ _ _ _ _ _ UR SR Code Root Site)
as(x & At & b1 & u1 & D1 & R1 & b2 & u2 & D2 & R2 & b3 & u3 & D3 & R3 & b4 & u4 & D4 & R4 & b5 & u5 & D5 & R5 & b6 & u6 & D6 & R6 & b7 & u7 & D7 & R7 & Eb & Eu).
subst u7.
change(Some storage_item_seq=Some b1)in D1;injection D1 as <-.
change(Some storage_item_if=Some b2)in D2;injection D2 as <-.
change(Some storage_item_index=Some b3)in D3;injection D3 as <-.
assert(Site3:reached scope s storage_item_index u3)
by(eapply reached_child;[eapply reached_child;[eapply reached_child;[exact At|exact R1]|exact R2]|exact R3]).
exists u3;split;[exact Site3|].
pose proof(path_code _ _ C _ _ Site3)as C3.
lazymatch type of R4 with child_run ?p _ _ _=>pose(P4:=p)end.
vm_compute in D4;injection D4 as E4;subst b4.
vm_compute in D5;injection D5 as E5;subst b5.
vm_compute in D6;injection D6 as E6;subst b6.
vm_compute in D7;injection D7 as E7;subst b7.
assert(NotIdx:forall b ls rt vs,Qz81.entry_call u3(strlit "idx_start_storage")vs b ls rt ->b=index_body).
{ intros b ls rt vs(vs' & _ & Look & _);unfold lookup_code in Look;rewrite C3 in Look.
destruct storage_index_caller_checked as(_ & _ & _ & _ & _ & Fn);rewrite Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- _ _;reflexivity|discriminate Look]. }
assert(Sh4:exists sh args rem,storage_item_index=DecCall(strlit "pre_v")sh(strlit "idx_start_storage")args(Dec(strlit "post_v")(Comb[One;One;One;One])
(panLang.Load(Comb[One;One;One;One])(RField 2(Var Local(strlit "e"))))
(DecCall(strlit "eq2")One(strlit "u256_eq")[Var Local(strlit "pre_v");Var Local(strlit "post_v")]
(If(Cmp asm.Equal(Var Local(strlit "eq2"))(Const(n2w 0)))add_site rem)))).
{ do 3 eexists;vm_compute;reflexivity. }
destruct Sh4 as(sh & args & rem & E).
pose proof R4 as R4o;rewrite E in R4.
assert(K4:forall key,key<>strlit "pre_v" ->FLOOKUP(locals u4)key=FLOOKUP(locals u3)key).
{ intros key Nk;apply(bind_child_locals _ _ _ _ _ _ _ _ key R4 Nk).
intros bd ls rt En Eq;rewrite(NotIdx bd ls rt _ En)in Eq;vm_compute in Eq;discriminate Eq. }
assert(K5:forall key,key<>strlit "post_v" ->FLOOKUP(locals u5)key=FLOOKUP(locals u4)key).
{ intros key Nk;inversion R5;subst;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(C5:code u5=guest_table).
{ assert(Site5:reached scope s _ u5)by(eapply reached_child;[eapply reached_child;[exact Site3|exact R4o]|exact R5]).
exact(path_code _ _ C _ _ Site5). }
assert(K6:forall key,key<>strlit "eq2" ->FLOOKUP(locals u6)key=FLOOKUP(locals u5)key).
{ intros key Nk;apply(bind_child_locals _ _ _ _ _ _ _ _ key R6 Nk).
intros bd ls rt(vs & _ & Look & _) Eq;unfold lookup_code in Look;rewrite C5 in Look.
destruct(FLOOKUP guest_table(strlit "u256_eq"))as[[ps[bd' sh']]|]eqn:L in Look;[|discriminate Look].
destruct(_ && _)%bool in Look;[injection Look as Ebd _ _|discriminate Look].
vm_compute in L;injection L as _ Ebd' _;subst;vm_compute in Eq;discriminate Eq. }
assert(K7:caller=u6)by(inversion R7;subst;reflexivity).
rewrite K7.
split;[rewrite K6,K5,K4 by discriminate;reflexivity|rewrite K6,K5,K4 by discriminate;reflexivity].
Qed.






Definition remove_site:prog 64:=match storage_item_index with
|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(If _ _ b)))=>b|_=>Skip end.
Definition remove_body:=function_body guestFn_remove_storage_write.
Definition remove_entry(p:prog 64):=match p with
|DecCall _ _ f _(Seq _(Dec k _ _ _))=>bool_decide(f=strlit "htab_get" /\k=strlit "t")|_=>false end.
Example remove_site_checked:
origins_checked remove_entry no_origin(message_named(strlit "remove_storage_write")) /\
excludes_site(disallowed_parent remove_entry no_origin)(fun _=>true)storage_outer_tail=true /\
remove_entry storage_outer_tail=false /\remove_entry remove_body=true /\
route_sites(strlit "remove_storage_write")=[remove_site] /\
FLOOKUP guest_table(strlit "remove_storage_write")=
Some([(strlit "addr",One);(strlit "slot",One);(strlit "idx",One)],(remove_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem remove_entry_caller {F}(initial s en:state 64 F):
code initial=guest_table ->reached Qz1e.entry_call initial storage_outer_tail s ->
reached storage_outer_tail s remove_body en ->
exists caller addr slot idx,
reached storage_outer_tail s remove_site caller /\
eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\
eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord slot) /\
has_word en(strlit "addr")addr /\has_word en(strlit "slot")slot /\FLOOKUP(locals en)(strlit "idx")=Some(ValWord idx) /\
state_frame en=state_frame caller.
Proof.
intros Code Root At.
destruct remove_site_checked as((Decl & Parents) & Allowed & Off & Mark & Only & Fn).
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(reached_incoming _ _ _ Decl Parents storage_outer_tail s en remove_body C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "remove_storage_write")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ Code (reached_trans _ _ _ _ _ _ Root Site) IsCall)as Member.
change(List.In site(route_sites(strlit "remove_storage_write")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "remove_storage_write"=strlit "remove_storage_write" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx")]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel;subst.
repeat match goal with H:list.LIST_REL _(_::_)(_::_)|- _=>inversion H;subst;clear H end.
match goal with H:snd (strlit "addr",One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[addr ->]end.
match goal with H:snd (strlit "slot",One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[slot ->]end.
match goal with H:snd (strlit "idx",One)=shape_of ix |- _=>destruct(shaped_one ix(eq_sym H))as[idx ->]end.
exists caller,addr,slot,idx;split;[exact Site|split;[exact Addr|split;[exact Key|]]].
split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
End Qz11d9.

Module Qz11da.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qze3 Qz159 Qz50 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import Qz74 Qz1049 Qz42 Qza1 Qz17b Qze8d.
Import Qz104a Qz471 Qz679 Qz2ac.
Import Qz104b Qz1051 Qz629 Qz488.
Import Qz1052 Qz10cc.
Section Separated.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf:word 64).
Hypothesis M:mapped start.
Hypothesis Fit:w2n buf+64<=dimword 64.
Hypothesis Away:(w2n a+8<=w2n buf \/w2n buf+64<=w2n a).
Hypothesis Writers:forall f (vs:list(panSem.v 64)) body ls rt en u val,
(Qz1052.index_pre_reader f \/f=strlit "htab_set") ->lookup_code guest_table f vs=Some(body,(ls,rt)) ->
reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Hypothesis Floor:forall storage u,reached root start(index_record_alloc storage)u ->
exists hp,heap_ptr_at u hp /\w2n a+8<=w2n hp<=w2n heap_limit.
Local Abbreviation pending := (pending_index root start a buf).






End Separated.
End Qz11da.

Module Qz11db.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a.
Import Qz9d Qz64 Qz103d Qzf0 Qz73 Qz1c Qz103e Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1045 Qz1044 Qz10f5 Qz105e Qz112f Qz1198 Qz119b.
Import Qz119c Qz119d Qz119e Qzc08 Qzebc Qz68b Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f.
Import Qzeed Qz682 Qze96 Qz675 Qzc06 Qz150 Qz14e Qz683 Qzead Qz151 Qz527 Qz184.
Import Qz189 Qz16b Qz18 Qz10f4 Qzfe7 Qzfe9 Qz1199 Qz1048 Qz112a Qz110e Qz6a4 Qz676.
Import Qz66f Qz672 Qz5ad Qz68f Qz693 Qz5ae Qz5a4 Qz158 Qz119a Qz10f9 Qz662 Qz81.
Import Qze1 Qz5ff Qz1e Qz54 Qz62d Qz640 Qz63e Qz115e Qz11ab.
Import Qz67 Qzc3 Qzfbb Qz67c Qz67e Qz680 Qz11ac Qz11ad Qz11ae Qzefe.
Import Qz64c Qz334 Qz3ab Qzed5 Qz11b0 Qzc Qz10 Qz157 Qz169 Qz167.
Import Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68 Qzde Qz16a Qz86 Qz155 Qz9e.
Import Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187 Qz188 Qz501 Qz502 Qz7 Qz19.
Import Qz503 Qz52f Qz52d Qz521 Qz530 Qz536 Qz53c Qz535 Qz549 Qz54a Qz52e.
Import Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505 Qz528 Qz52c Qz531 Qz51e Qz54c.
Import Qz54d Qz54e Qz54f Qz550 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c Qz582 Qz577 Qz572 Qzec4 Qzec5.
Import Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f Qzed8 Qzec3 Qzebf Qzea5 Qzeda.
Import Qz5a2 Qzedb Qz513 Qz514 Qz552 Qzed9 Qzedc Qzea4.
Import Qz500 Qz166 Qz14b Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164 Qz50e.
Import Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e Qze97 Qzea2 Qzdf2 Qzd65.
Import Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7 Qzd9b Qzec8 Qzed6 Qzed7 Qzedd.
Import Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d Qzee1 Qzeb2 Qzee2 Qz663 Qz66e.
Import Qz11af Qz11a7 Qz58a Qz17f Qz18c Qz590 Qz591 Qz524.
Import Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5 Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3.
Import Qzebd Qzee5 Qze99 Qz11a1 Qz11a2 Qz11b1 Qz6a5 Qz55 Qz56 Qz42 Qz2ef.
Import Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330 Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648 Qz64a Qz607 Qz5af Qz64b.
Import Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz673.
Import Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677 Qz6a3 Qz11b2 Qz11b3 Qz678.
Import Qz68e Qz65b Qz671 Qz11b4 Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6.
Import Qz5fa Qzbfc Qz10fa Qz8b8 Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a.
Import Qz6af Qz2be Qz2b6 Qz82 Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655.
Import Qz3b8 Qz32b Qz11b5 Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101.
Import Qz17a Qz17b ProtectedGlobal Qz26 Qz1046 Qz173 Qz3b5 Qz12b Qz656 Qz67b.
Import Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef Qz11b7 Qz380 Qzf7 Qz381.
Import Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da Qz3b2 Qz2c2 Qz3b4.
Import Qz49 Qz4c Qz11b8 Qz11b9 Qz6fe Qz1094 Qz11ba Qz4b7 Qz11bb Qz11bc Qz8bf Qz690.
Import Qz8c0 Qzcb4 Qz6a6 Qz8c5.
Import Qz385 Qz63 Qz6aa Qz9f Qzcb5 Qzcb6 Qzcb7 Qz5ac Qzd5a Qz102e.
Import Qz103a Qzd60 Qzc09 Qz10bf Qz107e Qzd5d Qz10e1 Qze98 Qzd5f Qz10ee Qz1154 Qz1049.
Import Qza1 Qze8d Qz104a Qz471 Qz104b Qz488 Qz107a Qz1052 Qz44a Qz10e6 Qz10d0.
Import Qz1152 Qz1153 Qz10e7 Qz107f Qz107b Qz1055 Qz1079 Qz1076 Qzdc9 Qz1080 Qz1056 Qzf83.
Import Qzcd8 Qzef0 Qzeef Qz87 Qz4e Qz76 Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365.
Import Qz175 Qzd0 Qz393 Qz35d Qz364 Qz65 Qz2 Qz394 Qz395 Qz396.
Import Qz398 Qz38b Qz30a Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f.
Import Qz3a0 Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0.
Import Qz2f1 Qz332 Qz31b Qz2f2 Qz319 Qz454 Qz455 Qz5f9 Qz31a Qz31c Qz31d Qz602.
Import Qz3ac Qz333 Qz3ae Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz3b3 Qz5fb Qz331 Qz5fc.
Import Qz5fd Qz316 Qz3ad Qz1c2 Qz41 Qz5e Qz16 Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69 Qz9a.
Import Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz8c3 Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0.
Import Qz8d5 Qz8d6 Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8dd Qz8de.
Import Qz8f3 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04 Qzc05 Qz61c Qzed2.
Import Qz10e4 Qz11bd Qzdf6 Qz957 Qzaff Qzb00 Qzaea Qz6ac Qz6ad Qz876 Qz877 Qz88f.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz8d4 Qz8cb Qz8ec.
Import Qz8eb Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz883 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81.
Import Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz8f2 Qzc0b Qzd59.
Import Qzcca Qzd4f Qzd52 Qzd5b Qzc07 Qzd5e Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz197.
Import Qzcee Qzd14 Qz8e9 Qzd13 Qzddb Qzd66 Qz1078 Qz1077 Qz1067 Qzcdb Qz107d.
Import Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075 Qzfe2 Qz0 Qz3de Qzcfc.
Import Qzee9 Qzec2 Qzcd5 Qze9c Qzef9 Qzefd Qzefa Qz8c2 Qz8c4.
Import Qz14c Qzf4 Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520.
Import Qz6e7 Qz6ee Qz6ed Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3.
Import Qz51d Qz6f2 Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866.
Import Qz6f4 Qzd83 Qzd85 Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qzea9 Qzeab.
Import Qzeac Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1 Qzebb Qzfda Qz5f7.
Import Qz323 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae Qz104f Qz1050 Qz11be.
Import Qz11bf Qz11c0 Qz11c2 Qz11c4 Qzc0d Qz11c1 Qz11c5 Qz884 Qz6a2 Qz2da Qz2dc.
Import Qz2dd Qz2de Qz2f3 Qz313 Qz314 Qz315 Qz35 Qz324 Qz325 Qz11cd Qz11c8 Qzc76.
Import Qze50 Qz889 Qzc72 Qzc3f Qze2f Qz11ce Qz11d0 Qz11d2 Qz11d1 Qz11d3 Qz11d4 Qz11d5.
Import Qz11d7 Qz11d6 Qz1093 Qz11d8 Qz11d9 Qz11da.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

(* The cells the bal_idx_stor setter must keep: the protected storage regions and the accounts table. *)
Definition index_owns rows(R X:word 64->N->Prop)acc ks ns ord half(b:word 64)n:=
prot_regions rows R X b n \/table_segment acc ks ns ord(2*half)24 b n.




(* The joint layout at an idx_start_storage entry gives the index setter's ownership facts. *)



(* After the index step, the joint layout holds again with the relocated index instance. *)



(* idx_start_storage keeps the joint layout at a system-reached entry. Its premises are the joint
   witnesses at the entry, and the read-row and witness-cache premises of storage_index_cached_live
   for the index ownership index_owns. *)



(* Seeding the joint layout: the storage frame witnesses and a live index instance apart from the
   protected cells (index_owns) and the key buffer. *)
End Qz11db.

Module Qz11dc.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a.
Import Qz9d Qz64 Qz103d Qzf0 Qz73 Qz1c Qz103e Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1045 Qz1044 Qz10f5 Qz105e Qz112f Qz1198 Qz119b.
Import Qz119c Qz119d Qz119e Qzc08 Qzebc Qz68b Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f.
Import Qzeed Qz682 Qze96 Qz675 Qzc06 Qz150 Qz14e Qz683 Qzead Qz151 Qz527 Qz184.
Import Qz189 Qz16b Qz18 Qz10f4 Qzfe7 Qzfe9 Qz1199 Qz1048 Qz112a Qz110e Qz6a4 Qz676.
Import Qz66f Qz672 Qz5ad Qz68f Qz693 Qz5ae Qz5a4 Qz158 Qz119a Qz10f9 Qz662 Qz81.
Import Qze1 Qz5ff Qz1e Qz54 Qz62d Qz640 Qz63e Qz115e Qz11ab.
Import Qz67 Qzc3 Qzfbb Qz67c Qz67e Qz680 Qz11ac Qz11ad Qz11ae Qzefe.
Import Qz64c Qz334 Qz3ab Qzed5 Qz11b0 Qzc Qz10 Qz157 Qz169 Qz167.
Import Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68 Qzde Qz16a Qz86 Qz155 Qz9e.
Import Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187 Qz188 Qz501 Qz502 Qz7 Qz19.
Import Qz503 Qz52f Qz52d Qz521 Qz530 Qz536 Qz53c Qz535 Qz549 Qz54a Qz52e.
Import Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505 Qz528 Qz52c Qz531 Qz51e Qz54c.
Import Qz54d Qz54e Qz54f Qz550 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c Qz582 Qz577 Qz572 Qzec4 Qzec5.
Import Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f Qzed8 Qzec3 Qzebf Qzea5 Qzeda.
Import Qz5a2 Qzedb Qz513 Qz514 Qz552 Qzed9 Qzedc Qzea4.
Import Qz500 Qz166 Qz14b Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164 Qz50e.
Import Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e Qze97 Qzea2 Qzdf2 Qzd65.
Import Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7 Qzd9b Qzec8 Qzed6 Qzed7 Qzedd.
Import Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d Qzee1 Qzeb2 Qzee2 Qz663 Qz66e.
Import Qz11af Qz11a7 Qz58a Qz17f Qz18c Qz590 Qz591 Qz524.
Import Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5 Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3.
Import Qzebd Qzee5 Qze99 Qz11a1 Qz11a2 Qz11b1 Qz6a5 Qz55 Qz56 Qz42 Qz2ef.
Import Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330 Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648 Qz64a Qz607 Qz5af Qz64b.
Import Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz673.
Import Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677 Qz6a3 Qz11b2 Qz11b3 Qz678.
Import Qz68e Qz65b Qz671 Qz11b4 Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6.
Import Qz5fa Qzbfc Qz10fa Qz8b8 Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a.
Import Qz6af Qz2be Qz2b6 Qz82 Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655.
Import Qz3b8 Qz32b Qz11b5 Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101.
Import Qz17a Qz17b ProtectedGlobal Qz26 Qz1046 Qz173 Qz3b5 Qz12b Qz656 Qz67b.
Import Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef Qz11b7 Qz380 Qzf7 Qz381.
Import Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da Qz3b2 Qz2c2 Qz3b4.
Import Qz49 Qz4c Qz11b8 Qz11b9 Qz6fe Qz1094 Qz11ba Qz4b7 Qz11bb Qz11bc Qz8bf Qz690.
Import Qz8c0 Qzcb4 Qz6a6 Qz8c5.
Import Qz385 Qz63 Qz6aa Qz9f Qzcb5 Qzcb6 Qzcb7 Qz5ac Qzd5a Qz102e.
Import Qz103a Qzd60 Qzc09 Qz10bf Qz107e Qzd5d Qz10e1 Qze98 Qzd5f Qz10ee Qz1154 Qz1049.
Import Qza1 Qze8d Qz104a Qz471 Qz104b Qz488 Qz107a Qz1052 Qz44a Qz10e6 Qz10d0.
Import Qz1152 Qz1153 Qz10e7 Qz107f Qz107b Qz1055 Qz1079 Qz1076 Qzdc9 Qz1080 Qz1056 Qzf83.
Import Qzcd8 Qzef0 Qzeef Qz87 Qz4e Qz76 Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365.
Import Qz175 Qzd0 Qz393 Qz35d Qz364 Qz65 Qz2 Qz394 Qz395 Qz396.
Import Qz398 Qz38b Qz30a Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f.
Import Qz3a0 Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0.
Import Qz2f1 Qz332 Qz31b Qz2f2 Qz319 Qz454 Qz455 Qz5f9 Qz31a Qz31c Qz31d Qz602.
Import Qz3ac Qz333 Qz3ae Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz3b3 Qz5fb Qz331 Qz5fc.
Import Qz5fd Qz316 Qz3ad Qz1c2 Qz41 Qz5e Qz16 Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69 Qz9a.
Import Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz8c3 Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0.
Import Qz8d5 Qz8d6 Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8dd Qz8de.
Import Qz8f3 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04 Qzc05 Qz61c Qzed2.
Import Qz10e4 Qz11bd Qzdf6 Qz957 Qzaff Qzb00 Qzaea Qz6ac Qz6ad Qz876 Qz877 Qz88f.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz8d4 Qz8cb Qz8ec.
Import Qz8eb Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz883 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81.
Import Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz8f2 Qzc0b Qzd59.
Import Qzcca Qzd4f Qzd52 Qzd5b Qzc07 Qzd5e Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz197.
Import Qzcee Qzd14 Qz8e9 Qzd13 Qzddb Qzd66 Qz1078 Qz1077 Qz1067 Qzcdb Qz107d.
Import Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075 Qzfe2 Qz0 Qz3de Qzcfc.
Import Qzee9 Qzec2 Qzcd5 Qze9c Qzef9 Qzefd Qzefa Qz8c2 Qz8c4.
Import Qz14c Qzf4 Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520.
Import Qz6e7 Qz6ee Qz6ed Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3.
Import Qz51d Qz6f2 Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866.
Import Qz6f4 Qzd83 Qzd85 Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qzea9 Qzeab.
Import Qzeac Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1 Qzebb Qzfda Qz5f7.
Import Qz323 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae Qz104f Qz1050 Qz11be.
Import Qz11bf Qz11c0 Qz11c2 Qz11c4 Qzc0d Qz11c1 Qz11c5 Qz884 Qz6a2 Qz2da Qz2dc.
Import Qz2dd Qz2de Qz2f3 Qz313 Qz314 Qz315 Qz35 Qz324 Qz325 Qz11cd Qz11c8 Qzc76.
Import Qze50 Qz889 Qzc72 Qzc3f Qze2f Qz11ce Qz11d0 Qz11d2 Qz11d1 Qz11d3 Qz11d4 Qz11d5.
Import Qz11d7 Qz11d6 Qz1093 Qz11d8 Qz11d9 Qz11da Qz11db.
Import Qzd5c Qz8b7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition empty_rows:word 64->table_instance->Prop:=fun _ _=>False.
Definition out_region(out b:word 64)(n:N):=b=out /\n=96.

Lemma layout_segment_span {F}(s:state 64 F)tab ks ns ord pos size stride cap c k:
insertion_table_layout s tab ks ns ord pos size stride cap ->table_segment tab ks ns ord cap stride c k ->
w2n tab<=w2n c /\w2n c+k<=w2n ord+(cap+1)*8.
Proof.
intros((TR & NR & OR) & K & KR & _)Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

(* The empty storage group at the bal_init exit: no storage tables, the 96-byte output region as
   the only storage region, X older than bal_init and apart from it. *)
Lemma empty_xgroup_inv {F} X(t:state 64 F)stop out:
heap_ptr_at t stop ->aligned 3 stop ->w2n stop<=w2n heap_limit ->88<=w2n out ->w2n out+96<=w2n stop ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n stop /\segment_apart b n out 96) ->
xgroup_inv X t t stop empty_rows(out_region out)out.
Proof.
intros H Al Lim Lo Hi XB.
split;[split;[split;[intros rec r[]|intros rec r rec' r' []]|split]|].
- intros b n Xb;destruct(XB b n Xb)as(B1 & B2 & B3 & B4);split;[exact B1|split;[exact B2|split;[exact B3|split]]].
+ intros b' n'(-> & ->);exact B4.
+ intros rec r[].
- intros b n a _ _;reflexivity.
- split;[intros b n(-> & ->);lia|split;[intros l d u c(_ & Bad);discriminate Bad|split;[|split;[intros l(_ & Bad);discriminate Bad|]]]].
+ intros b n b' n'(-> & ->)(-> & ->);left;split;reflexivity.
+ split;[split;reflexivity|split;[exact H|split;[exact Al|exact Lim]]].
Qed.

(* The joint storage/index layout with an empty storage group at any state where the bal_init
   tables are still as installed (initialized_builder_tables from lo, key buffer buf below the heap):
   the accounts table, the storage index and the key buffer are laid out in that order above lo,
   apart from the output region and X, which are older. *)



(* bal_init gives that layout at its exit. *)



(* The same layout at a state with the lead's prepared block tables (e.g. the first system
   transaction's entry), for an output region and X older than the block arena bound. *)
End Qz11dc.

Module Qz11dd.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a.
Import Qz9d Qz64 Qz103d Qzf0 Qz73 Qz1c Qz103e Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1045 Qz1044 Qz10f5 Qz105e Qz112f Qz1198 Qz119b.
Import Qz119c Qz119d Qz119e Qzc08 Qzebc Qz68b Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f.
Import Qzeed Qz682 Qze96 Qz675 Qzc06 Qz150 Qz14e Qz683 Qzead Qz151 Qz527 Qz184.
Import Qz189 Qz16b Qz18 Qz10f4 Qzfe7 Qzfe9 Qz1199 Qz1048 Qz112a Qz110e Qz6a4 Qz676.
Import Qz66f Qz672 Qz5ad Qz68f Qz693 Qz5ae Qz5a4 Qz158 Qz119a Qz10f9 Qz662 Qz81.
Import Qze1 Qz5ff Qz1e Qz54 Qz62d Qz640 Qz63e Qz115e Qz11ab.
Import Qz67 Qzc3 Qzfbb Qz67c Qz67e Qz680 Qz11ac Qz11ad Qz11ae Qzefe.
Import Qz64c Qz334 Qz3ab Qzed5 Qz11b0 Qzc Qz10 Qz157 Qz169 Qz167.
Import Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68 Qzde Qz16a Qz86 Qz155 Qz9e.
Import Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187 Qz188 Qz501 Qz502 Qz7 Qz19.
Import Qz503 Qz52f Qz52d Qz521 Qz530 Qz536 Qz53c Qz535 Qz549 Qz54a Qz52e.
Import Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505 Qz528 Qz52c Qz531 Qz51e Qz54c.
Import Qz54d Qz54e Qz54f Qz550 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c Qz582 Qz577 Qz572 Qzec4 Qzec5.
Import Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f Qzed8 Qzec3 Qzebf Qzea5 Qzeda.
Import Qz5a2 Qzedb Qz513 Qz514 Qz552 Qzed9 Qzedc Qzea4.
Import Qz500 Qz166 Qz14b Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164 Qz50e.
Import Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e Qze97 Qzea2 Qzdf2 Qzd65.
Import Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7 Qzd9b Qzec8 Qzed6 Qzed7 Qzedd.
Import Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d Qzee1 Qzeb2 Qzee2 Qz663 Qz66e.
Import Qz11af Qz11a7 Qz58a Qz17f Qz18c Qz590 Qz591 Qz524.
Import Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5 Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3.
Import Qzebd Qzee5 Qze99 Qz11a1 Qz11a2 Qz11b1 Qz6a5 Qz55 Qz56 Qz42 Qz2ef.
Import Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330 Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648 Qz64a Qz607 Qz5af Qz64b.
Import Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz673.
Import Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677 Qz6a3 Qz11b2 Qz11b3 Qz678.
Import Qz68e Qz65b Qz671 Qz11b4 Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6.
Import Qz5fa Qzbfc Qz10fa Qz8b8 Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a.
Import Qz6af Qz2be Qz2b6 Qz82 Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655.
Import Qz3b8 Qz32b Qz11b5 Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101.
Import Qz17a Qz17b ProtectedGlobal Qz26 Qz1046 Qz173 Qz3b5 Qz12b Qz656 Qz67b.
Import Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef Qz11b7 Qz380 Qzf7 Qz381.
Import Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da Qz3b2 Qz2c2 Qz3b4.
Import Qz49 Qz4c Qz11b8 Qz11b9 Qz6fe Qz1094 Qz11ba Qz4b7 Qz11bb Qz11bc Qz8bf Qz690.
Import Qz8c0 Qzcb4 Qz6a6 Qz8c5.
Import Qz385 Qz63 Qz6aa Qz9f Qzcb5 Qzcb6 Qzcb7 Qz5ac Qzd5a Qz102e.
Import Qz103a Qzd60 Qzc09 Qz10bf Qz107e Qzd5d Qz10e1 Qze98 Qzd5f Qz10ee Qz1154 Qz1049.
Import Qza1 Qze8d Qz104a Qz471 Qz104b Qz488 Qz107a Qz1052 Qz44a Qz10e6 Qz10d0.
Import Qz1152 Qz1153 Qz10e7 Qz107f Qz107b Qz1055 Qz1079 Qz1076 Qzdc9 Qz1080 Qz1056 Qzf83.
Import Qzcd8 Qzef0 Qzeef Qz87 Qz4e Qz76 Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365.
Import Qz175 Qzd0 Qz393 Qz35d Qz364 Qz65 Qz2 Qz394 Qz395 Qz396.
Import Qz398 Qz38b Qz30a Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f.
Import Qz3a0 Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0.
Import Qz2f1 Qz332 Qz31b Qz2f2 Qz319 Qz454 Qz455 Qz5f9 Qz31a Qz31c Qz31d Qz602.
Import Qz3ac Qz333 Qz3ae Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz3b3 Qz5fb Qz331 Qz5fc.
Import Qz5fd Qz316 Qz3ad Qz1c2 Qz41 Qz5e Qz16 Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69 Qz9a.
Import Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz8c3 Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0.
Import Qz8d5 Qz8d6 Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8dd Qz8de.
Import Qz8f3 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04 Qzc05 Qz61c Qzed2.
Import Qz10e4 Qz11bd Qzdf6 Qz957 Qzaff Qzb00 Qzaea Qz6ac Qz6ad Qz876 Qz877 Qz88f.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz8d4 Qz8cb Qz8ec.
Import Qz8eb Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz883 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81.
Import Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz8f2 Qzc0b Qzd59.
Import Qzcca Qzd4f Qzd52 Qzd5b Qzc07 Qzd5e Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz197.
Import Qzcee Qzd14 Qz8e9 Qzd13 Qzddb Qzd66 Qz1078 Qz1077 Qz1067 Qzcdb Qz107d.
Import Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075 Qzfe2 Qz0 Qz3de Qzcfc.
Import Qzee9 Qzec2 Qzcd5 Qze9c Qzef9 Qzefd Qzefa Qz8c2 Qz8c4.
Import Qz14c Qzf4 Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520.
Import Qz6e7 Qz6ee Qz6ed Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3.
Import Qz51d Qz6f2 Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866.
Import Qz6f4 Qzd83 Qzd85 Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qzea9 Qzeab.
Import Qzeac Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1 Qzebb Qzfda Qz5f7.
Import Qz323 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae Qz104f Qz1050 Qz11be.
Import Qz11bf Qz11c0 Qz11c2 Qz11c4 Qzc0d Qz11c1 Qz11c5 Qz884 Qz6a2 Qz2da Qz2dc.
Import Qz2dd Qz2de Qz2f3 Qz313 Qz314 Qz315 Qz35 Qz324 Qz325 Qz11cd Qz11c8 Qzc76.
Import Qze50 Qz889 Qzc72 Qzc3f Qze2f Qz11ce Qz11d0 Qz11d2 Qz11d1 Qz11d3 Qz11d4 Qz11d5.
Import Qz11d7 Qz11d6 Qz1093 Qz11d8 Qz11d9 Qz11da Qz11db.
Import Qzd5c Qz8b7 Qz11dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition no_regions(b:word 64)(n:N):Prop:=False.

(* The joint layout before the system output packet exists: no storage tables and no storage
   regions; the accounts table, bal_idx_stor and X all end at or below the floor, the index is
   apart from the protected cells and the key buffer. *)



(* Seeding at a state where the bal_init tables are intact, with X older than them. *)



(* The packet-free layout survives any step that keeps the bal globals, the memory domain and
   byte order, the cells of the accounts and index tables, and an aligned heap no lower. *)



(* Once the packet is allocated at or above the floor and below the heap, the full joint layout
   holds with the packet as the only storage region. *)
End Qz11dd.

Module Qz11de.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a.
Import Qz9d Qz64 Qz103d Qzf0 Qz73 Qz1c Qz103e Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1045 Qz1044 Qz10f5 Qz105e Qz112f Qz1198 Qz119b.
Import Qz119c Qz119d Qz119e Qzc08 Qzebc Qz68b Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f.
Import Qzeed Qz682 Qze96 Qz675 Qzc06 Qz150 Qz14e Qz683 Qzead Qz151 Qz527 Qz184.
Import Qz189 Qz16b Qz18 Qz10f4 Qzfe7 Qzfe9 Qz1199 Qz1048 Qz112a Qz110e Qz6a4 Qz676.
Import Qz66f Qz672 Qz5ad Qz68f Qz693 Qz5ae Qz5a4 Qz158 Qz119a Qz10f9 Qz662 Qz81.
Import Qze1 Qz5ff Qz1e Qz54 Qz62d Qz640 Qz63e Qz115e Qz11ab.
Import Qz67 Qzc3 Qzfbb Qz67c Qz67e Qz680 Qz11ac Qz11ad Qz11ae Qzefe.
Import Qz64c Qz334 Qz3ab Qzed5 Qz11b0 Qzc Qz10 Qz157 Qz169 Qz167.
Import Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68 Qzde Qz16a Qz86 Qz155 Qz9e.
Import Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187 Qz188 Qz501 Qz502 Qz7 Qz19.
Import Qz503 Qz52f Qz52d Qz521 Qz530 Qz536 Qz53c Qz535 Qz549 Qz54a Qz52e.
Import Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505 Qz528 Qz52c Qz531 Qz51e Qz54c.
Import Qz54d Qz54e Qz54f Qz550 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c Qz582 Qz577 Qz572 Qzec4 Qzec5.
Import Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f Qzed8 Qzec3 Qzebf Qzea5 Qzeda.
Import Qz5a2 Qzedb Qz513 Qz514 Qz552 Qzed9 Qzedc Qzea4.
Import Qz500 Qz166 Qz14b Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164 Qz50e.
Import Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e Qze97 Qzea2 Qzdf2 Qzd65.
Import Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7 Qzd9b Qzec8 Qzed6 Qzed7 Qzedd.
Import Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d Qzee1 Qzeb2 Qzee2 Qz663 Qz66e.
Import Qz11af Qz11a7 Qz58a Qz17f Qz18c Qz590 Qz591 Qz524.
Import Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5 Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3.
Import Qzebd Qzee5 Qze99 Qz11a1 Qz11a2 Qz11b1 Qz6a5 Qz55 Qz56 Qz42 Qz2ef.
Import Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330 Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648 Qz64a Qz607 Qz5af Qz64b.
Import Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz673.
Import Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677 Qz6a3 Qz11b2 Qz11b3 Qz678.
Import Qz68e Qz65b Qz671 Qz11b4 Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6.
Import Qz5fa Qzbfc Qz10fa Qz8b8 Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a.
Import Qz6af Qz2be Qz2b6 Qz82 Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655.
Import Qz3b8 Qz32b Qz11b5 Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101.
Import Qz17a Qz17b ProtectedGlobal Qz26 Qz1046 Qz173 Qz3b5 Qz12b Qz656 Qz67b.
Import Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef Qz11b7 Qz380 Qzf7 Qz381.
Import Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da Qz3b2 Qz2c2 Qz3b4.
Import Qz49 Qz4c Qz11b8 Qz11b9 Qz6fe Qz1094 Qz11ba Qz4b7 Qz11bb Qz11bc Qz8bf Qz690.
Import Qz8c0 Qzcb4 Qz6a6 Qz8c5.
Import Qz385 Qz63 Qz6aa Qz9f Qzcb5 Qzcb6 Qzcb7 Qz5ac Qzd5a Qz102e.
Import Qz103a Qzd60 Qzc09 Qz10bf Qz107e Qzd5d Qz10e1 Qze98 Qzd5f Qz10ee Qz1154 Qz1049.
Import Qza1 Qze8d Qz104a Qz471 Qz104b Qz488 Qz107a Qz1052 Qz44a Qz10e6 Qz10d0.
Import Qz1152 Qz1153 Qz10e7 Qz107f Qz107b Qz1055 Qz1079 Qz1076 Qzdc9 Qz1080 Qz1056 Qzf83.
Import Qzcd8 Qzef0 Qzeef Qz87 Qz4e Qz76 Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365.
Import Qz175 Qzd0 Qz393 Qz35d Qz364 Qz65 Qz2 Qz394 Qz395 Qz396.
Import Qz398 Qz38b Qz30a Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f.
Import Qz3a0 Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0.
Import Qz2f1 Qz332 Qz31b Qz2f2 Qz319 Qz454 Qz455 Qz5f9 Qz31a Qz31c Qz31d Qz602.
Import Qz3ac Qz333 Qz3ae Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz3b3 Qz5fb Qz331 Qz5fc.
Import Qz5fd Qz316 Qz3ad Qz1c2 Qz41 Qz5e Qz16 Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69 Qz9a.
Import Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz8c3 Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0.
Import Qz8d5 Qz8d6 Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8dd Qz8de.
Import Qz8f3 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04 Qzc05 Qz61c Qzed2.
Import Qz10e4 Qz11bd Qzdf6 Qz957 Qzaff Qzb00 Qzaea Qz6ac Qz6ad Qz876 Qz877 Qz88f.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz8d4 Qz8cb Qz8ec.
Import Qz8eb Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz883 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81.
Import Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz8f2 Qzc0b Qzd59.
Import Qzcca Qzd4f Qzd52 Qzd5b Qzc07 Qzd5e Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz197.
Import Qzcee Qzd14 Qz8e9 Qzd13 Qzddb Qzd66 Qz1078 Qz1077 Qz1067 Qzcdb Qz107d.
Import Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075 Qzfe2 Qz0 Qz3de Qzcfc.
Import Qzee9 Qzec2 Qzcd5 Qze9c Qzef9 Qzefd Qzefa Qz8c2 Qz8c4.
Import Qz14c Qzf4 Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520.
Import Qz6e7 Qz6ee Qz6ed Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3.
Import Qz51d Qz6f2 Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866.
Import Qz6f4 Qzd83 Qzd85 Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qzea9 Qzeab.
Import Qzeac Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1 Qzebb Qzfda Qz5f7.
Import Qz323 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae Qz104f Qz1050 Qz11be.
Import Qz11bf Qz11c0 Qz11c2 Qz11c4 Qzc0d Qz11c1 Qz11c5 Qz884 Qz6a2 Qz2da Qz2dc.
Import Qz2dd Qz2de Qz2f3 Qz313 Qz314 Qz315 Qz35 Qz324 Qz325 Qz11cd Qz11c8 Qzc76.
Import Qze50 Qz889 Qzc72 Qzc3f Qze2f Qz11ce Qz11d0 Qz11d2 Qz11d1 Qz11d3 Qz11d4 Qz11d5.
Import Qz11d7 Qz11d6 Qz1093 Qz11d8 Qz11d9 Qz11da Qz11db.
Import Qzd5c Qz8b7 Qz11dc.
Import Qz11dd Qz472 Qz118e Qz1b3 Qz1a9 Qz1b0 Qz1b4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* pre_joint with the table segments also bounded below by lo: then only the slab [lo,floor)
   needs to be kept between the seed and the system packet. *)
Definition slab_joint {F}(X:word 64->N->Prop)(buf lo floor:word 64)(st:state 64 F):=
exists heap acc ks ns ord half ix,heap_ptr_at st heap /\aligned 3 heap /\w2n floor<=w2n heap /\w2n heap<=w2n heap_limit /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n floor) /\
FLOOKUP(globals st)(strlit "bal_accounts")=Some(ValWord acc) /\sourceBase<=w2n acc /\
accounts_at st heap acc(prot_regions empty_rows no_regions X)(acc_vals empty_rows)ks ns ord half /\
(forall c k,table_segment acc ks ns ord(2*half)24 c k ->w2n lo<=w2n c /\w2n c+k<=w2n floor) /\
FLOOKUP(globals st)(builder_index_name true)=Some(ValWord(table_address ix)) /\table_bytes ix=60 /\
instance_ready st heap ix /\(forall c k,instance_segments ix c k ->w2n lo<=w2n c /\w2n c+k<=w2n floor) /\
apart_from(with_builder_buffer(index_owns empty_rows no_regions X acc ks ns ord half)buf)ix.




Theorem slab_joint_at {F}(t:state 64 F)lo buf stop X:
initialized_builder_tables t lo buf builder_rows ->sourceBase<=w2n lo ->
heap_ptr_at t stop ->aligned 3 stop ->w2n buf+64<=w2n stop ->w2n stop<=w2n heap_limit ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n lo) ->
slab_joint X buf lo buf t.
Proof.
intros Init Low Ptr At BH Top XB.
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(stop1 & GA & R1 & E1 & stop2 & _ & R2 & _ & stop3 & GI & R3 & E3 & Last).
destruct E1 as(ks & ns & ord & half & Lay & Hd & Em & Mn & Ak & An & Ao & End & _).
assert(Older:forall b n,prot_regions empty_rows no_regions X b n ->w2n b+n<=w2n lo).
{ intros b n[[]|[Xb|(rec & r & [] & _)]];destruct(XB b n Xb)as(_ & _ & B3);exact B3. }
assert(AT:accounts_at t stop lo(prot_regions empty_rows no_regions X)(acc_vals empty_rows)ks ns ord half).
{ left;split;[exact Lay|split;[exact Hd|split;[exact Em|split;[exact Mn|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
apply separated_from_parts;intros b n O c k A.
destruct(layout_segment_span t lo ks ns ord _ 20 24 _ c k Lay A)as(A1 & A2).
pose proof(Older b n O);unfold segment_apart;lia. }
destruct E3 as(ks' & ns' & ord' & half' & Lay' & Hd' & Em' & Mn' & Ak' & An' & Ao' & End' & _).
set(ix:=Build_table_instance stop2 60 8(Build_table_arrays ks' ns' ord' half')).
assert(Ready:instance_ready t stop ix).
{ split;[cbn;unfold sourceBase in *;lia|split;[left;right;right;right;reflexivity|split;[cbn;lia|]]].
refine(conj Mn'(conj Ak'(conj An'(conj Ao'(conj _(or_introl(conj Lay'(conj Hd' Em')))))))).
change(w2n ord'+(2*half'+1)*8<=w2n stop);lia. }
assert(IxSpan:forall c k,instance_segments ix c k ->w2n stop2<=w2n c /\w2n c+k<=w2n stop3).
{ intros c k S;destruct(layout_segment_span t stop2 ks' ns' ord'(n2w 0)60 64(2*half')c k Lay' S)as(S1 & S2);split;[exact S1|lia]. }
exists stop,lo,ks,ns,ord,half,ix.
split;[exact Ptr|split;[exact At|split;[lia|split;[exact Top|split]]]].
{ intros b n Xb;destruct(XB b n Xb)as(B1 & B2 & B3);split;[exact B1|split;[exact B2|lia]]. }
split;[exact GA|split;[exact Low|split;[exact AT|split]]].
{ intros c k A;destruct(layout_segment_span t lo ks ns ord _ 20 24 _ c k Lay A)as(A1 & A2);split;lia. }
split;[exact GI|split;[reflexivity|split;[exact Ready|split]]].
{ intros c k S;destruct(IxSpan c k S)as(S1 & S2);split;lia. }
intros b n c k[[P|A]|(-> & ->)]S;destruct(IxSpan c k S)as(S1 & S2);unfold segment_apart.
- pose proof(Older b n P);lia.
- destruct(layout_segment_span t lo ks ns ord _ 20 24 _ b n Lay A)as(A1 & A2);lia.
- lia.
Qed.

(* Only the slab [lo,floor) has to be kept. *)
Theorem slab_joint_frame {F} X buf lo floor(s t:state 64 F):
slab_joint X buf lo floor s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall hp,heap_ptr_at s hp ->exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit) ->
(forall a,w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->
slab_joint X buf lo floor t.
Proof.
intros(heap & acc & ks & ns & ord & half & ix & H & Al & FH & Lim & XB & GA & Base & AT & ASpan & GI & W & Ready & ISpan & Sep)
Dom Be KA KI Heap Keep.
destruct(Heap heap H)as(stop & Ht & At & (Grow & Top)).
exists stop,acc,ks,ns,ord,half,ix;split;[exact Ht|split;[exact At|split;[lia|split;[exact Top|split;[exact XB|]]]]].
split;[rewrite KA;exact GA|split;[exact Base|split;[|split;[exact ASpan|split;[rewrite KI;exact GI|split;[exact W|split;[|split;[exact ISpan|exact Sep]]]]]]]].
- apply(accounts_at_frame s t heap stop acc _ _ _ _ ks ns ord half AT Grow Dom Be);[| |intros v V;exact V].
+ intros c k a A Cell;destruct(ASpan c k A)as(A1 & A2);apply Keep;unfold contained_word in Cell;lia.
+ destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sp)|(pos & next & Sp & _)];exact Sp.
- apply(joint_ready_frame s t heap stop ix Ready Grow Dom Be).
intros c k a S Cell;destruct(ISpan c k S)as(S1 & S2);apply Keep;unfold contained_word in Cell;lia.
Qed.

(* The driver keeps the slab when each finish and dispatch step does. *)
End Qz11de.

Module Qz11df.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a.
Import Qz9d Qz64 Qz103d Qzf0 Qz73 Qz1c Qz103e Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1045 Qz1044 Qz10f5 Qz105e Qz112f Qz1198 Qz119b.
Import Qz119c Qz119d Qz119e Qzc08 Qzebc Qz68b Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f.
Import Qzeed Qz682 Qze96 Qz675 Qzc06 Qz150 Qz14e Qz683 Qzead Qz151 Qz527 Qz184.
Import Qz189 Qz16b Qz18 Qz10f4 Qzfe7 Qzfe9 Qz1199 Qz1048 Qz112a Qz110e Qz6a4 Qz676.
Import Qz66f Qz672 Qz5ad Qz68f Qz693 Qz5ae Qz5a4 Qz158 Qz119a Qz10f9 Qz662 Qz81.
Import Qze1 Qz5ff Qz1e Qz54 Qz62d Qz640 Qz63e Qz115e Qz11ab.
Import Qz67 Qzc3 Qzfbb Qz67c Qz67e Qz680 Qz11ac Qz11ad Qz11ae Qzefe.
Import Qz64c Qz334 Qz3ab Qzed5 Qz11b0 Qzc Qz10 Qz157 Qz169 Qz167.
Import Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68 Qzde Qz16a Qz86 Qz155 Qz9e.
Import Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187 Qz188 Qz501 Qz502 Qz7 Qz19.
Import Qz503 Qz52f Qz52d Qz521 Qz530 Qz536 Qz53c Qz535 Qz549 Qz54a Qz52e.
Import Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505 Qz528 Qz52c Qz531 Qz51e Qz54c.
Import Qz54d Qz54e Qz54f Qz550 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c Qz582 Qz577 Qz572 Qzec4 Qzec5.
Import Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f Qzed8 Qzec3 Qzebf Qzea5 Qzeda.
Import Qz5a2 Qzedb Qz513 Qz514 Qz552 Qzed9 Qzedc Qzea4.
Import Qz500 Qz166 Qz14b Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164 Qz50e.
Import Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e Qze97 Qzea2 Qzdf2 Qzd65.
Import Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7 Qzd9b Qzec8 Qzed6 Qzed7 Qzedd.
Import Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d Qzee1 Qzeb2 Qzee2 Qz663 Qz66e.
Import Qz11af Qz11a7 Qz58a Qz17f Qz18c Qz590 Qz591 Qz524.
Import Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5 Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3.
Import Qzebd Qzee5 Qze99 Qz11a1 Qz11a2 Qz11b1 Qz6a5 Qz55 Qz56 Qz42 Qz2ef.
Import Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330 Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648 Qz64a Qz607 Qz5af Qz64b.
Import Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz673.
Import Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677 Qz6a3 Qz11b2 Qz11b3 Qz678.
Import Qz68e Qz65b Qz671 Qz11b4 Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6.
Import Qz5fa Qzbfc Qz10fa Qz8b8 Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a.
Import Qz6af Qz2be Qz2b6 Qz82 Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655.
Import Qz3b8 Qz32b Qz11b5 Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101.
Import Qz17a Qz17b ProtectedGlobal Qz26 Qz1046 Qz173 Qz3b5 Qz12b Qz656 Qz67b.
Import Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef Qz11b7 Qz380 Qzf7 Qz381.
Import Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da Qz3b2 Qz2c2 Qz3b4.
Import Qz49 Qz4c Qz11b8 Qz11b9 Qz6fe Qz1094 Qz11ba Qz4b7 Qz11bb Qz11bc Qz8bf Qz690.
Import Qz8c0 Qzcb4 Qz6a6 Qz8c5.
Import Qz385 Qz63 Qz6aa Qz9f Qzcb5 Qzcb6 Qzcb7 Qz5ac Qzd5a Qz102e.
Import Qz103a Qzd60 Qzc09 Qz10bf Qz107e Qzd5d Qz10e1 Qze98 Qzd5f Qz10ee Qz1154 Qz1049.
Import Qza1 Qze8d Qz104a Qz471 Qz104b Qz488 Qz107a Qz1052 Qz44a Qz10e6 Qz10d0.
Import Qz1152 Qz1153 Qz10e7 Qz107f Qz107b Qz1055 Qz1079 Qz1076 Qzdc9 Qz1080 Qz1056 Qzf83.
Import Qzcd8 Qzef0 Qzeef Qz87 Qz4e Qz76 Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365.
Import Qz175 Qzd0 Qz393 Qz35d Qz364 Qz65 Qz2 Qz394 Qz395 Qz396.
Import Qz398 Qz38b Qz30a Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f.
Import Qz3a0 Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0.
Import Qz2f1 Qz332 Qz31b Qz2f2 Qz319 Qz454 Qz455 Qz5f9 Qz31a Qz31c Qz31d Qz602.
Import Qz3ac Qz333 Qz3ae Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz3b3 Qz5fb Qz331 Qz5fc.
Import Qz5fd Qz316 Qz3ad Qz1c2 Qz41 Qz5e Qz16 Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69 Qz9a.
Import Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz8c3 Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0.
Import Qz8d5 Qz8d6 Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8dd Qz8de.
Import Qz8f3 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04 Qzc05 Qz61c Qzed2.
Import Qz10e4 Qz11bd Qzdf6 Qz957 Qzaff Qzb00 Qzaea Qz6ac Qz6ad Qz876 Qz877 Qz88f.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz8d4 Qz8cb Qz8ec.
Import Qz8eb Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz883 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81.
Import Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz8f2 Qzc0b Qzd59.
Import Qzcca Qzd4f Qzd52 Qzd5b Qzc07 Qzd5e Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz197.
Import Qzcee Qzd14 Qz8e9 Qzd13 Qzddb Qzd66 Qz1078 Qz1077 Qz1067 Qzcdb Qz107d.
Import Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075 Qzfe2 Qz0 Qz3de Qzcfc.
Import Qzee9 Qzec2 Qzcd5 Qze9c Qzef9 Qzefd Qzefa Qz8c2 Qz8c4.
Import Qz14c Qzf4 Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520.
Import Qz6e7 Qz6ee Qz6ed Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3.
Import Qz51d Qz6f2 Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866.
Import Qz6f4 Qzd83 Qzd85 Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qzea9 Qzeab.
Import Qzeac Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1 Qzebb Qzfda Qz5f7.
Import Qz323 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae Qz104f Qz1050 Qz11be.
Import Qz11bf Qz11c0 Qz11c2 Qz11c4 Qzc0d Qz11c1 Qz11c5 Qz884 Qz6a2 Qz2da Qz2dc.
Import Qz2dd Qz2de Qz2f3 Qz313 Qz314 Qz315 Qz35 Qz324 Qz325 Qz11cd Qz11c8 Qzc76.
Import Qze50 Qz889 Qzc72 Qzc3f Qze2f Qz11ce Qz11d0 Qz11d2 Qz11d1 Qz11d3 Qz11d4 Qz11d5.
Import Qz11d7 Qz11d6 Qz1093 Qz11d8 Qz11d9 Qz11da Qz11db.
Import Qzd5c Qz8b7 Qz11dc.
Import Qz11dd Qz472 Qz118e Qz1b3 Qz1a9 Qz1b0 Qz1b4.
Import Qz11de Qz8c7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Slab equality between two states. *)
Definition slab_kept {F}(lo floor:word 64)(s t:state 64 F):=
forall a:word 64,w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a.

Lemma slab_kept_trans {F} lo floor(s u t:state 64 F):slab_kept lo floor s u ->slab_kept lo floor u t ->slab_kept lo floor s t.
Proof. intros A B a L R;rewrite(B a L R);exact(A a L R). Qed.



(* The three frame shapes of the catalog chain each keep the slab. *)







(* bal_idx_stor and bal_accounts are assigned only by bal_init; the system transaction keeps them. *)
Example system_keeps_builder_globals:
forallb(Qz17c.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name true)after_builder_name(function_body guestFn_process_unchecked_system_transaction)=true /\
keeps_key(strlit "bal_accounts")after_builder_name(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Lemma system_reached_builder_globals {F}(first u:state 64 F)p:
code first=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)first p u ->
FLOOKUP(globals u)(builder_index_name true)=FLOOKUP(globals first)(builder_index_name true) /\
FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals first)(strlit "bal_accounts").
Proof.
intros C At;destruct system_keeps_builder_globals as(E & KI & KA);destruct accounts_key_preserved as(EA & _).
split;[exact(proj2(reached_keeps_key _ _ E _ _ _ _ C KI At))|exact(proj2(reached_keeps_key _ _ EA _ _ _ _ C KA At))].
Qed.
End Qz11df.

Module Qz11e0.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a.
Import Qz9d Qz64 Qz103d Qzf0 Qz73 Qz1c Qz103e Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1045 Qz1044 Qz10f5 Qz105e Qz112f Qz1198 Qz119b.
Import Qz119c Qz119d Qz119e Qzc08 Qzebc Qz68b Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f.
Import Qzeed Qz682 Qze96 Qz675 Qzc06 Qz150 Qz14e Qz683 Qzead Qz151 Qz527 Qz184.
Import Qz189 Qz16b Qz18 Qz10f4 Qzfe7 Qzfe9 Qz1199 Qz1048 Qz112a Qz110e Qz6a4 Qz676.
Import Qz66f Qz672 Qz5ad Qz68f Qz693 Qz5ae Qz5a4 Qz158 Qz119a Qz10f9 Qz662 Qz81.
Import Qze1 Qz5ff Qz1e Qz54 Qz62d Qz640 Qz63e Qz115e Qz11ab.
Import Qz67 Qzc3 Qzfbb Qz67c Qz67e Qz680 Qz11ac Qz11ad Qz11ae Qzefe.
Import Qz64c Qz334 Qz3ab Qzed5 Qz11b0 Qzc Qz10 Qz157 Qz169 Qz167.
Import Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68 Qzde Qz16a Qz86 Qz155 Qz9e.
Import Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187 Qz188 Qz501 Qz502 Qz7 Qz19.
Import Qz503 Qz52f Qz52d Qz521 Qz530 Qz536 Qz53c Qz535 Qz549 Qz54a Qz52e.
Import Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505 Qz528 Qz52c Qz531 Qz51e Qz54c.
Import Qz54d Qz54e Qz54f Qz550 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c Qz582 Qz577 Qz572 Qzec4 Qzec5.
Import Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f Qzed8 Qzec3 Qzebf Qzea5 Qzeda.
Import Qz5a2 Qzedb Qz513 Qz514 Qz552 Qzed9 Qzedc Qzea4.
Import Qz500 Qz166 Qz14b Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164 Qz50e.
Import Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e Qze97 Qzea2 Qzdf2 Qzd65.
Import Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7 Qzd9b Qzec8 Qzed6 Qzed7 Qzedd.
Import Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d Qzee1 Qzeb2 Qzee2 Qz663 Qz66e.
Import Qz11af Qz11a7 Qz58a Qz17f Qz18c Qz590 Qz591 Qz524.
Import Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5 Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3.
Import Qzebd Qzee5 Qze99 Qz11a1 Qz11a2 Qz11b1 Qz6a5 Qz55 Qz56 Qz42 Qz2ef.
Import Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330 Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648 Qz64a Qz607 Qz5af Qz64b.
Import Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz673.
Import Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677 Qz6a3 Qz11b2 Qz11b3 Qz678.
Import Qz68e Qz65b Qz671 Qz11b4 Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6.
Import Qz5fa Qzbfc Qz10fa Qz8b8 Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a.
Import Qz6af Qz2be Qz2b6 Qz82 Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655.
Import Qz3b8 Qz32b Qz11b5 Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101.
Import Qz17a Qz17b ProtectedGlobal Qz26 Qz1046 Qz173 Qz3b5 Qz12b Qz656 Qz67b.
Import Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef Qz11b7 Qz380 Qzf7 Qz381.
Import Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da Qz3b2 Qz2c2 Qz3b4.
Import Qz49 Qz4c Qz11b8 Qz11b9 Qz6fe Qz1094 Qz11ba Qz4b7 Qz11bb Qz11bc Qz8bf Qz690.
Import Qz8c0 Qzcb4 Qz6a6 Qz8c5.
Import Qz385 Qz63 Qz6aa Qz9f Qzcb5 Qzcb6 Qzcb7 Qz5ac Qzd5a Qz102e.
Import Qz103a Qzd60 Qzc09 Qz10bf Qz107e Qzd5d Qz10e1 Qze98 Qzd5f Qz10ee Qz1154 Qz1049.
Import Qza1 Qze8d Qz104a Qz471 Qz104b Qz488 Qz107a Qz1052 Qz44a Qz10e6 Qz10d0.
Import Qz1152 Qz1153 Qz10e7 Qz107f Qz107b Qz1055 Qz1079 Qz1076 Qzdc9 Qz1080 Qz1056 Qzf83.
Import Qzcd8 Qzef0 Qzeef Qz87 Qz4e Qz76 Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365.
Import Qz175 Qzd0 Qz393 Qz35d Qz364 Qz65 Qz2 Qz394 Qz395 Qz396.
Import Qz398 Qz38b Qz30a Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f.
Import Qz3a0 Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0.
Import Qz2f1 Qz332 Qz31b Qz2f2 Qz319 Qz454 Qz455 Qz5f9 Qz31a Qz31c Qz31d Qz602.
Import Qz3ac Qz333 Qz3ae Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz3b3 Qz5fb Qz331 Qz5fc.
Import Qz5fd Qz316 Qz3ad Qz1c2 Qz41 Qz5e Qz16 Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69 Qz9a.
Import Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz8c3 Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0.
Import Qz8d5 Qz8d6 Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8dd Qz8de.
Import Qz8f3 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04 Qzc05 Qz61c Qzed2.
Import Qz10e4 Qz11bd Qzdf6 Qz957 Qzaff Qzb00 Qzaea Qz6ac Qz6ad Qz876 Qz877 Qz88f.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz8d4 Qz8cb Qz8ec.
Import Qz8eb Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz883 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81.
Import Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz8f2 Qzc0b Qzd59.
Import Qzcca Qzd4f Qzd52 Qzd5b Qzc07 Qzd5e Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz197.
Import Qzcee Qzd14 Qz8e9 Qzd13 Qzddb Qzd66 Qz1078 Qz1077 Qz1067 Qzcdb Qz107d.
Import Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075 Qzfe2 Qz0 Qz3de Qzcfc.
Import Qzee9 Qzec2 Qzcd5 Qze9c Qzef9 Qzefd Qzefa Qz8c2 Qz8c4.
Import Qz14c Qzf4 Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520.
Import Qz6e7 Qz6ee Qz6ed Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3.
Import Qz51d Qz6f2 Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866.
Import Qz6f4 Qzd83 Qzd85 Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qzea9 Qzeab.
Import Qzeac Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1 Qzebb Qzfda Qz5f7.
Import Qz323 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae Qz104f Qz1050 Qz11be.
Import Qz11bf Qz11c0 Qz11c2 Qz11c4 Qzc0d Qz11c1 Qz11c5 Qz884 Qz6a2 Qz2da Qz2dc.
Import Qz2dd Qz2de Qz2f3 Qz313 Qz314 Qz315 Qz35 Qz324 Qz325 Qz11cd Qz11c8 Qzc76.
Import Qze50 Qz889 Qzc72 Qzc3f Qze2f Qz11ce Qz11d0 Qz11d2 Qz11d1 Qz11d3 Qz11d4 Qz11d5.
Import Qz11d7 Qz11d6 Qz1093 Qz11d8 Qz11d9 Qz11da Qz11db.
Import Qzd5c Qz8b7 Qz11dc.
Import Qz11dd Qz472 Qz118e Qz1b3 Qz1a9 Qz1b0 Qz1b4.
Import Qz11de Qz8c7.

Import option.

Import Qz11df Qz170 Qzb Qz27 Qz21 Qz28 Qz24 Qz38 Qz13 Qz8 Qza Qz9.
Import Qz25 Qz43 Qz44 Qz66 Qz46 Qz6f Qz72 Qz45 Qz4b Qz52 Qz321 Qz326.
Import Qz327 Qz328 Qz329 Qz2ea Qz3b6 Qz3b9 Qz3bc Qz4a0 Qz2e8 Qz4a1 Qzf5 Qz3bb.
Import Qzaa1 Qz770 Qzab7 Qzab8 Qz288 Qz289 Qz36b Qz36c Qz36a Qz89 Qz1ac.
Import Qz1ab Qz36e Qz371 Qz372 Qz36f Qz373 Qz374 Qz375 Qz376 Qz377 Qz379 Qz37b.
Import Qz37a Qz1fe Qz5b8 Qz6a1 Qz601 Qz606 Qz5bc Qz608 Qz77f Qz7c1 Qz3aa.
Import Qz5fe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* A store at a fixed offset from a local base keeps every word below the base, the locals and
   the globals. *)
Lemma store_below {F}(s t:state 64 F)e v key off base r:
mapped s ->fixed_offset key e=Some off ->has_word s key base ->w2n base+off<dimword 64 ->
evaluate(Store e v,s)=(r,t) ->
locals t=locals s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s /\
forall a,w2n a<w2n base ->memory t a=memory s a.
Proof.
intros M Addr K Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(fixed_address _ _ _ _ _ Addr K)in E.
destruct(eval s v);[|injection E as _ <-;auto 8].
cbn[ValWord]in E;rewrite(proj2 M)in E;destruct(mem_stores _ _ _ _)as[m|]eqn:W;[|injection E as _ <-;auto 8].
injection E as _ <-;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]]].
assert(B:w2n base<=w2n(base+n2w off)%w)by(rewrite frame_slot_offset by lia;lia).
exact(stores_above _ _ _ _ _ B W).
Qed.

Definition setup_from_te:=match function_body guestFn_process_unchecked_system_transaction with
|Seq _(DecCall _ _ _ _ q)=>q|_=>Skip end.



Definition floor_checks p:=check_marks [] p=true /\writes_other_heap p=true /\excludes_site mem_init_mark after_memory_init p=true.
Example te_new_floor:floor_checks(function_body guestFn_te_new).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example msg_new_floor:floor_checks(function_body guestFn_msg_new).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example htab_new_floor:floor_checks(function_body guestFn_htab_new).
Proof. vm_compute;repeat split;reflexivity. Qed.

Section Walk.
Context {F:Type}(x:state 64 F)(lo floor:word 64).
Hypothesis Lo88:88<=w2n lo.

Definition setup_inv(st:state 64 F):=mapped st /\be st=be x /\slab_kept lo floor x st /\allocated_through(w2n floor)(globals st).

Lemma inv_store st u e v key off base r:
setup_inv st ->fixed_offset key e=Some off ->has_word st key base ->w2n floor<=w2n base ->w2n base+off<dimword 64 ->
evaluate(Store e v,st)=(r,u) ->setup_inv u /\locals u=locals st.
Proof.
intros(M & B & Sl & H)Addr K Fl Room Run.
destruct(store_below st u e v key off base r M Addr K Room Run)as(L & G & D & Be & C & Keep).
split;[|exact L].
split;[split;[rewrite C;exact(proj1 M)|rewrite D;exact(proj2 M)]|split;[rewrite Be;exact B|split;[|rewrite G;exact H]]].
intros a A1 A2;rewrite Keep by lia;exact(Sl a A1 A2).
Qed.

(* A te_new / msg_new / htab_new call keeps the invariant; its result lies at or above the floor. *)
Lemma inv_alloc st body ls mid ret:
setup_inv st ->List.In body[function_body guestFn_te_new;function_body guestFn_msg_new;function_body guestFn_htab_new] ->
evaluate(body,set_locals ls(dec_clock st))=(Some(panSem.Return ret),mid) ->
setup_inv mid /\(List.In body[function_body guestFn_te_new;function_body guestFn_msg_new] ->exists m,ret=ValWord m /\w2n floor<=w2n m /\w2n m<=w2n heap_limit).
Proof.
intros(M & B & Sl & (h & Hh & Lo & Hi))In Run.
set(en:=set_locals ls(dec_clock st))in *.
assert(Ce:code en=guest_table)by exact(proj1 M).
assert(Floor:allocated_through(w2n floor)(globals mid)).
{ assert(Chk:floor_checks body)by(destruct In as[<-|[<-|[<-|[]]]];[exact te_new_floor|exact msg_new_floor|exact htab_new_floor]).
destruct Chk as(A1 & A2 & A3).
exact(returning_marked_heap_floor _ en mid _ ret Ce A1 A2 A3(ex_intro _ h(conj Hh(conj Lo Hi)))Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Cm:code mid=guest_table)by exact(proj1(mapped_preserved _ _ _ _ Run M)).
assert(Below:forall a,w2n a+8<=w2n h ->memory mid a=memory en a).
{ pose proof(w2n_lt heap_limit)as HL;change(w2n heap_limit)with 2952790016 in Hi.
destruct In as[<-|[<-|[<-|[]]]].
- destruct(new_environment_heap_prefix en mid ret Ce Run)as(m & Hm & _ & K).
unfold heap_ptr_at in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-.
apply K;change(dimword 64)with 18446744073709551616;lia.
- destruct(new_message_heap_prefix en mid ret Ce Run)as(m & Hm & _ & K).
unfold heap_ptr_at in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-.
apply K;change(dimword 64)with 18446744073709551616;lia.
- exact(constructor_heap_prefix en mid h ret M Hh ltac:(change(w2n heap_limit)with 2952790016;lia) Run). }
split.
- split;[exact(mapped_preserved _ _ _ _ Run M)|split;[rewrite Be;exact B|split;[|exact Floor]]].
intros a A1 A2;rewrite(Below a ltac:(lia));exact(Sl a A1 A2).
- intros Two;clear In.
destruct Two as[<-|[<-|[]]].
+ destruct(new_environment_heap_prefix en mid ret Ce Run)as(m & Hm & -> & _);exists m;split;[reflexivity|].
unfold heap_ptr_at in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-;exact(conj Lo Hi).
+ destruct(new_message_heap_prefix en mid ret Ce Run)as(m & Hm & -> & _);exists m;split;[reflexivity|].
unfold heap_ptr_at in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-;exact(conj Lo Hi).
Qed.
End Walk.

Ltac carry_store st u Lu:=
repeat match goal with H:has_word st ?k ?b |- _ =>
let H':=fresh "W" in assert(H':has_word u k b)by(unfold has_word in *;rewrite Lu;exact H);clear H end.
Ltac carry_bind st pre key:=
repeat match goal with H:has_word st ?k ?b |- _ =>
let H':=fresh "W" in
assert(H':has_word pre k b)by(unfold pre,has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _)as[Bad|_];[discriminate Bad|exact H]);clear H end.

Ltac setup_step x lo floor Lo88:=
lazymatch goal with
| Run:evaluate(Seq(Store(Op asm.Add[Var Local ?k;panLang.Const ?w])?v)?q,?st)=_,At:reached _ _ _ ?st,I:setup_inv x lo floor ?st |- _=>
let u:=fresh "u" in let S:=fresh "S" in let T:=fresh "T" in let Iu:=fresh "I" in let Lu:=fresh "Lu" in
destruct(returning_sequence(Store(Op asm.Add[Var Local k;panLang.Const w])v)q st _ _ eq_refl Run)as(u & S & T);
lazymatch goal with K:has_word st k ?base,B:w2n floor<=w2n ?base /\w2n ?base<=w2n heap_limit |- _=>
destruct(inv_store x lo floor Lo88 st u(Op asm.Add[Var Local k;panLang.Const w])v k(w2n w)base None I eq_refl K(proj1 B)
ltac:(pose proof(proj2 B);change(w2n heap_limit)with 2952790016 in *;rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia)S)as(Iu & Lu) end;
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ S))as At';
carry_store st u Lu;clear I At Run S;rename Iu into I;rename At' into At;rename T into Run
| Run:evaluate(Seq panLang.Skip ?q,?st)=_,At:reached _ _ _ ?st |- _=>
let u:=fresh "u" in let S:=fresh "S" in let T:=fresh "T" in
destruct(returning_sequence panLang.Skip q st _ _ eq_refl Run)as(u & S & T);
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ S))as At';
rewrite evaluate_eqn in S;cbn[evaluate_body]in S;injection S as <-;
clear At Run;rename At' into At;rename T into Run
| Run:evaluate(DecCall ?k _ ?f _ ?q,?st)=_,At:reached _ _ _ ?st,I:setup_inv x lo floor ?st,Fy:state_frame _=state_frame _ |- _=>
lazymatch f with strlit "process_message_call"=>fail | _=>idtac end;
let vs:=fresh "vs" in let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in
let mid:=fresh "mid" in let last:=fresh "last" in
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & v & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl);
rewrite(proj1(proj1 I))in Look;
first[lookup_merge_table_body Look(function_body guestFn_te_new)|lookup_merge_table_body Look(function_body guestFn_msg_new)|
lookup_merge_table_body Look(function_body guestFn_htab_new)];
let bd:=lazymatch type of Get with evaluate(?bd,_)=_=>bd end in
assert(InB:List.In bd[function_body guestFn_te_new;function_body guestFn_msg_new;function_body guestFn_htab_new])by(cbn[List.In];first[left;reflexivity|right;left;reflexivity|right;right;left;reflexivity]);
destruct(inv_alloc x lo floor Lo88 st bd ls mid v I InB Get)as(Imid & Res);clear InB;
let pre:=fresh "pre" in
lazymatch type of Tail with evaluate(_,?pre0)=_=>set(pre:=pre0)in * end;
assert(Ipre:setup_inv x lo floor pre)by exact Imid;
carry_bind st pre k;
first[let mm:=fresh "mm" in destruct(Res ltac:(cbn[List.In];first[left;reflexivity|right;left;reflexivity|right;right;left;reflexivity]))as(mm & -> & Fl & Hl);
let Kn:=fresh "W" in assert(Kn:has_word pre k mm)by(unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity]);
let Bn:=fresh "B" in assert(Bn:w2n floor<=w2n mm /\w2n mm<=w2n heap_limit)by exact(conj Fl Hl);clear Fl Hl|idtac];
pose proof(eq_trans Fy Exit)as Fy';
clear I Imid Res At Run Fy Exit Get Enter Look Args Cl;repeat match goal with H:FLOOKUP guest_table _=Some _ |- _=>clear H end;repeat match goal with p:list(decname*shape) |- _=>clear p end;repeat match goal with h:shape |- _=>clear h end;rename Ipre into I;rename Post into At;rename Tail into Run;rename Fy' into Fy
end.
(* From the te_new binding to the out:=process_message_call binding, the slab is kept and the
   heap stays above the floor. *)
Theorem setup_slab {F}(x y:state 64 F)lo floor rv:
88<=w2n lo ->setup_inv x lo floor x ->
evaluate(setup_from_te,x)=(Some(panSem.Return rv),y) ->
exists c q z,q=system_out_bind /\reached setup_from_te x q c /\setup_inv x lo floor c /\
evaluate(q,c)=(Some(panSem.Return rv),z) /\state_frame y=state_frame z.
Proof.
intros Lo88 I Run.
pose proof(reached_root setup_from_te x)as At.
assert(Fy:state_frame y=state_frame y)by reflexivity.
unfold setup_from_te in At,Run;cbn[function_body guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:setup_inv x lo floor ?c,Fy:state_frame y=state_frame ?zz |- _=>
exists c,q,zz;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|exact Fy]]]] end.
Qed.
End Qz11e0.

Module Qz11e1.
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
Import Qz2ac Qz8c6 Qz6a5 Qz8c5 Qz6a6 Qz6a8 Qz8f.
Definition fresh_tx_call:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition fresh_tx_site(p:prog 64):=match p with panLang.Call _ f []=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example fresh_tx_writers_exclusion:forallb(excluded_entry fresh_tx_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fresh_tx_init_exclusion:forallb(excluded_entry fresh_tx_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fresh_tx_site_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
fresh_tx_site p=true ->reached Qz1e.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach fresh_tx_site init_only fresh_tx_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel fresh_tx_site fresh_tx_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

Theorem fresh_tx_publishes_heap_base {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start fresh_tx_call s ->
evaluate(fresh_tx_call,s)=(None,t) ->
exists base stop,heap_ptr_at s base /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
heap_ptr_at t stop /\aligned 3 stop /\w2n base+72<=w2n stop<=w2n heap_limit /\
records_in_order t base (heap_next base(n2w 72)) stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(fresh_tx_site_heap start s fresh_tx_call M B eq_refl Site) as(base & Ptr & Low & Fit & Al).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some []=Some vs) in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(heap_transaction_record_tables st u base v Ms Ptr (conj Low Fit) Exec) as(Ts & stop & H & A & R & Rows) end.
exists base,stop;split;[exact Ptr|split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]]].
exact(records_ignore_locals u (set_locals(locals s)u) _ _ _ _ eq_refl Rows).
Qed.
End Qz11e1.

Module Qz11e2.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a.
Import Qz9d Qz64 Qz103d Qzf0 Qz73 Qz1c Qz103e Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1045 Qz1044 Qz10f5 Qz105e Qz112f Qz1198 Qz119b.
Import Qz119c Qz119d Qz119e Qzc08 Qzebc Qz68b Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f.
Import Qzeed Qz682 Qze96 Qz675 Qzc06 Qz150 Qz14e Qz683 Qzead Qz151 Qz527 Qz184.
Import Qz189 Qz16b Qz18 Qz10f4 Qzfe7 Qzfe9 Qz1199 Qz1048 Qz112a Qz110e Qz6a4 Qz676.
Import Qz66f Qz672 Qz5ad Qz68f Qz693 Qz5ae Qz5a4 Qz158 Qz119a Qz10f9 Qz662 Qz81.
Import Qze1 Qz5ff Qz1e Qz54 Qz62d Qz640 Qz63e Qz115e Qz11ab.
Import Qz67 Qzc3 Qzfbb Qz67c Qz67e Qz680 Qz11ac Qz11ad Qz11ae Qzefe.
Import Qz64c Qz334 Qz3ab Qzed5 Qz11b0 Qzc Qz10 Qz157 Qz169 Qz167.
Import Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68 Qzde Qz16a Qz86 Qz155 Qz9e.
Import Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187 Qz188 Qz501 Qz502 Qz7 Qz19.
Import Qz503 Qz52f Qz52d Qz521 Qz530 Qz536 Qz53c Qz535 Qz549 Qz54a Qz52e.
Import Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505 Qz528 Qz52c Qz531 Qz51e Qz54c.
Import Qz54d Qz54e Qz54f Qz550 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c Qz582 Qz577 Qz572 Qzec4 Qzec5.
Import Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f Qzed8 Qzec3 Qzebf Qzea5 Qzeda.
Import Qz5a2 Qzedb Qz513 Qz514 Qz552 Qzed9 Qzedc Qzea4.
Import Qz500 Qz166 Qz14b Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164 Qz50e.
Import Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e Qze97 Qzea2 Qzdf2 Qzd65.
Import Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7 Qzd9b Qzec8 Qzed6 Qzed7 Qzedd.
Import Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d Qzee1 Qzeb2 Qzee2 Qz663 Qz66e.
Import Qz11af Qz11a7 Qz58a Qz17f Qz18c Qz590 Qz591 Qz524.
Import Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5 Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3.
Import Qzebd Qzee5 Qze99 Qz11a1 Qz11a2 Qz11b1 Qz6a5 Qz55 Qz56 Qz42 Qz2ef.
Import Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330 Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648 Qz64a Qz607 Qz5af Qz64b.
Import Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz673.
Import Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677 Qz6a3 Qz11b2 Qz11b3 Qz678.
Import Qz68e Qz65b Qz671 Qz11b4 Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6.
Import Qz5fa Qzbfc Qz10fa Qz8b8 Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a.
Import Qz6af Qz2be Qz2b6 Qz82 Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655.
Import Qz3b8 Qz32b Qz11b5 Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101.
Import Qz17a Qz17b ProtectedGlobal Qz26 Qz1046 Qz173 Qz3b5 Qz12b Qz656 Qz67b.
Import Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef Qz11b7 Qz380 Qzf7 Qz381.
Import Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da Qz3b2 Qz2c2 Qz3b4.
Import Qz49 Qz4c Qz11b8 Qz11b9 Qz6fe Qz1094 Qz11ba Qz4b7 Qz11bb Qz11bc Qz8bf Qz690.
Import Qz8c0 Qzcb4 Qz6a6 Qz8c5.
Import Qz385 Qz63 Qz6aa Qz9f Qzcb5 Qzcb6 Qzcb7 Qz5ac Qzd5a Qz102e.
Import Qz103a Qzd60 Qzc09 Qz10bf Qz107e Qzd5d Qz10e1 Qze98 Qzd5f Qz10ee Qz1154 Qz1049.
Import Qza1 Qze8d Qz104a Qz471 Qz104b Qz488 Qz107a Qz1052 Qz44a Qz10e6 Qz10d0.
Import Qz1152 Qz1153 Qz10e7 Qz107f Qz107b Qz1055 Qz1079 Qz1076 Qzdc9 Qz1080 Qz1056 Qzf83.
Import Qzcd8 Qzef0 Qzeef Qz87 Qz4e Qz76 Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365.
Import Qz175 Qzd0 Qz393 Qz35d Qz364 Qz65 Qz2 Qz394 Qz395 Qz396.
Import Qz398 Qz38b Qz30a Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f.
Import Qz3a0 Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0.
Import Qz2f1 Qz332 Qz31b Qz2f2 Qz319 Qz454 Qz455 Qz5f9 Qz31a Qz31c Qz31d Qz602.
Import Qz3ac Qz333 Qz3ae Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz3b3 Qz5fb Qz331 Qz5fc.
Import Qz5fd Qz316 Qz3ad Qz1c2 Qz41 Qz5e Qz16 Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69 Qz9a.
Import Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz8c3 Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0.
Import Qz8d5 Qz8d6 Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8dd Qz8de.
Import Qz8f3 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04 Qzc05 Qz61c Qzed2.
Import Qz10e4 Qz11bd Qzdf6 Qz957 Qzaff Qzb00 Qzaea Qz6ac Qz6ad Qz876 Qz877 Qz88f.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz8d4 Qz8cb Qz8ec.
Import Qz8eb Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz883 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81.
Import Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz8f2 Qzc0b Qzd59.
Import Qzcca Qzd4f Qzd52 Qzd5b Qzc07 Qzd5e Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz197.
Import Qzcee Qzd14 Qz8e9 Qzd13 Qzddb Qzd66 Qz1078 Qz1077 Qz1067 Qzcdb Qz107d.
Import Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075 Qzfe2 Qz0 Qz3de Qzcfc.
Import Qzee9 Qzec2 Qzcd5 Qze9c Qzef9 Qzefd Qzefa Qz8c2 Qz8c4.
Import Qz14c Qzf4 Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520.
Import Qz6e7 Qz6ee Qz6ed Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3.
Import Qz51d Qz6f2 Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866.
Import Qz6f4 Qzd83 Qzd85 Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qzea9 Qzeab.
Import Qzeac Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1 Qzebb Qzfda Qz5f7.
Import Qz323 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae Qz104f Qz1050 Qz11be.
Import Qz11bf Qz11c0 Qz11c2 Qz11c4 Qzc0d Qz11c1 Qz11c5 Qz884 Qz6a2 Qz2da Qz2dc.
Import Qz2dd Qz2de Qz2f3 Qz313 Qz314 Qz315 Qz35 Qz324 Qz325 Qz11cd Qz11c8 Qzc76.
Import Qze50 Qz889 Qzc72 Qzc3f Qze2f Qz11ce Qz11d0 Qz11d2 Qz11d1 Qz11d3 Qz11d4 Qz11d5.
Import Qz11d7 Qz11d6 Qz1093 Qz11d8 Qz11d9 Qz11da Qz11db.
Import Qzd5c Qz8b7 Qz11dc.
Import Qz11dd Qz472 Qz118e Qz1b3 Qz1a9 Qz1b0 Qz1b4.
Import Qz11de Qz8c7.

Import option.

Import Qz11df Qz170 Qzb Qz27 Qz21 Qz28 Qz24 Qz38 Qz13 Qz8 Qza Qz9.
Import Qz25 Qz43 Qz44 Qz66 Qz46 Qz6f Qz72 Qz45 Qz4b Qz52 Qz321 Qz326.
Import Qz327 Qz328 Qz329 Qz2ea Qz3b6 Qz3b9 Qz3bc Qz4a0 Qz2e8 Qz4a1 Qzf5 Qz3bb.
Import Qzaa1 Qz770 Qzab7 Qzab8 Qz288 Qz289 Qz36b Qz36c Qz36a Qz89 Qz1ac.
Import Qz1ab Qz36e Qz371 Qz372 Qz36f Qz373 Qz374 Qz375 Qz376 Qz377 Qz379 Qz37b.
Import Qz37a Qz1fe Qz5b8 Qz6a1 Qz601 Qz606 Qz5bc Qz608 Qz77f Qz7c1 Qz3aa.
Import Qz5fe.
Import Qz11e0 Qz8c6 Qz11e1.
Import Qz8c9 Qz8ca Qza9d Qza9e Qza9f Qzcd9 Qzcdd Qzce0.
Import Qzd63 Qzcde Qz4f5 Qz906 Qzcdf Qzceb Qzce5 Qzded Qzad2.
Import Qzdee Qzdef Qzdf0 Qzdf1 Qz1196.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* After state_fresh_tx, the block/transaction tables are separated from the whole builder arena
   [builder,tx), where builder is the base of the bal_init tables (from prepared_block_tables). *)
Theorem fresh_arena_tables {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
prepared_block_tables s bs pl rows n bo arr ->
exists builder buf tx log,initialized_builder_tables s builder buf builder_rows /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\w2n arr+128<=w2n builder /\w2n buf+64<=w2n tx /\
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderArena builder).
Proof.
intros M Base At Prior Saved Cut Run B0 Bs (hp & log & builder & buf & old & H & J & Buf & Builders & ArrBuilder & Space & Bind & Group & Unique & Bounds).
destruct(fresh_call_block_frame start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & (Bg & Dom & Byte & Cells)).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(record_instances t hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)
as(fresh & Slots & Layout).
exists builder,buf,hp,log;split;[exact Builders|split;[exact Buf|split;[exact ArrBuilder|split;[exact Space|]]]].
exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[rewrite Bg;exact Bs|split;[exact T|]]]]]]].
split;[apply(block_bindings_older s t bs hp old ltac:(unfold sourceBase in B0;lia) BsFit Dom Cells Bind)|split;[exact Slots|]].
split;[exact(transaction_addresses_distinct s t hp stop _ old fresh Group Unique ltac:(lia) Layout)|].
split.
- apply(extend_by_transaction s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
- intros b len [O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.

(* get_code keeps the slab: the builder arena region of the active tables contains it, and it lies
   above the storage-key buffer. *)
Theorem get_code_slab {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(lo floor:word 64):
let key:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderArena builder) ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->
w2n key+64<=w2n builder ->w2n builder<=w2n lo ->w2n floor<=w2n tx ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->slab_kept lo floor s t.
Proof.
intros key M G K KLo KHi KB BL FT Run a A1 A2;subst key.
apply(active_code_region_operand s t bs pl rows n bo arr tx log(BuilderArena builder)ret a M G K KLo KHi Run builder(w2n tx-w2n builder)).
- unfold withdrawal_block_regions;right;right;right;right;left;split;reflexivity.
- unfold contained_word;lia.
- right;lia.
Qed.
End Qz11e2.

Module Qz11e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz7 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Import Qzd60 Qzd5e Qzd5d Qz670.
Import Qz1191.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (Qz1191.active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).
Theorem active_catalog_optional_account_regions {F}(s t:state 64 F) addr rv (observe:state 64 F->Prop):
(forall x y,(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx b len ->contained_word b len a ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->active_catalog y /\observe y).
{ intros x y block Map (Tables & Catalog) SeenX Addr Mark.
destruct(catalog_address_read_mark_and_regions x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm (AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
destruct(returning_sequence(catalog_read_mark true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me (AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ Returned))as Before.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit (AtFrame u' before Before Ut)(Frames u' before Before SeenU') End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.

Theorem output_active_catalog_optional_regions input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out opt s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall x y,(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx b len ->contained_word b len a ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(active_catalog_optional_account_regions s t addr rv observe Preserve
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Seen Lo Hi A);[|exact Run].
intros en last v Here (Group & Catalog) SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here (conj Group Catalog) Ct' End SeenEn)].
split.
- exact(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0 & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions).
assert(Geo:forall b len,directory_read_piece en h0 directory parts records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top & Grow & Final & Snapshot & _).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End Qz11e3.

Module Qz11e4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz64 Qz1190 Qz118b Qz117f Qz1182 Qzddd Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Import Qzd60 Qzd5e Qzd5d Qz670.
Import Qz11e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).

Theorem output_active_catalog_account_regions input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall x y,(forall base len a,plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx base len ->contained_word base len a ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_get_account) s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros base len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site,Witness.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(output_active_catalog_optional_regions bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere (AtFrame s en eq_refl W) CatalogFloor Front Lo Hi eq_refl U P
Preserve (Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At)) Get TimeZ)as(Z & SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(declaration_base _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(returning_empty_account_catalog start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root
(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _ & _ & _ & _ & _ & _ & Range).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia) Call)as(top & Fr & _).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros base len a R [Low HighWord];destruct(Range _ _ R)as(Bottom & _ & Ceiling);exact(Keep a ltac:(lia)).
Qed.
End ActiveAccountLookup.
End Qz11e4.

Module Qz11e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1195 Qz1196 Qz115c Qz116d Qz1136 Qzcca Qz6ad Qz876 Qz6ac Qz17c Qzccc Qz10aa Qzd51 Qz1197 Qz32a Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Lemma output_storage_key_binding input ctxt s0 k out p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out p s ->installed_key_address s.
Proof.
intros D start Out Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad Out)as(q & st & Mark & Visit & Tail).
pose proof(reached_selected tail_marker _ _ _ _ C Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & Sk).
pose proof(reached_trans _ _ _ _ _ _ Tail Site)as Full.
pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keys & _).
exists bs;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 Qzccc.block_pointer_after_init) _ _ _ _ Cs
(proj2 Qzccc.block_pointer_after_init) Full));exact B.
- rewrite(proj2(reached_keeps_key _ _ Keys _ _ _ _ Cs Stable Full));exact Sk.
Qed.

Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem output_active_catalog_get_code_and_words input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out code_body s ->
active_catalog s ->evaluate(code_body,s)=(Some(panSem.Return rv),t) ->active_catalog t /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros D start Out Site (Group & Catalog) Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
pose proof Regions as(_ & _ & _ & _ & Code).
destruct(catalog_indexed_get_code s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia) ltac:(lia) KeyEarly (proj1 Code)(proj2 Code)Run)
as(top & more & Grow & Growth & Final & New & Group' & Index' & _).
split.
2:{ intros a Low Early;exact(active_code_operand s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia) ltac:(lia) Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,catalog_protected_region parts records zones b n ->catalog_protected_region more records zones b n).
{ intros b n ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.

Theorem output_active_catalog_get_code input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out code_body s ->
active_catalog s ->evaluate(code_body,s)=(Some(panSem.Return rv),t) ->active_catalog t.
Proof.
intros D start Out Site Catalog Run.
exact(proj1(output_active_catalog_get_code_and_words input ctxt s0 k out s t rv D Out Site Catalog Run)).
Qed.

Theorem output_active_catalog_ext_code_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_ext_code_of) s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(output_active_catalog_account_observe bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out (reached_trans _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C) Bound Front Lo Near eq_refl U P Preserve (Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At)) Get TimeMid)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
destruct(output_active_catalog_get_code_and_words input ctxt s0 k out code_entry post v D Out
(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid) CodeRun)as(Done & Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

Theorem output_active_catalog_ext_code input ctxt s0 k out s t addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Run Time.
exact(proj1(output_active_catalog_ext_code_observe input ctxt s0 k out s t addr lower rv (fun _=>True)
D Out Site C Bound Front Lo Near Addr U P (fun _ _ _ H=>H) I (fun _ _ _ _ _ _ _ H=>H) Run Time)).
Qed.
End ExternalCode.
End Qz11e5.

Module Qz11e6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1195 Qz1196 Qz115c Qz116d Qz1136 Qzcca Qz6ad Qz876 Qz6ac Qz17c Qzccc Qz10aa Qzd51 Qz1197 Qz32a Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Import Qzd5d Qz670.
Import Qz11e4 Qz11e5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem output_active_catalog_get_code_and_regions input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out code_body s ->
active_catalog s ->evaluate(code_body,s)=(Some(panSem.Return rv),t) ->active_catalog t /\
(forall base len a,withdrawal_block_regions bs pl rows count log bo arr builder tx base len ->contained_word base len a ->
(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->memory t a=memory s a).
Proof.
intros D start Out Site (Group & Catalog) Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
pose proof Regions as(_ & _ & _ & _ & Code).
destruct(catalog_indexed_get_code s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia) ltac:(lia) KeyEarly (proj1 Code)(proj2 Code)Run)
as(top & more & Grow & Growth & Final & New & Group' & Index' & _).
split.
2:{ intros base len a Region Own Apart;exact(active_code_region_operand s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia) ltac:(lia) Run base len Region Own Apart). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,catalog_protected_region parts records zones b n ->catalog_protected_region more records zones b n).
{ intros b n ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.

Theorem output_active_catalog_ext_code_regions input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall x y,(forall base len a,withdrawal_block_regions bs pl rows count log bo arr builder tx base len ->contained_word base len a ->
(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_ext_code_of) s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros base len a _ _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(output_active_catalog_account_regions bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out (reached_trans _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C) Bound Front Lo Near eq_refl U P (fun x y Keep=>Preserve x y (fun base len a R W _=>Keep base len a (or_introl R) W)) (Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At)) Get TimeMid)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
destruct(output_active_catalog_get_code_and_regions input ctxt s0 k out code_entry post v D Out
(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid) CodeRun)as(Done & Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

End ExternalCode.
End Qz11e6.

Module Qz11e7.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a.
Import Qz9d Qz64 Qz103d Qzf0 Qz73 Qz1c Qz103e Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1045 Qz1044 Qz10f5 Qz105e Qz112f Qz1198 Qz119b.
Import Qz119c Qz119d Qz119e Qzc08 Qzebc Qz68b Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f.
Import Qzeed Qz682 Qze96 Qz675 Qzc06 Qz150 Qz14e Qz683 Qzead Qz151 Qz527 Qz184.
Import Qz189 Qz16b Qz18 Qz10f4 Qzfe7 Qzfe9 Qz1199 Qz1048 Qz112a Qz110e Qz6a4 Qz676.
Import Qz66f Qz672 Qz5ad Qz68f Qz693 Qz5ae Qz5a4 Qz158 Qz119a Qz10f9 Qz662 Qz81.
Import Qze1 Qz5ff Qz1e Qz54 Qz62d Qz640 Qz63e Qz115e Qz11ab.
Import Qz67 Qzc3 Qzfbb Qz67c Qz67e Qz680 Qz11ac Qz11ad Qz11ae Qzefe.
Import Qz64c Qz334 Qz3ab Qzed5 Qz11b0 Qzc Qz10 Qz157 Qz169 Qz167.
Import Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68 Qzde Qz16a Qz86 Qz155 Qz9e.
Import Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187 Qz188 Qz501 Qz502 Qz7 Qz19.
Import Qz503 Qz52f Qz52d Qz521 Qz530 Qz536 Qz53c Qz535 Qz549 Qz54a Qz52e.
Import Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505 Qz528 Qz52c Qz531 Qz51e Qz54c.
Import Qz54d Qz54e Qz54f Qz550 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c Qz582 Qz577 Qz572 Qzec4 Qzec5.
Import Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f Qzed8 Qzec3 Qzebf Qzea5 Qzeda.
Import Qz5a2 Qzedb Qz513 Qz514 Qz552 Qzed9 Qzedc Qzea4.
Import Qz500 Qz166 Qz14b Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164 Qz50e.
Import Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e Qze97 Qzea2 Qzdf2 Qzd65.
Import Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7 Qzd9b Qzec8 Qzed6 Qzed7 Qzedd.
Import Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d Qzee1 Qzeb2 Qzee2 Qz663 Qz66e.
Import Qz11af Qz11a7 Qz58a Qz17f Qz18c Qz590 Qz591 Qz524.
Import Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5 Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3.
Import Qzebd Qzee5 Qze99 Qz11a1 Qz11a2 Qz11b1 Qz6a5 Qz55 Qz56 Qz42 Qz2ef.
Import Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330 Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648 Qz64a Qz607 Qz5af Qz64b.
Import Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz673.
Import Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677 Qz6a3 Qz11b2 Qz11b3 Qz678.
Import Qz68e Qz65b Qz671 Qz11b4 Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6.
Import Qz5fa Qzbfc Qz10fa Qz8b8 Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a.
Import Qz6af Qz2be Qz2b6 Qz82 Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655.
Import Qz3b8 Qz32b Qz11b5 Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101.
Import Qz17a Qz17b ProtectedGlobal Qz26 Qz1046 Qz173 Qz3b5 Qz12b Qz656 Qz67b.
Import Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef Qz11b7 Qz380 Qzf7 Qz381.
Import Qz2e0 Qzdf Qz3af Qz3b0 Qz382 Qz3b1 Qz320 Qze0 Qz1da Qz3b2 Qz2c2 Qz3b4.
Import Qz49 Qz4c Qz11b8 Qz11b9 Qz6fe Qz1094 Qz11ba Qz4b7 Qz11bb Qz11bc Qz8bf Qz690.
Import Qz8c0 Qzcb4 Qz6a6 Qz8c5.
Import Qz385 Qz63 Qz6aa Qz9f Qzcb5 Qzcb6 Qzcb7 Qz5ac Qzd5a Qz102e.
Import Qz103a Qzd60 Qzc09 Qz10bf Qz107e Qzd5d Qz10e1 Qze98 Qzd5f Qz10ee Qz1154 Qz1049.
Import Qza1 Qze8d Qz104a Qz471 Qz104b Qz488 Qz107a Qz1052 Qz44a Qz10e6 Qz10d0.
Import Qz1152 Qz1153 Qz10e7 Qz107f Qz107b Qz1055 Qz1079 Qz1076 Qzdc9 Qz1080 Qz1056 Qzf83.
Import Qzcd8 Qzef0 Qzeef Qz87 Qz4e Qz76 Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365.
Import Qz175 Qzd0 Qz393 Qz35d Qz364 Qz65 Qz2 Qz394 Qz395 Qz396.
Import Qz398 Qz38b Qz30a Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e Qz39f.
Import Qz3a0 Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz2b5 Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0.
Import Qz2f1 Qz332 Qz31b Qz2f2 Qz319 Qz454 Qz455 Qz5f9 Qz31a Qz31c Qz31d Qz602.
Import Qz3ac Qz333 Qz3ae Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz3b3 Qz5fb Qz331 Qz5fc.
Import Qz5fd Qz316 Qz3ad Qz1c2 Qz41 Qz5e Qz16 Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69 Qz9a.
Import Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz8c3 Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0.
Import Qz8d5 Qz8d6 Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8dd Qz8de.
Import Qz8f3 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04 Qzc05 Qz61c Qzed2.
Import Qz10e4 Qz11bd Qzdf6 Qz957 Qzaff Qzb00 Qzaea Qz6ac Qz6ad Qz876 Qz877 Qz88f.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz8d4 Qz8cb Qz8ec.
Import Qz8eb Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz883 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81.
Import Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz8f2 Qzc0b Qzd59.
Import Qzcca Qzd4f Qzd52 Qzd5b Qzc07 Qzd5e Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz197.
Import Qzcee Qzd14 Qz8e9 Qzd13 Qzddb Qzd66 Qz1078 Qz1077 Qz1067 Qzcdb Qz107d.
Import Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075 Qzfe2 Qz0 Qz3de Qzcfc.
Import Qzee9 Qzec2 Qzcd5 Qze9c Qzef9 Qzefd Qzefa Qz8c2 Qz8c4.
Import Qz14c Qzf4 Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520.
Import Qz6e7 Qz6ee Qz6ed Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3.
Import Qz51d Qz6f2 Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866.
Import Qz6f4 Qzd83 Qzd85 Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qzea9 Qzeab.
Import Qzeac Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1 Qzebb Qzfda Qz5f7.
Import Qz323 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae Qz104f Qz1050 Qz11be.
Import Qz11bf Qz11c0 Qz11c2 Qz11c4 Qzc0d Qz11c1 Qz11c5 Qz884 Qz6a2 Qz2da Qz2dc.
Import Qz2dd Qz2de Qz2f3 Qz313 Qz314 Qz315 Qz35 Qz324 Qz325 Qz11cd Qz11c8 Qzc76.
Import Qze50 Qz889 Qzc72 Qzc3f Qze2f Qz11ce Qz11d0 Qz11d2 Qz11d1 Qz11d3 Qz11d4 Qz11d5.
Import Qz11d7 Qz11d6 Qz1093 Qz11d8 Qz11d9 Qz11da Qz11db.
Import Qzd5c Qz8b7 Qz11dc.
Import Qz11dd Qz472 Qz118e Qz1b3 Qz1a9 Qz1b0 Qz1b4.
Import Qz11de Qz8c7.

Import option.

Import Qz11df Qz170 Qzb Qz27 Qz21 Qz28 Qz24 Qz38 Qz13 Qz8 Qza Qz9.
Import Qz25 Qz43 Qz44 Qz66 Qz46 Qz6f Qz72 Qz45 Qz4b Qz52 Qz321 Qz326.
Import Qz327 Qz328 Qz329 Qz2ea Qz3b6 Qz3b9 Qz3bc Qz4a0 Qz2e8 Qz4a1 Qzf5 Qz3bb.
Import Qzaa1 Qz770 Qzab7 Qzab8 Qz288 Qz289 Qz36b Qz36c Qz36a Qz89 Qz1ac.
Import Qz1ab Qz36e Qz371 Qz372 Qz36f Qz373 Qz374 Qz375 Qz376 Qz377 Qz379 Qz37b.
Import Qz37a Qz1fe Qz5b8 Qz6a1 Qz601 Qz606 Qz5bc Qz608 Qz77f Qz7c1 Qz3aa.
Import Qz5fe.
Import Qz11e0 Qz8c6 Qz11e1.
Import Qz8c9 Qz8ca Qza9d Qza9e Qza9f Qzcd9 Qzcdd Qzce0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* The three named fragment obligations of the first-beacon slab path. *)
Definition slab_step_ok {F}(root:prog 64)(start base:state 64 F)lo floor(p:prog 64):=
forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->setup_inv base lo floor s ->setup_inv base lo floor t.
Definition slab_callee_ok {F}(root:prog 64)(start base:state 64 F)lo floor f:=
forall(vs:list(panSem.v 64))b ls rt e z v,lookup_code guest_table f vs=Some(b,(ls,rt)) ->reached root start b e ->
evaluate(b,e)=(Some(panSem.Return v),z) ->setup_inv base lo floor e ->setup_inv base lo floor z.

Lemma setup_inv_frame {F}(base s t:state 64 F)lo floor:state_frame t=state_frame s ->setup_inv base lo floor s ->setup_inv base lo floor t.
Proof.
intros Fr(M & B & Sl & H);split;[|split;[|split]].
- split;[change(code(state_frame t)=guest_table);rewrite Fr;exact(proj1 M)|change(memaddrs(state_frame t)=ordinaryDomain);rewrite Fr;exact(proj2 M)].
- change(be(state_frame t)=be base);rewrite Fr;exact B.
- intros a A1 A2;change(memory(state_frame t)a=memory base a);rewrite Fr;exact(Sl a A1 A2).
- change(allocated_through(w2n floor)(globals(state_frame t)));rewrite Fr;exact H.
Qed.
Lemma setup_inv_rebase {F}(base mid s:state 64 F)lo floor:setup_inv base lo floor mid ->setup_inv mid lo floor s ->setup_inv base lo floor s.
Proof.
intros(_ & B1 & S1 & _)(M & B2 & S2 & H);split;[exact M|split;[congruence|split;[|exact H]]].
intros a A1 A2;rewrite(S2 a A1 A2);exact(S1 a A1 A2).
Qed.
Lemma setup_inv_base {F}(s:state 64 F)lo floor base:setup_inv base lo floor s ->setup_inv s lo floor s.
Proof. intros(M & _ & _ & H);split;[exact M|split;[reflexivity|split;[intros a _ _;reflexivity|exact H]]]. Qed.

(* From the system transaction entry to system_incorporate_then_mark, the slab is kept, given
   the state_fresh_tx step, the ext_code_of callee and the process_message_call callee. *)



Example fresh_tx_floor:floor_checks(function_body guestFn_state_fresh_tx).
Proof. vm_compute;repeat split;reflexivity. Qed.

(* (O1a) discharged: state_fresh_tx keeps the slab (older words below its entry heap) and the
   heap floor. *)
Theorem fresh_tx_slab_ok {F}(start first:state 64 F)lower lo floor:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start sys_body first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall s,reached sys_body first fresh_tx_call s ->lower<=clock s) ->88<=w2n lo ->
slab_step_ok sys_body first first lo floor fresh_tx_call.
Proof.
intros M Base Root U P Time Lo88 s t At Run I.
pose proof I as(Ms & B & Sl & (h & Hh & FlH & HiH)).
destruct(fresh_call_block_frame start s t lower M Base(reached_trans _ _ _ _ _ _ Root At)U P(Time s At)Run)
as(base & Hb & _ & (_ & Dom & Be & Older)).
unfold heap_ptr_at in Hb;rewrite Hh in Hb;injection Hb as <-.
destruct(returning_local_call s t None _ _ Run)as(body & ls & sh & ret & u & Entry & Body & Fr & _).
pose proof Entry as(vs & _ & Look & _).
assert(Decl:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct fresh_tx_floor as(C1 & C2 & C3).
change(evaluate(function_body guestFn_state_fresh_tx,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u))in Body.
pose proof(returning_marked_heap_floor(function_body guestFn_state_fresh_tx)(set_locals ls(dec_clock s))u _ ret(proj1 Ms)C1 C2 C3(ex_intro _ h(conj Hh(conj FlH HiH)))Body)as Hu.
split;[|split;[rewrite Be;exact B|split]].
- split;[change(code(state_frame t)=guest_table);rewrite Fr;exact(proj1(mapped_preserved _ _ _ _ Body Ms))|rewrite Dom;exact(proj2 Ms)].
- intros a A1 A2;rewrite(Older a ltac:(lia)ltac:(lia));exact(Sl a A1 A2).
- change(allocated_through(w2n floor)(globals(state_frame t)));rewrite Fr;exact Hu.
Qed.
End Qz11e7.

Module Qz11e8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1195 Qz1196 Qz115c Qz116d Qz1136 Qzcca Qz6ad Qz876 Qz6ac Qz17c Qzccc Qz10aa Qzd51 Qz1197 Qz32a Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Import Qzd60 Qzd5e Qzd5d Qz670.
Import Qzd71 Qz8c5 Qz6aa Qz6a5 Qzc0c.
Import Qzddd Qze30 Qzf34 Qz11df Qz11e2.
Import Parameters.
Import SourceSemantics.
Import Base.
Import Qz118f Qz8f Qzd4 Qzc08 Qz184 Qz662 Qz7 Qz11e3 Qz957 Qzaff Qz4a Qzb00.
Import Qzaea Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab.
Import Qz333 Qz3ac ProtectedGlobal Qz628 Qz318 Qz877 Qz32b Qz330 Qz88f Qz173 Qz55 Qz8c.
Import Qz4ff Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz453 Qz8d4 Qz6a4 Qz6a6 Qz64a Qz44a Qz874 Qz8cb Qz8dd Qz676.
Import Qz8de Qz67 Qz8ec Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03.
Import Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53.
Import Qzc54 Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf.
Import Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzcb7 Qzd5a Qzd4f Qzd52 Qzc09.
Import Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f.
Import Qz64 Qz11e4 Qz11e5 Qz11e6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

(* Builder-generic twins of the catalog account frames: the same read-mark, block lookup and
   empty-account steps, carrying only the active block/transaction tables so that the system
   entry (arena builder, no catalog yet) can use them. *)
Section ArenaAccount.
Context (bs pl rows count bo arr tx log:word64)(builder:builder_region).
Local Definition act {F}(s:state 64 F):=active_block_transaction_tables s bs pl rows count bo arr tx log builder.
Local Abbreviation owns:=(plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).

Lemma act_frame {F}(s t:state 64 F):state_frame t=state_frame s ->act s ->act t.
Proof.
intros Fr G;change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Fr;exact G.
Qed.

Theorem arena_read_mark {F}(s t:state 64 F)(block:bool) addr:
mapped s ->act s ->96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
act t /\(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M Group Lo Near Addr Run.
set(row:=if block then account_index_table else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[account_index_table] else tx_rows).
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,leaf_table_slot s base(record_offset row)(table_address r)).
{ destruct block;cbn[base specs]in *.
- destruct(row_binding_member s bs _ _ row Bl Member)as(xs & r & ys & _ & S & _);exists r;exact S.
- destruct(row_binding_member s tx _ _ row Tr Member)as(xs & r & ys & _ & S & _);exists r;exact S. }
destruct Selected as(r & Slot).
assert(Dest:eval s(writer_field kind)=Some(ValWord(table_address r))).
{ destruct block;cbn[kind base row]in *.
- exact(withdrawal_field_value s "bs" bs 72 (table_address r) Bs Slot).
- exact(withdrawal_field_value s "ts" tx 8 (table_address r) Ts Slot). }
change(evaluate(withdrawal_write_call kind (Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=function_body guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ge:active_block_transaction_tables en bs pl rows count bo arr tx log builder)by(exact Group).
assert(De:gas_cell en base(record_offset row)=Word(table_address r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a In;rewrite Width in In.
refine(preblock_query_covered bs pl rows count log bo arr builder tx addr 20 ltac:(lia)
Near ltac:(pose proof(w2n_lt hp);lia) a In). }
assert(Tab:has_word en(strlit "t")(table_address r))by(destruct block;reflexivity).
assert(K:has_word en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:has_word en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(active_record_set en last bs pl rows count bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Keep).
split;[exact Tables|exact Keep].
Qed.

Theorem arena_optional_regions {F}(s t:state 64 F) addr rv (observe:state 64 F->Prop):
(forall x y,(forall b len a,owns b len ->contained_word b len a ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->act s ->observe s ->96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->act en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->act last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->act t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->act x ->observe x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->act y /\observe y).
{ intros x y block Map Tables SeenX Addr Mark.
destruct(arena_read_mark x y block addr Map Tables Lo Hi Addr Mark)as(New & Keep).
exact(conj New(Preserve x y Keep SeenX)). }
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(act_frame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm (act_frame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(act_frame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
destruct(returning_sequence(catalog_read_mark true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me (act_frame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ Returned))as Before.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit (act_frame u' before Before Ut)(Frames u' before Before SeenU') End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(act_frame last t Result Done)(Frames last t Result SeenLast)).
Qed.

Theorem arena_account_regions {F}(start s t:state 64 F) addr rv (observe:state 64 F->Prop):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
act s ->w2n sponge_frontier<=w2n bs ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall x y,(forall b len a,owns b len ->contained_word b len a ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(function_body guestFn_get_account)s after_block_read en ->act en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->act last /\observe last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->act t /\observe t.
Proof.
intros M Base Site W Front Lo Hi A Preserve Seen Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite get_account_shape in Run,Site,Witness.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:clock t<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ Ms Here)).
assert(Wit:forall u last r,reached opt en after_block_read u ->act u ->observe u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),last) ->clock z<=clock last ->act last /\observe last).
{ intros u last r At Au Ou Ev Tm;apply(Witness u last r(reached_trans _ _ _ _ _ _ Here At)Au Ou Ev);lia. }
destruct(arena_optional_regions en z addr v observe Preserve Me(act_frame s en eq_refl W)(Frames s en eq_refl Seen)Lo Hi eq_refl Wit Get)as(Z & SeenZ).
pose proof(act_frame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(act_frame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Qz1e.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof B as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _ & _ & _ & _ & _ & _ & Range).
destruct(returning_empty_account_heap_frame start b mid hp M Base E Ptr Align High ltac:(lia) Call)as(top & Fr & _).
split.
- apply(act_frame mid t Result);exact(frame_block_tables b mid bs pl rows count bo arr tx log builder hp top B Fr).
- apply(Frames mid t Result).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros base len a R [Low HighWord];destruct(Range _ _ R)as(Bottom & _ & Ceiling);exact(Keep a ltac:(lia)).
Qed.
End ArenaAccount.

Import Qzc54 Qz11e0 Qz11e7 Qzd13.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:=(function_body guestFn_ext_code_of).

Example ext_code_floor:floor_checks ext_body.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* ext_code_of at the system entry keeps the slab [lo,floor) above the arena builder base:
   the account reads and get_code write only table records below it or the key buffer, and the
   witness lookup writes only above the entry heap. *)
Theorem arena_ext_code_slab input ctxt s0 k first e z lower bs pl rows n bo arr tx log bld addr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sys_body first ->reached sys_body first ext_body e ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderArena bld) ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n bld ->
w2n bld<=w2n lo ->w2n floor<=w2n tx ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word e(strlit "addr")addr ->
evaluate(ext_body,e)=(Some(panSem.Return rv),z) ->lower<=clock z ->slab_kept lo floor e z.
Proof.
intros D start Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
assert(Preserve:forall x y:state 64 HostMemory.HostMemory,
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderArena bld)tx)tx b len ->contained_word b len a ->memory y a=memory x a) ->
slab_kept lo floor e x ->slab_kept lo floor e y).
{ intros x y Keep Sx a A1 A2;rewrite(Keep bld(w2n tx-w2n bld)a);[exact(Sx a A1 A2)| |].
- left;unfold withdrawal_block_regions;right;right;right;right;left;split;reflexivity.
- unfold contained_word;lia. }
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ e) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval e)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
assert(Wit:forall en fin v,reached(function_body guestFn_get_account)account_entry after_block_read en ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderArena bld) ->slab_kept lo floor e en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),fin) ->clock mid<=clock fin ->
active_block_transaction_tables fin bs pl rows n bo arr tx log(BuilderArena bld) /\slab_kept lo floor e fin).
{ intros en fin v At Ge Se Ev Tm.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Account At))as Sys.
destruct(initialized_system_nibble_order input ctxt s0 k first after_block_read en D Root Sys)as(owner & nib & Bq & NibEn & NibFit).
pose proof Ge as(_ & _ & _ & _ & _ & _ & _ & _ & BsG & _);rewrite BsG in Bq;injection Bq as <-.
assert(Startup:FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib)).
{ pose proof(initialized_system_nibble_origin input ctxt s0 k first after_block_read en D Root Sys)as O;rewrite NibEn in O;exact(eq_sym O). }
assert(Low:lower<=clock fin)by lia.
split.
- exact(withdrawal_group_witness_return input ctxt s0 k en fin lower bs pl rows n bo arr tx log(BuilderArena bld)nib v D
(reached_trans _ _ _ _ _ _ Root Sys)NibEn NibFit U P Ge Front Ev Low).
- pose proof Ge as(hp & _ & _ & Ptr & _ & Limit & _ & TxEnd & _).
intros w A1 A2;rewrite<-(Se w A1 A2).
assert(Old:older_witness_word start floor w).
{ split;[lia|split;[lia|exists nib;split;[exact Startup|lia]]]. }
assert(Ceil:w2n floor<=w2n hp)by lia.
exact(returning_witness_keeps_older_word input ctxt s0 k first en fin lower hp floor w v D Root Sys U P Ptr Limit Ceil Old Ev Low). }
destruct(arena_account_regions bs pl rows n bo arr tx log(BuilderArena bld)start account_entry mid addr a(fun x=>slab_kept lo floor e x)
M Base(reached_trans _ _ _ _ _ _ Full Account)G Front Lo Near eq_refl Preserve(fun w _ _=>eq_refl)Wit Get)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(function_body guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
assert(Mc:mapped code_entry)by(exact(path_mapped _ _ _ _ Ms CodeSite)).
assert(Gc:active_block_transaction_tables code_entry bs pl rows n bo arr tx log(BuilderArena bld))
by(exact(act_frame bs pl rows n bo arr tx log(BuilderArena bld)mid code_entry eq_refl Mid)).
destruct(initialized_system_key_address input ctxt s0 k first _ code_entry D Root(reached_trans _ _ _ _ _ _ Site CodeSite))as(bs' & Bs' & Sk).
pose proof Gc as(_ & _ & _ & _ & _ & _ & _ & _ & Bc & _).
rewrite Bc in Bs';injection Bs' as <-.
pose proof(get_code_slab code_entry post bs pl rows n bo arr tx log bld v lo floor Mc Gc Sk KLo KHi KB BL FT CodeRun)as SlabCode.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
intros w A1 A2.
change(memory(state_frame z)w=memory e w);rewrite Final.
change(memory post w=memory e w);rewrite(SlabCode w A1 A2).
exact(SeenMid w A1 A2).
Qed.

(* The same, as a setup invariant step (heap floor through floor_checks). *)
Theorem arena_ext_code_setup input ctxt s0 k first base e z lower bs pl rows n bo arr tx log bld addr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sys_body first ->reached sys_body first ext_body e ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderArena bld) ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n bld ->
w2n bld<=w2n lo ->w2n floor<=w2n tx ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word e(strlit "addr")addr ->
evaluate(ext_body,e)=(Some(panSem.Return rv),z) ->lower<=clock z ->
setup_inv base lo floor e ->setup_inv base lo floor z.
Proof.
intros D start Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time(Me & Be & Sl & Al).
pose proof(arena_ext_code_slab input ctxt s0 k first e z lower bs pl rows n bo arr tx log bld addr rv lo floor
D Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time)as Keep.
destruct ext_code_floor as(C1 & C2 & C3).
split;[exact(mapped_preserved _ _ _ _ Run Me)|split;[rewrite(evaluated_byte_order _ _ _ _ Run);exact Be|split]].
- exact(slab_kept_trans lo floor base e z Sl Keep).
- exact(returning_marked_heap_floor ext_body e z _ rv(proj1 Me)C1 C2 C3 Al Run).
Qed.
End Qz11e8.

Module Qz11e9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import Ast.
Import SourceSemantics Parameters.
Import Qz11e8 Qz11e2 Qz11df Qz11e0 Qz11e7 Qz8c7 Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz8f Qz679 Qz54 Qze3 Qz1e Qz18 Qzbfc Qz1197 Qz5d5 Qz8b8 Qz906 Qz159.
Import Parameters.
Import SourceSemantics.
Import Base.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz6ad Qz876 Qz6ac Qz17c Qzccc.
Import Qz10aa Qzd51 Qz32a Qz1191 Qz1194 Qzab5 Qz109b Qz450 Qz1190 Qz118b Qz117f Qz1182.
Import Qz1180 Qz114a Qz111f Qz1157 Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1c3 Qz23.
Import Qz44f Qz8e9 Qz1181 Qzde2 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz2ac Qzd60.
Import Qz670 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzc0c Qzddd Qze30 Qzf34 Qz118f Qzd4 Qzc08.
Import Qz184 Qz662 Qz7 Qz11e3 Qz957 Qzaff Qz4a Qzb00 Qzaea Qze0 Qz5bf Qz3ad.
Import Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz628.
Import Qz318 Qz877 Qz32b Qz330 Qz88f Qz173 Qz55 Qz8c Qz4ff Qz890 Qz8b9 Qz8d0.
Import Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz4f Qz31e Qz2db Qz453 Qz8d4 Qz6a4.
Import Qz6a6 Qz64a Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz67 Qz8ec Qz8eb Qz8f3.
Import Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908.
Import Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c.
Import Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f Qzc80.
Import Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60.
Import Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20.
Import Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2.
Import Qzc0b Qzd59 Qzd5a Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f.
Import Qzd6f Qz6a8 Qzdda Qz455 Qz319 Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e.
Import Qz927 Qze2f Qz64 Qz11e4 Qz11e5 Qz11e6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:=(function_body guestFn_ext_code_of).

Lemma builder_tables_base {F}(s:state 64 F)a b x y:
initialized_builder_tables s a x builder_rows ->initialized_builder_tables s b y builder_rows ->a=b.
Proof.
cbn[builder_rows initialized_builder_tables].
intros(s1 & G1 & _)(s2 & G2 & _);rewrite G1 in G2;injection G2 as E;exact E.
Qed.

(* (O1b) at its call site: the ext_code_of callee entered right after state_fresh_tx. *)
Definition ext_entry_ok {F}(first:state 64 F)lower lo floor:=
forall m1 vs b ls rt z v,evaluate(fresh_tx_call,first)=(None,m1) ->
extra.OPT_MMAP(eval m1)[Var Local(strlit "target")]=Some vs ->
lookup_code guest_table(strlit "ext_code_of")vs=Some(b,(ls,rt)) ->reached sys_body first b(set_locals ls(dec_clock m1)) ->
evaluate(b,set_locals ls(dec_clock m1))=(Some(panSem.Return v),z) ->lower<=clock z ->
setup_inv first lo floor(set_locals ls(dec_clock m1)) ->setup_inv first lo floor z.

Theorem arena_ext_entry_ok input ctxt s0 k first lower bs pl rows n bo arr target(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sys_body first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock first ->
sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables first bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
initialized_builder_tables first lo floor builder_rows ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->
has_word first(strlit "target")target ->96<=w2n target ->w2n target+20<=w2n bs ->
ext_entry_ok first lower lo floor.
Proof.
intros D start Root U P Time Low Bs Init Front KeyEarly Builder BufG Tg TLo THi m1 vs b ls rt z v Fresh Args Look Enter Run Tz I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
assert(AtF:reached sys_body first fresh_tx_call first)by(exact(reached_child _ _ _ _ _ _(reached_root sys_body first)(seq_left_run _ _ _))).
destruct(fresh_arena_tables start first m1 lower bs pl rows n bo arr M Base(reached_trans _ _ _ _ _ _ Root AtF)U P Time Fresh Low Bs Init)
as(bld & buf & tx & log & Ib & Kb & ArrB & BufTx & G).
pose proof(builder_tables_base first bld lo buf floor Ib Builder)as ->.
rewrite BufG in Kb;injection Kb as <-.
pose proof I as(Me & _).
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs0 & pc0 & ls0 & sh0 & v0 & u0 & _ & _ & _ & _ & Em).
assert(Tm:has_word m1(strlit "target")target)by(unfold has_word;rewrite Em;exact Tg).
change(extra.OPT_MMAP(eval m1)[Var Local(strlit "target")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Tm;rewrite Tm in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(e:=st)in * end.
assert(Ge:active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderArena lo))
by(exact(act_frame bs pl rows n bo arr tx log(BuilderArena lo)m1 e eq_refl G)).
pose proof G as(hp & _ & _ & _ & _ & Limit & BsTx & TxHp & _ & _ & _ & _ & _ & _ & Range).
destruct(Range lo(w2n tx-w2n lo))as(_ & Len & _).
{ left;unfold withdrawal_block_regions;right;right;right;right;left;split;reflexivity. }
assert(KLo:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
exact(arena_ext_code_setup input ctxt s0 k first first e z lower bs pl rows n bo arr tx log lo target v lo floor
D Root Enter U P Ge Front KLo ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) TLo THi eq_refl Run Tz I).
Qed.

(* system_slab_before with (O1b) taken at its call site. *)
Theorem system_slab_before_entry {F}(first fin:state 64 F)lower lo floor rv:
88<=w2n lo ->setup_inv first lo floor first ->lower<=clock fin ->
slab_step_ok sys_body first first lo floor fresh_tx_call ->
ext_entry_ok first lower lo floor ->
slab_callee_ok sys_body first first lo floor(strlit "process_message_call") ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\
setup_inv first lo floor before.
Proof.
intros Lo88 I0 Cut FreshOk ExtOk MsgOk Run.
pose proof(reached_root sys_body first)as At0.
change(evaluate(Seq fresh_tx_call(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]setup_from_te),first)
=(Some(panSem.Return rv),fin))in Run.
destruct(returning_sequence fresh_tx_call _ first fin rv eq_refl Run)as(m1 & F1 & T1).
pose proof(FreshOk first m1(reached_child _ _ _ _ _ _ At0(seq_left_run _ _ _))F1 I0)as I1.
pose proof(reached_child _ _ _ _ _ _ At0(seq_right_run _ _ _ _ F1))as At1.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At1 T1)as(vs & b & ls & rt & v & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1(proj1 I1))in Look.
assert(Tmid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock mid)in Le;lia. }
pose proof(ExtOk m1 vs b ls rt mid v F1 Args Look Enter Get Tmid(setup_inv_frame first m1 _ lo floor eq_refl I1))as I2.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ipre:setup_inv first lo floor pre)by exact(setup_inv_frame first mid pre lo floor eq_refl I2).
destruct(setup_slab pre last lo floor rv Lo88(setup_inv_base pre lo floor first Ipre)Tail)as(c & q & z & -> & AtQ & Ic & RunQ & Fz).
pose proof(setup_inv_rebase first pre c lo floor Ipre Ic)as Ic'.
pose proof(reached_trans _ _ _ _ _ _ Post AtQ)as AtC.
destruct system_binding_shape as(args & Eb);rewrite Eb in AtC,RunQ.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtC RunQ)as(vs2 & b2 & ls2 & rt2 & v2 & mid2 & last2 & Args2 & Look2 & Enter2 & Get2 & Post2 & Tail2 & Exit2 & Cl2).
rewrite(proj1(proj1 Ic'))in Look2.
pose proof(MsgOk vs2 b2 ls2 rt2 _ mid2 v2 Look2 Enter2 Get2(setup_inv_frame first c _ lo floor eq_refl Ic'))as I3.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Ipre2:setup_inv first lo floor pre2)by exact(setup_inv_frame first mid2 pre2 lo floor eq_refl I3).
rewrite system_tail_shape in Tail2,Post2.
destruct(returning_sequence panLang.Skip system_incorporate_then_mark pre2 last2 rv eq_refl Tail2)as(u & Sk & T3).
pose proof(reached_child _ _ _ _ _ _ Post2(seq_right_run _ _ _ _ Sk))as AtB.
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as <-.
exists pre2,last2;split;[exact AtB|split;[exact T3|split;[|exact Ipre2]]].
exact(eq_trans Exit(eq_trans Fz Exit2)).
Qed.

Import Qzde0.

(* (O1a) and (O1b) discharged from the prepared block tables at the system entry; only the
   process_message_call obligation (O2) remains. *)
Theorem system_slab_arena input ctxt s0 k first fin lower bs pl rows n bo arr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sys_body first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables first bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
initialized_builder_tables first lo floor builder_rows ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->
88<=w2n lo ->setup_inv first lo floor first ->
slab_callee_ok sys_body first first lo floor(strlit "process_message_call") ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\
setup_inv first lo floor before.
Proof.
intros D start Root U P Cut Run Low Bs Init Front KeyEarly Builder BufG Lo88 I0 MsgOk.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Tf:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Time:forall s,reached sys_body first fresh_tx_call s ->lower<=clock s).
{ intros s At;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
destruct(evaluate(fresh_tx_call,s))as[r t]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(returning_system_first_group input ctxt s0 k first fin lower bs pl rows n bo arr rv D Root U P Tf Run Low Bs Init)
as(_ & _ & _ & target & _ & _ & _ & _ & Tg & _ & _ & _ & _ & _ & _ & TLo & THi & _).
exact(system_slab_before_entry first fin lower lo floor rv Lo88 I0 Cut
(fresh_tx_slab_ok start first lower lo floor M Base Root U P Time Lo88)
(arena_ext_entry_ok input ctxt s0 k first lower bs pl rows n bo arr target lo floor D Root U P Tf Low Bs Init Front KeyEarly Builder BufG
Tg ltac:(lia) ltac:(lia))
MsgOk Run).
Qed.
End Qz11e9.

Module Qz11ea.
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

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Import Qz3b2 Qz2c2 Qzf0.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892 Qz4f.
Import Qz894 Qz378 Qz62d Qz1e Qz602 Qz3de Qz23 Qz631 Qz630.
Import SourceSemantics Parameters.
Import alignment.
Import Qz3b5 Qz54 Qze1 Qz159 Qz5f9 Qz450 Qz378.
Import ffi.
Import Qz3ba Qz3b8 Qz3b7 Qz895 Qzd76 Qz4a2 Qz4a1 Qz4a6.
Import Qzd77 Qz323 Qzfef Qz31e.
Open Scope N_scope.
Import Qz1002.
Definition selects_deployable(p:prog 64):bool:=match p with
|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "account_deployable")|_=>false end.
Example deployable_paths:mark_paths selects_deployable message_wrapper=[out_path++[seq_first;conditional_yes]].
Proof. vm_compute;reflexivity. Qed.
Theorem wrapper_deployable_unreached {F}(en st:state 64 F) msg ptr p args:
code en=guest_table ->has_word en(strlit "msg")msg ->allocated_region en msg ->
gas_cell en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
top_reached message_wrapper en p st ->calls_here p(strlit "account_deployable")args ->False.
Proof.
intros C Msg Region Cell Low R Here.
destruct(top_follows _ _ _ _ R)as(ds & Fo).
assert(Mk:selects_deployable p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [selects_deployable];apply bool_decide_spec;reflexivity. }
pose proof(mark_paths_sound _ _ _ _(follows_lex _ _ _ _ _ Fo)Mk)as In.
rewrite deployable_paths in In;destruct In as[<-|[]].
change(follows_route(out_path++[seq_first;conditional_yes])route_body en p st)in Fo.
destruct(follows_app _ _ _ _ _ _ Fo)as(b & u & Pre & Rest).
destruct(output_prefix_target en u b msg ptr C Msg Region Cell Pre)as(-> & Mu & Cu & _).
destruct Rest as(b1 & u1 & D1 & C1 & b2 & u2 & D2 & C2 & _).
rewrite(proj2 wrapper_route)in D1,C1;cbn [descend] in D1;injection D1 as <-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exact(proj2 route_parts E)].
cbn [descend] in D2;injection D2 as <-.
destruct(if_child _ _ _ _ _ _ C2)as(w & G & Br & _).
enough(w=n2w 0)by(subst w;exact(proj1 route_parts Br)).
change(eval u(Cmp Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval u message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell u _ 24 v V)as(m & Ptr & Read);unfold has_word in Ptr,Mu;rewrite Mu in Ptr;injection Ptr as <-;rewrite Cu in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
End Qz11ea.

Module Qz11eb.
Import Qz1009.
Import Qz11ea.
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
Import Qzaa9 Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qz3ae Qz17c Qzfdb Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz318 Qz44f Qz4a Qz17b Qz32a Qz23 Qz319 Qz3ac Qz333 Qz3ad Qz31b Qz378 Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz7 Qz414 Qz416 Qz41a Qz18 Qz64a Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qz9d Qzd03 Qz382 Qz5bf Qz5be Qzfe0 Qz2ac Qz5d5 Qz5bd Qz61c Qze1 Qz630 Qz31e Qz5fa Qz81 Qz88f Qz5fc Qz54 Qz55 Qz316 Qz330 Qz5fd Qz64e Qz389 Qz32b Qz329 Qze3 Qze97 Qz62d Qz709 Qz1e Qzaa7 Qz331 Qz600 Qz5ff Qz647 Qz159 Qzff0 Qzfef Qzff1 Qz173 Qz16f Qz17a Qz5bb Qz4f Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c. Open Scope N_scope. Local Opaque evaluate guest_table. Import Qzf1. Import Qz4c Qz42. Import Qz3a0 Qz2b5 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55. Import Qz81 Qze1 Qz17a Qze74 Qz88c. Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qze75 Qzdbc Qz6f5 Qz6b4 Qzf3 Qz1000 Qzfef Qz382.
Import Qz1001.
Import Parameters.
Import Qz1002 Qz4a2 Qz1003.
Open Scope N_scope.
Import Qz1007 Qz450 Qz31b.
Local Opaque guestAst guest_table.


Theorem initialized_entry_message_fields input ctxt s0 k p en m:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) p en ->entry_message_fields en m.
Proof.
intros D R.
pose proof(installed_frame_words input ctxt s0 k _ _ en (strlit "ev") D R ltac:(cbn;tauto))as(ev & Ev).
pose proof(installed_frame_words input ctxt s0 k _ _ en (strlit "cur_cont") D R ltac:(cbn;tauto))as(cont & C).
pose proof(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D R ltac:(cbn;tauto))as(empty & E).
destruct(gas_cell en m 120)as[len]eqn:L;destruct(gas_cell en m 40)as[gas]eqn:G;destruct(gas_cell en m 48)as[bank]eqn:B.
exists len,gas,bank,ev,cont;split;[exact Ev|split;[exact C|split;[exists empty;exact E|auto]]].
Qed.


Import Qz3b7 Qz4a5 Qzd75 Qz54 Qz4a1.
End Qz11eb.

Module Qz11ec.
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

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Import Qz3b2 Qz2c2 Qzf0.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892 Qz4f.
Import Qz894 Qz378 Qz62d Qz1e Qz602 Qz3de Qz23 Qz631 Qz630.
Import SourceSemantics Parameters.
Import alignment.
Import Qz3b5 Qz54 Qze1 Qz159 Qz5f9 Qz450 Qz378.
Import ffi.
Import Qz3ba Qz3b8 Qz3b7 Qz895 Qzd76 Qz4a2 Qz4a1 Qz4a6.
Import Qzd77 Qz323 Qzfef Qz31e.
Open Scope N_scope.
Import Qz1002.
Import Qz11ea Qzff0 Qzfee.
Lemma system_wrapper_process_word {F}(en ret:state 64 F)out cell msg ptr:
mapped en ->has_word en(strlit "msg")msg ->allocated_region en msg ->gas_cell en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) ->w2n cell+8<=w2n out ->w2n out+96<=dimword 64 ->
(forall p st args pc ls sh v u,top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz81.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u cell=memory st cell) ->
memory ret cell=memory en cell.
Proof.
intros M Msg Reg Link Low Run Before Room Process;apply(top_wrapper_word_endpoint en ret out cell M Run Before Room).
intros p st f args pc ls sh v u Kind Path Here Entry Call.
cbn [driver_call List.map List.In] in Kind;destruct Kind as[<-|[<-|[<-|[]]]].
- exfalso;exact(wrapper_deployable_unreached en st msg ptr p args (proj1 M) Msg Reg Link Low Path Here).
- exfalso;exact(wrapper_create_unreached en st msg ptr p args (proj1 M) Msg Reg Link Low Path Here).
- exact(Process _ _ _ _ _ _ _ _ Path Here Entry Call).
Qed.
End Qz11ec.

Module Qz11ed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz11e9 Qz11df Qz11e0 Qz11e7 Qzc54 Qzdfc Qz3b7 Qz382.
Import lemmas.
Import SourceSemantics.
Import asm.
Import Parameters.
Import alignment.
Import Base.
Import Qz1009 Qz11ea Qzaa9 Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3.
Import Qz6fe Qz3ae Qzd4 Qz3 Qz17c Qzfdb Qzcef Qzfdd Qzfde Qz1 Qzbce.
Import Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz318 Qz44f Qz4a Qz17b Qz32a.
Import Qz23 Qz319 Qz3ac Qz333 Qz3ad Qz31b Qz378 Qz31f Qz6ad Qzcfc Qz44a Qz45a.
Import Qzaac Qz3de Qz7 Qz414 Qz416 Qz41a Qz18 Qz64a Qz649 Qz629 Qz627.
Import Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qz9d Qz67 Qzd03 Qz5bf Qz5be Qzfe0.
Import Qz2ac Qz5d5 Qz5bd Qz61c Qze1 Qz630 Qz31e Qz5fa Qz81 Qz88f.
Import Qz5fc Qz54 Qz55 Qz316 Qz330 Qz5fd Qz64e Qz389 Qz32b Qz329 Qze3 Qze97.
Import Qz62d Qz5 Qz709 Qz1e Qzaa7 Qz331 Qz600 Qz5ff Qz647 Qz159 Qzff0.
Import Qzfef Qzff1 Qz173 Qz16f Qz8f Qz17a Qz5bb Qz4f Qz697 Qzcf1 Qzab6.
Import Qzfdc Qzfee Qzfe1 Qz4d Qz8c Qzdd Qzef Qzd0 Qza1 Qzed Qzf0 Qz2c.
Import Qzf1 Qz4c Qz42 Qzf2 Qz3a0 Qz2b5 Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec.
Import Qz3e4 Qze74 Qz88c Qze75 Qzde Qze76 Qze77 Qze78 Qze79 Qze7d Qze7e Qze7f.
Import Qze80 Qze82 Qz60f Qz6b4 Qz2c2 Qz458 Qz456 Qz2df Qz45c Qze83 Qze84 Qze87.
Import Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qzc14 ProtectedGlobal Qz304 Qzfa7 Qze89 Qzfd0 Qzff2.
Import Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qzdbc Qz6f5 Qz1000.
Import Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6 Qz4a5 Qz11eb.
Import Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qze8e Qz11e8 Qz11e2 Qz8c7 Qzcb7 Qzd5d.
Import Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906 Qz1195 Qz1196.
Import Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51 Qz1191 Qz1194.
Import Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157 Qz114e Qzdd7.
Import Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qz1c6 Qzd60 Qz670 Qzd71 Qz8c5 Qz6aa.
Import Qz6a5 Qzc0c Qzddd Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz3ab Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz4f9 Qz3b8.
Import Qzf7 Qz2db Qz453 Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec.
Import Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe.
Import Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c.
Import Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75.
Import Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc.
Import Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21.
Import Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b.
Import Qzd59 Qzd5a Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f.
Import Qz6a8 Qzdda Qz455 Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f.
Import Qz64 Qz11e4 Qz11e5 Qz11e6 Qzde0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Example message_floor:floor_checks message_wrapper.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* The driver residual footprints of process_message for slab words, kept as named obligations. *)
Definition msg_slab_sites {F}(start first:state 64 F)lower(lo floor:word 64):=
forall w en z out msg,reached sys_body first system_route w ->reached system_route w message_wrapper en ->state_frame en=state_frame w ->
has_word w(strlit "m")msg ->has_word en(strlit "msg")msg ->reached Qz1e.entry_call start message_wrapper en ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->lower<=clock z ->
forall a,w2n lo<=w2n a ->w2n a+8<=w2n floor ->
forall p st args pc ls sh,top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz81.entry_call st(strlit "process_message")args pc ls sh ->process_residuals pc(set_locals ls(dec_clock st))a.

Theorem slab_wrapper_word input ctxt s0 k first lower(lo floor:word 64)w en z out msg a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start sys_body first ->msg_slab_sites start first(lower+1)lo floor ->
reached sys_body first system_route w ->reached system_route w message_wrapper en ->state_frame en=state_frame w ->
has_word w(strlit "m")msg ->has_word en(strlit "msg")msg ->reached Qz1e.entry_call start message_wrapper en ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->lower+1<=clock z ->
allocated_through(w2n floor)(globals en) ->w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory z a=memory en a.
Proof.
intros D start U P Sys Core Site Local Link Nm Arg Entry Run Time(h & Hh & FlH & HiH)A1 A2.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Entry)as Me;pose proof(declaration_base _ _ _ D)as B.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys Site)as AtW.
destruct(system_message_target start w msg(lower+1)M B AtW U P ltac:(pose proof(path_clock_bound _ _ _ _ Local);pose proof(evaluate_clock _ _ _ _ Run);lia)Nm)as(ptr & Good & Region & Field).
assert(Reg:allocated_region en msg)by(eapply region_globals;[exact(f_equal(@globals 64 _)Link)|exact Region]).
assert(Fld:gas_cell en msg 24=panSem.Word ptr)by(change(gas_cell(state_frame en)msg 24=panSem.Word ptr);rewrite Link;exact Field).
destruct(message_buffer_allocated en z _(proj1 Me)Run)as(o & V & H & Fit);unfold ValWord in V;injection V as <-.
rewrite Hh in H;injection H as <-.
assert(Lim:w2n heap_limit=2952790016)by(vm_compute;reflexivity).
assert(Ss:scratchStart=2952790016)by(vm_compute;reflexivity).
specialize(Fit ltac:(lia)).
apply(system_wrapper_process_word en z h a msg ptr Me Arg Reg Fld Good Run ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia)).
intros p st args pc ls sh v u Path Here Enter Ev.
pose proof(top_reached_reached Path)as R;pose proof(path_mapped _ _ _ _ Me R)as Ms.
destruct(process_entry_ready en st msg ptr p args pc ls sh Me Arg Reg Fld(initialized_entry_message_fields input ctxt s0 k _ en msg D Entry)Path Here Enter)as(Pc & Ready & Es).
pose proof(Core w en z h msg Site Local Link Nm Arg Entry Run Time a A1 A2 p st args pc ls sh Path Here Enter)as Resid.
destruct(wrapper_process_residual_core start en z h lower msg ptr p st args pc ls sh a M B U P Entry ltac:(lia)Run Arg Reg Fld
(initialized_entry_message_fields input ctxt s0 k _ en msg D Entry)Path Here Enter Resid)as(Res & ResL & Sites).
apply(process_message_word st u args pc ls sh v a(proj1 Ms)Enter);[|exact Ev].
pose proof(wrapper_callee_reached en st p _ args pc ls sh Path Here Enter)as Called.
split;[exact Ms|split;[exact Es|split;[lia|split;[exact Res|split;[exact ResL|split;[|split;[|exact(conj Sites Ready)]]]]]]].
2:{ intros site probe xs Av Callee;pose proof(av_reached _ _ _ _ _ Av)as Visit.
pose proof(reached_calls_slack _ _ _ _ _ _ _ _ Run(Qze3.reached_trans _ _ _ _ _ _ Called Visit)Callee)as Strict.
exact(cm_call_arenas start _ pc(lower+1)site probe xs M B U P(Qze3.reached_trans _ _ _ _ _ _ Entry Called)Visit Callee ltac:(lia)). }
intros q probe Visit.
assert(Ce:code(set_locals ls(dec_clock st))=guest_table)by(exact(proj1 Ms)).
destruct(open_site_call _ probe pc q Ce ltac:(rewrite Pc;exact process_open_excluded)Visit)as(kind & b & ->).
pose proof(reached_call_slack _ _ _ _ _ _ _ _ _ Run(Qze3.reached_trans _ _ _ _ _ _ Called Visit))as Slack.
exact(nested_open_arenas start(set_locals ls(dec_clock st))pc(lower+1)M B U P(Qze3.reached_trans _ _ _ _ _ _ Entry Called)ltac:(rewrite Pc;exact process_open_excluded)_ probe Visit ltac:(lia)).
Qed.

(* (O2) at its call site: the process_message_call binding of the system route. *)
Definition msg_entry_ok {F}(first:state 64 F)lower lo floor:=
forall c y rv msg,reached sys_body first system_route c ->has_word c(strlit "m")msg ->
evaluate(system_route,c)=(Some(panSem.Return rv),y) ->lower<=clock y ->
forall vs b ls rt v z,extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs ->
lookup_code guest_table(strlit "process_message_call")vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock c))=(Some(panSem.Return v),z) ->
setup_inv first lo floor(set_locals ls(dec_clock c)) ->setup_inv first lo floor z.

Lemma system_route_shape:
system_route=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail.
Proof. destruct actual_system_out_bind as(E1 & E2);rewrite<-E1;exact E2. Qed.

Theorem slab_msg_entry_ok input ctxt s0 k first lower(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start sys_body first ->msg_slab_sites start first(lower+1)lo floor ->
msg_entry_ok first(lower+1)lo floor.
Proof.
intros D start U P Sys Core c y rv msg Route Mc RunR Ty vs b ls rt v z Args Look Get I.
pose proof I as(Mi & Bi & Si & Ai).
change(extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Mc;rewrite Mc in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(R0:reached system_route c(DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail)c)
by(rewrite<-system_route_shape;exact(reached_root _ _)).
pose proof RunR as RunD;rewrite system_route_shape in RunD.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ R0 RunD)as(vs' & b' & ls' & rt' & v' & mid & last & Args' & Look' & Lc & Get' & _ & Tail & _ & Cl).
change(extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs')in Args';cbn[extra.OPT_MMAP eval]in Args';rewrite Mc in Args';injection Args' as <-.
assert(Cc:code c=guest_table)by(exact(proj1 Mi)).
unfold lookup_code in Look';rewrite Cc,Fn in Look';destruct(_ && _)%bool in Look';[injection Look' as <- <- <-|discriminate Look'].
rewrite Get in Get';injection Get' as Ev Ez;subst v' mid.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Tz:lower+1<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock z)in Le;lia. }
assert(Entry:reached Qz1e.entry_call start message_wrapper en)
by(exact(Qze3.reached_trans _ _ _ _ _ _ Sys(Qze3.reached_trans _ _ _ _ _ _ Route Lc))).
destruct message_floor as(C1 & C2 & C3).
destruct(message_buffer_allocated en z v(proj1 Mi)Get)as(out & Vo & _ & _);subst v.
split;[exact(mapped_preserved _ _ _ _ Get Mi)|split;[rewrite(evaluated_byte_order _ _ _ _ Get);exact Bi|split]].
- apply(slab_kept_trans lo floor first en z Si).
intros a A1 A2.
exact(slab_wrapper_word input ctxt s0 k first lower lo floor c en z out msg a D U P Sys Core Route Lc eq_refl Mc eq_refl Entry Get Tz Ai A1 A2).
- exact(returning_marked_heap_floor message_wrapper en z _ _(proj1 Mi)C1 C2 C3 Ai Get).
Qed.

(* setup_slab, also exposing the message word bound to m by the walk. *)
Theorem setup_slab_msg {F}(x y:state 64 F)lo floor rv:
88<=w2n lo ->setup_inv x lo floor x ->
evaluate(setup_from_te,x)=(Some(panSem.Return rv),y) ->
exists c q z msg,q=system_out_bind /\reached setup_from_te x q c /\setup_inv x lo floor c /\
evaluate(q,c)=(Some(panSem.Return rv),z) /\state_frame y=state_frame z /\has_word c(strlit "m")msg.
Proof.
intros Lo88 I Run.
pose proof(reached_root setup_from_te x)as At.
assert(Fy:state_frame y=state_frame y)by reflexivity.
unfold setup_from_te in At,Run;cbn[function_body guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:setup_inv x lo floor ?c,Fy:state_frame y=state_frame ?zz,
Wm:has_word ?c(strlit "m")?mm |- _=>
exists c,q,zz,mm;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|split;[exact Fy|exact Wm]]]]] end.
Qed.

(* system_slab_before with all three fragment obligations taken at their call sites. *)
Theorem system_slab_before_sites {F}(first fin:state 64 F)lower lo floor rv:
88<=w2n lo ->setup_inv first lo floor first ->lower<=clock fin ->
slab_step_ok sys_body first first lo floor fresh_tx_call ->
ext_entry_ok first lower lo floor ->msg_entry_ok first lower lo floor ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\
setup_inv first lo floor before.
Proof.
intros Lo88 I0 Cut FreshOk ExtOk MsgOk Run.
pose proof Run as Run0.
pose proof(reached_root sys_body first)as At0.
change(evaluate(Seq fresh_tx_call(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]setup_from_te),first)
=(Some(panSem.Return rv),fin))in Run.
destruct(returning_sequence fresh_tx_call _ first fin rv eq_refl Run)as(m1 & F1 & T1).
pose proof(FreshOk first m1(reached_child _ _ _ _ _ _ At0(seq_left_run _ _ _))F1 I0)as I1.
pose proof(reached_child _ _ _ _ _ _ At0(seq_right_run _ _ _ _ F1))as At1.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At1 T1)as(vs & b & ls & rt & v & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1(proj1 I1))in Look.
assert(Tmid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock mid)in Le;lia. }
pose proof(ExtOk m1 vs b ls rt mid v F1 Args Look Enter Get Tmid(setup_inv_frame first m1 _ lo floor eq_refl I1))as I2.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ipre:setup_inv first lo floor pre)by exact(setup_inv_frame first mid pre lo floor eq_refl I2).
destruct(setup_slab_msg pre last lo floor rv Lo88(setup_inv_base pre lo floor first Ipre)Tail)as(c & q & z & msg & -> & AtQ & Ic & RunQ & Fz & Mc).
pose proof(setup_inv_rebase first pre c lo floor Ipre Ic)as Ic'.
pose proof(reached_trans _ _ _ _ _ _ Post AtQ)as AtC.
assert(Tz:lower<=clock z).
{ pose proof(reached_return_time _ _ _ _ AtC)as T;rewrite Run0,RunQ in T;cbn[snd]in T;lia. }
destruct actual_system_out_bind as(E1 & E2).
assert(AtR:reached sys_body first system_route c)by(rewrite<-E1;exact AtC).
assert(RunR:evaluate(system_route,c)=(Some(panSem.Return rv),z))by(rewrite<-E1;exact RunQ).
rewrite E2 in AtC,RunQ.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtC RunQ)as(vs2 & b2 & ls2 & rt2 & v2 & mid2 & last2 & Args2 & Look2 & Enter2 & Get2 & Post2 & Tail2 & Exit2 & Cl2).
rewrite(proj1(proj1 Ic'))in Look2.
pose proof(MsgOk c z rv msg AtR Mc RunR Tz vs2 b2 ls2 rt2 v2 mid2 Args2 Look2 Get2(setup_inv_frame first c _ lo floor eq_refl Ic'))as I3.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Ipre2:setup_inv first lo floor pre2)by exact(setup_inv_frame first mid2 pre2 lo floor eq_refl I3).
rewrite system_tail_shape in Tail2,Post2.
destruct(returning_sequence panLang.Skip system_incorporate_then_mark pre2 last2 rv eq_refl Tail2)as(u & Sk & T3).
pose proof(reached_child _ _ _ _ _ _ Post2(seq_right_run _ _ _ _ Sk))as AtB.
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as <-.
exists pre2,last2;split;[exact AtB|split;[exact T3|split;[|exact Ipre2]]].
exact(eq_trans Exit(eq_trans Fz Exit2)).
Qed.

(* The slab from the system entry to the incorporation mark: O1a, O1b and O2 discharged; the
   process_message driver residuals (msg_slab_sites) remain. *)
Theorem system_slab_sites input ctxt s0 k first fin lower bs pl rows n bo arr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sys_body first ->
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->lower+1<=clock fin ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables first bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
initialized_builder_tables first lo floor builder_rows ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->
88<=w2n lo ->setup_inv first lo floor first ->
msg_slab_sites start first(lower+1)lo floor ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\
setup_inv first lo floor before.
Proof.
intros D start Root U P Cut Run Low Bs Init Front KeyEarly Builder BufG Lo88 I0 Core.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Tf:lower+1<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Time:forall s,reached sys_body first fresh_tx_call s ->lower+1<=clock s).
{ intros s At;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
destruct(evaluate(fresh_tx_call,s))as[r t]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(returning_system_first_group input ctxt s0 k first fin(lower+1)bs pl rows n bo arr rv D Root U P Tf Run Low Bs Init)
as(_ & _ & _ & target & _ & _ & _ & _ & Tg & _ & _ & _ & _ & _ & _ & TLo & THi & _).
exact(system_slab_before_sites first fin(lower+1)lo floor rv Lo88 I0 Cut
(fresh_tx_slab_ok start first(lower+1)lo floor M Base Root U P Time Lo88)
(arena_ext_entry_ok input ctxt s0 k first(lower+1)bs pl rows n bo arr target lo floor D Root U P Tf Low Bs Init Front KeyEarly Builder BufG
Tg ltac:(lia) ltac:(lia))
(slab_msg_entry_ok input ctxt s0 k first lower lo floor D U P Root Core)Run).
Qed.
End Qz11ed.

Module Qz11ee.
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
Import Qz4c Qz42.
Import Qz3a0 Qz2b5 Qzf3 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55.
Import Qz81 Qze1 Qz17a Qze74 Qz88c Qze75.
Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz6b4 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac.
Import Parameters.
Import alignment.
(* The run_frames loop: Dec go 1 (Seq (While (go<>0) (Dec done 0 (Seq rf_disp rf_fin))) (Return 0)).
   rf_disp dispatches one opcode under try/catch; rf_fin runs frame_epilogue and either exits
   at the kind-0 base record (restoring the outer ev and cur_cont, go := 0) or pops via
   finish_child under try/catch. *)
Import Qze8e Qzff4 Qzfd1 Qze86 Qz459 Qzfa7 Qzff2.
Import Qzff9 Qz44a Qzff8 Qze83.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The reached version of the run_frames invariant: every point reached from a live loop head lies either at a later
   loop head (where frame_inv holds or the loop has exited to the outer ev/cur_cont), or inside the body evaluation
   started from a loop head where frame_inv holds and go<>0. Derived from rf_iter, as rf_while is. *)
Section Reached.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.












(* The same with the ordered frame stack at the entry of the enclosing iteration (MarkedFrameStack.marked_stack). *)


End Reached.
End Qz11ee.

Module Qz11ef.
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
Import Qz4c Qz42.
Import Qz3a0 Qz2b5 Qzf3 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55.
Import Qz81 Qze1 Qz17a Qze74 Qz88c Qze75.
Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz6b4 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac.
Import Parameters.
Import alignment.
(* The run_frames loop: Dec go 1 (Seq (While (go<>0) (Dec done 0 (Seq rf_disp rf_fin))) (Return 0)).
   rf_disp dispatches one opcode under try/catch; rf_fin runs frame_epilogue and either exits
   at the kind-0 base record (restoring the outer ev and cur_cont, go := 0) or pops via
   finish_child under try/catch. *)
Import Qze8e Qzff4 Qzfd1 Qze86 Qz459 Qzfa7 Qzff2.
Import Qzff9 Qz44a Qzff8 Qze83.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz11ee Qz318 Qz466 Qz1b3.
Section Selector.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.

(* The finish selector of run_frames is the only If whose then-branch starts Skip;frame_epilogue(); only the 19 functions
   that can reach run_frames contain it. *)
Definition sel_mark(p:prog 64):bool:=match p with
| If _(Seq panLang.Skip(Seq(panLang.Call _ f _)_))_=>bool_decide(f=strlit "frame_epilogue") |_=>false end.
Fixpoint sel_callees(p:prog 64):list funname:=match p with
| Dec _ _ _ b|While _ b=>sel_callees b | Seq a b|If _ a b=>sel_callees a++sel_callees b | DecCall _ _ g _ b=>g::sel_callees b
| panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>sel_callees h |_=>[] end | _=>[] end.
Definition sel_memb(f:funname)(l:list funname):=existsb(fun g=>bool_decide(g=f))l.
Definition sel_table:=map(fun it=>(fst it,sel_callees(fst(snd(snd it)))))(functions guestAst).
Fixpoint sel_grow(n:nat)(bad:list funname):=match n with O=>bad
|S n=>sel_grow n(bad++map fst(filter(fun it=>negb(sel_memb(fst it)bad) &&existsb(fun g=>sel_memb g bad)(snd it))sel_table)) end.














(* Every finish-selector state reached inside an iteration that starts with frame_inv is the state after its dispatch,
   where disp_run gives frame_inv. *)



(* Placement at every finish selector reached from a live run_frames head. *)



(* The launch records at such a selector: the root and every older record lie at or above scratchStart+280, the current
   record lies at or above frame_mem_ptr and 104 bytes below its frame record. *)


End Selector.
End Qz11ef.

Module Qz11f0.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qzef Qzd0 Qzed Qzf0 Qzd4 Qz2c.
Import Qzf1.
Import Qz4c Qz42.
Import Qz3a0 Qz2b5 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55.
Import Qz81 Qze1 Qz17a Qze74 Qz88c.
Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qze75 Qzdbc Qz6f5 Qz6b4 Qzf3.
Import Parameters.
Import Qze8e Qzff4.
Import Qzfd1 Qze86 Qz459 Qzffe Qzfff.
Import Qz1000 Qz11ef Qz11ee Qz318 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section PmReach.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis ResLA:residual_low_av W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->calls_here p g args ->
entry_call s g args q ls rt ->forall a,low a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->calls_here p(strlit "child_message")args ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.
















(* A finish selector reached from pm_rest (snapshot, cur_cont+24 store, frame_start, run_frames) whose entry carries
   frame_inv is reached from a live run_frames head, so it has the ordered frame stack. *)


End PmReach.
End Qz11f0.

Module Qz11f1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1023 Qz1024 Qz101d.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* A static table stays valid along a run whose global keys are preserved. *)
Lemma okG_transfer {F} H stat(s u:state 64 F):okG H stat s ->(forall g c,In(g,c)stat ->FLOOKUP(globals u)g=FLOOKUP(globals s)g) ->okG H stat u.
Proof. intros O K g c p I L;rewrite(K g c I)in L;exact(O g c p I L). Qed.
(* ---------- Globals assigned from alloc(const) within one activation (bn254_init) ---------- *)


Definition gapat(a:prog 64):option(varname*exp 64):=match a with
| panLang.Call(Some(Some(Global,g),None))f[x]=>if bool_decide(f=strlit "alloc") then Some(g,x) else None |_=>None end.
Lemma gapat_sound a g x:gapat a=Some(g,x) ->a=panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x].
Proof.
unfold gapat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz eqn:?;try discriminate P end).
all:try(injection P as <- <-;match goal with B:bool_decide _=true |- _=>apply bool_decide_spec in B;subst;reflexivity end).
Qed.
Definition gk(d:nat)(k:varname)(p:prog 64):bool:=call_global_check k(preserves_key k d)p.
Definition gpost(d:nat)(a:prog 64)(env:renv):renv:=match gapat a with
| Some(g,x)=>let e':=ck(fun k=>negb(bool_decide(k=g)) && preserves_key k d(strlit "alloc"))env in
match cval x with Some c=>(g,w2n c)::e' |None=>e' end
| None=>ck(fun k=>gk d k a)env end.
Fixpoint gtrack(d:nat)(env:renv)(p:prog 64):bool:=match p with
| Seq a b=>gtrack d env a && gtrack d(gpost d a env)b
| If _ a b=>gtrack d env a && gtrack d env b
| While _ b=>gtrack d(ck(fun k=>gk d k b)env)b
| Dec _ _ _ b=>gtrack d env b
| DecCall _ _ f _ b=>gtrack d(ck(fun k=>preserves_key k d f)env)b
| panLang.Call o f _=>match o with Some(_,Some(_,(_,h)))=>gtrack d(ck(fun k=>preserves_key k d f)env)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match gform de,vsize [] dv with Some(g,c),Some n=>cmem g(c+8*n)env |_,_=>false end end
| StoreByte de _=>match gform de with Some(g,c)=>cmem g(c+1)env |None=>false end
| _=>true end.


Section GT.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HAg:forall g x(s:state 64 F),lreach b e(panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x])s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.








End GT.


(* bn254_init: every raw store lands in its own alloc(6*64) / alloc(44*8) table block, below scratchStart. *)
End Qz11f1.

Module Qz11f2.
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
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* First closed store class of the driver residuals: raw stores inside activations of functions
   that pass ProvCheck's checker on their own (every call summarized, no spans). Their tracked
   pointers come from alloc, so they sit at or above the heap floor of the root entry and miss
   every word below it. That covers the slab [lo,floor) and the cells below bs alike. *)
















Section Certified.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N).
Hypothesis C:code en=guest_table.
Hypothesis Marks:check_marks [] root=true.
Hypothesis Pure:writes_other_heap root=true.
Hypothesis No:excludes_site mem_init_mark after_memory_init root=true.
Hypothesis Init:allocated_through low(globals en).








End Certified.

(* Instances at the message wrapper: the floor holds at its entry, and the wrapper passes the floor checks. *)
End Qz11f2.

Module Qz11f3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import Ast.
Import Qze78 Qzff8 Qze7e Qze84 Qz1024 Qz101a Qzc14 Qz1010 Qze7a Qz11f2.
Open Scope N_scope.
(* Census of the driver-residual store sites: the call closure of process_message that does not
   pass through the in_wn families, and its raw stores that are neither full frame stores nor
   mark stores (the sites residual_low_av ranges over). *)
Fixpoint av_closure(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>
match todo with []=>seen|f::r=>if in_wn f then av_closure n seen r else if existsb(fun g=>bool_decide(g=f))seen then av_closure n seen r
else av_closure n(f::seen)(callees(body_named f)++r)end end.
Definition pm_closure:=Eval vm_compute in av_closure 20000 [] [strlit "process_message"].
Section Sites.
Let isW(_:funname):=false. Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Let spec(_:funname):list(nat*N):=[]. Let inS(_:funname):=true. Let stat:renv:=[].
(* One entry per residual store site: whether the intraprocedural checker certifies it. *)
Fixpoint site_marks(se:senv)(env ix:renv)(p:prog 64):list bool:=match p with
| Seq a b=>site_marks se env ix a ++ site_marks se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>site_marks se env ix a ++ site_marks se env ix b
| While g b=>site_marks se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>site_marks((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>site_marks((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_marks(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>if full_site de dv||mark_store(panLang.Store de dv) then [] else
[match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end]
| StoreByte de _=>[ptr_ok2 stat env ix de 1]
| _=>[] end.
End Sites.
Definition fparams(f:funname):senv:=match List.find(fun x=>bool_decide(fst x=f))(functions guestAst)with
| Some(_,(ps,_))=>ps | None=>[] end.








(* Sites closed by ResidualCertified (whole function passes the checker). *)



(* A disjoint partition of the 492 sites, first match wins: certified by the intraprocedural band
   checker; destination based on a global; on a parameter of the enclosing function; on another
   local; on a load; anything else. *)
Inductive bucket:=BCert|BGlobal|BParam|BLocal|BLoad|BOther.
Fixpoint dest_base(e:exp 64):option(bool*varname):=match e with
| Var Global g=>Some(true,g) | Var Local x=>Some(false,x) | Op _(a::_)=>dest_base a | _=>None end.
Fixpoint is_load(e:exp 64):bool:=match e with panLang.Load _ _=>true | Op _(a::_)=>is_load a | _=>false end.
Definition classify(ps:senv)(ok:bool)(de:exp 64):bucket:=
if ok then BCert else match dest_base de with
| Some(true,_)=>BGlobal
| Some(false,x)=>if existsb(fun p=>bool_decide(fst p=x))ps then BParam else BLocal
| None=>if is_load de then BLoad else BOther end.
Section Buckets.
Let isW(_:funname):=false. Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Let spec(_:funname):list(nat*N):=[]. Let inS(_:funname):=true. Let stat:renv:=[].
Fixpoint site_buckets(ps se:senv)(env ix:renv)(p:prog 64):list bucket:=match p with
| Seq a b=>site_buckets ps se env ix a ++ site_buckets ps se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>site_buckets ps se env ix a ++ site_buckets ps se env ix b
| While g b=>site_buckets ps se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>site_buckets ps((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>site_buckets ps((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_buckets ps(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>if full_site de dv||mark_store(panLang.Store de dv) then [] else
[classify ps(match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end)de]
| StoreByte de _=>[classify ps(ptr_ok2 stat env ix de 1)de]
| _=>[] end.
End Buckets.
Definition all_buckets:=List.concat(List.map(fun f=>site_buckets(fparams f)(fparams f)[] [](body_named f))pm_closure).
Definition bcount b:=List.length(List.filter(fun x=>match x,b with
|BCert,BCert|BGlobal,BGlobal|BParam,BParam|BLocal,BLocal|BLoad,BLoad|BOther,BOther=>true |_,_=>false end)all_buckets).
Definition partition:=Eval vm_compute in(bcount BCert,bcount BGlobal,bcount BParam,bcount BLocal,bcount BLoad,bcount BOther).
End Qz11f3.

Module Qz11f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz1029 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee.
Import Qz2c2 Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb.
Import Qze1 Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e.
Import PlacedSites Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont.
Import Qzfca Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98.
Import Qzfbb Qzfbc Qz318 Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82.
Import Qze78 Qzfd6 Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d.
Import Qze77 CoreSites3 Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14.
Import Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018.
Import Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e.
Import Qz97d Qz101f Qz1020 Qz1021 Qz1022 Qz1023.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* ProvCheck's checker with a site filter: only stores selected by want must pass; the others are
   accepted. The invariants (okH, okLo, okIx, sok) never depend on store checks, so the whole
   soundness carries over, and each selected reached store gets its bounds. *)
Section W.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Variable want:exp 64->exp 64->bool.
Fixpoint chkw(se:senv)(env ix:renv)(p:prog 64):bool:=match p with
| Seq a b=>chkw se env ix a && chkw se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>chkw se env ix a && chkw se env ix b
| While g b=>chkw se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>chkw((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>callok isW wreq spec inS stat env ix f args && chkw((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>callok isW wreq spec inS stat env ix f args && match o with Some(_,Some(_,(key,h)))=>chkw(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>true end
| panLang.Store de dv=>if want de dv then match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end end else true
| StoreByte de dv=>if want de dv then ptr_ok2 stat env ix de 1 else true
| _=>true end.
Definition fcheckw(f:funname):bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) && chkw ps(env0 spec f)[] bd |None=>false end.






Section WAct.
Context {F:Type}(H L:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGLo L stat s.




End WAct.




Section WGlobal.
Context {F:Type}(H L:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis Root:chkw se0 en0 [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckw f=true.






End WGlobal.
End W.
End Qz11f4.

Module Qz11f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz11f4 Qz11f2 Qz11f3.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz1029 Qz17a Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378.
Import Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65.
Import Qz2ee Qz2c2 Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120.
Import Qzdb Qze1 Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f.
Import Qze8e PlacedSites Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3.
Import RunInvCont Qzfca Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf.
Import Qzf98 Qzfbb Qzfbc Qz318 Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c.
Import Qze82 Qze78 Qzfd6 Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e.
Import Qze7d Qze77 CoreSites3 Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f.
Import Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011.
Import Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6.
Import Qz101e Qz97d Qz101f Qz1020 Qz1021 Qz1022 Qz1023 Qz3ae Qz332 Qz7c1 Qzc54.
Import Qz3ab Qz11ed Qz382 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac Qz319 Qz5be.
Import Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9 Qzbcc Qzab2.
Import Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb Qzcef Qzfdd.
Import Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f Qz32a Qz23.
Import Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a Qz649.
Import Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf Qzfe0 Qz5d5.
Import Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330 Qz5fd Qz64e.
Import Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647 Qzff0.
Import Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1.
Import Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0 Qzf3 Qz2c5.
Import Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f Qze80 Qz6b4.
Import Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qz304 Qzfa7.
Import Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc Qz6f5 Qz1000.
Import Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6 Qz4a5 Qz11eb.
Import Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7 Qzcb7 Qzd5d.
Import Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906 Qz1195 Qz1196.
Import Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51 Qz1191 Qz1194.
Import Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157 Qz114e Qzdd7.
Import Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5 Qz6aa Qz6a5.
Import Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff Qzb00 Qzaea.
Import Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453 Qz8d4.
Import Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5.
Import Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6 Qzae4 Qzae5.
Import Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qzb9d.
Import Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88.
Import Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0.
Import Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41.
Import Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f Qzd52 Qzc09.
Import Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455 Qz2f2 Qz197.
Import Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5 Qz11e6 Qzde0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Per-site form of the fresh-allocation class. A store site is named by its expressions through
   a computable syntactic comparison (it only selects sites, so it needs no soundness). Each
   function wants the sites whose every occurrence passes the intraprocedural band checker; the
   table check below confirms each function then passes the filtered checker. *)
Fixpoint shape_eqb(a b:shape):bool:=match a,b with
| panLang.One,panLang.One=>true
| panLang.Comb l1,panLang.Comb l2=>(fix go l1 l2:=match l1,l2 with []%list,[]%list=>true |x::xs,y::ys=>shape_eqb x y && go xs ys |_,_=>false end)l1 l2
| _,_=>false end.
Definition binop_eqb(a b:binop):bool:=match a,b with asm.Add,asm.Add|asm.Sub,asm.Sub|asm.And,asm.And|asm.Or,asm.Or|asm.Xor,asm.Xor=>true |_,_=>false end.
Definition cmp_eqb(a b:cmp):bool:=match a,b with asm.Equal,asm.Equal|asm.Lower,asm.Lower|asm.Less,asm.Less|asm.Test,asm.Test|asm.NotEqual,asm.NotEqual|asm.NotLower,asm.NotLower|asm.NotLess,asm.NotLess|asm.NotTest,asm.NotTest=>true |_,_=>false end.
Definition vk_eqb(a b:varkind):bool:=match a,b with panLang.Local,panLang.Local|panLang.Global,panLang.Global=>true |_,_=>false end.
Fixpoint exp_eqb(a b:exp 64):bool:=match a,b with
| panLang.Const w1,panLang.Const w2=>N.eqb(w2n w1)(w2n w2)
| Var k1 x1,Var k2 x2=>vk_eqb k1 k2 && bool_decide(x1=x2)
| RField i1 e1,RField i2 e2=>N.eqb i1 i2 && exp_eqb e1 e2
| panLang.Load s1 e1,panLang.Load s2 e2=>shape_eqb s1 s2 && exp_eqb e1 e2
| Load32 e1,Load32 e2=>exp_eqb e1 e2
| LoadByte e1,LoadByte e2=>exp_eqb e1 e2
| Op o1 l1,Op o2 l2=>binop_eqb o1 o2 &&(fix go l1 l2:=match l1,l2 with []%list,[]%list=>true |x::xs,y::ys=>exp_eqb x y && go xs ys |_,_=>false end)l1 l2
| Panop panLang.Mul l1,Panop panLang.Mul l2=>(fix go l1 l2:=match l1,l2 with []%list,[]%list=>true |x::xs,y::ys=>exp_eqb x y && go xs ys |_,_=>false end)l1 l2
| Cmp c1 x1 y1,Cmp c2 x2 y2=>cmp_eqb c1 c2 && exp_eqb x1 x2 && exp_eqb y1 y2
| BaseAddr,BaseAddr|TopAddr,TopAddr|BytesInWord,BytesInWord=>true
| _,_=>false end.

Section Pairs.
Let stat:renv:=[].
Fixpoint site_pairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>site_pairs se env ix a ++ site_pairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>site_pairs se env ix a ++ site_pairs se env ix b
| While g b=>site_pairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>site_pairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>site_pairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_pairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[] end
| panLang.Store de dv=>[(de,dv,match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,ptr_ok2 stat env ix de 1)]
| _=>[] end.
End Pairs.
Definition same_site(a b:exp 64*exp 64):bool:=exp_eqb(fst a)(fst b) && exp_eqb(snd a)(snd b).
Definition body_want(ps:senv)(bd:prog 64):exp 64->exp 64->bool:=
let xs:=site_pairs ps [] [] bd in
fun de dv=>existsb(fun t=>same_site(fst t)(de,dv))xs && forallb(fun t=>negb(same_site(fst t)(de,dv)) || snd t)xs.
Definition wantf(f:funname):exp 64->exp 64->bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>body_want ps bd |None=>fun _ _=>false end.










Section SiteClass.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N).
Hypothesis C:code en=guest_table.
Hypothesis Marks:check_marks [] root=true.
Hypothesis Pure:writes_other_heap root=true.
Hypothesis No:excludes_site mem_init_mark after_memory_init root=true.
Hypothesis Init:allocated_through low(globals en).






End SiteClass.

(* Coverage: residual sites of the census selected by their function's want. *)
End Qz11f5.

Module Qz11f6.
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
Import Qz1024 Qz102a Qz11f1 Qz11f2 Qz11f5 Qz3ae Qz332 Qz318 Qz7c1.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee.
Import Qz2c2 Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb.
Import Qze1 Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e.
Import PlacedSites Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont.
Import Qzfca Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98.
Import Qzfbb Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78.
Import Qzfd6 Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77.
Import CoreSites3 Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9.
Import Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019.
Import Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d.
Import Qz101f Qz1020 Qz1021 Qz1022 Qz1023 Qz11f4 Qz11f3 Qz1029 Qzc54 Qz3ab Qz11ed.
Import Qz382 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac Qz319 Qz5be Qz11e9.
Import Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9 Qzbcc Qzab2 Qz873 Qz874.
Import Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb Qzcef Qzfdd Qzfde Qzbce.
Import Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f Qz32a Qz23 Qz31b Qz31f.
Import Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a Qz649 Qz629 Qz627.
Import Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf Qzfe0 Qz5d5 Qz5bd Qz61c.
Import Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330 Qz5fd Qz64e Qz389 Qz32b.
Import Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647 Qzff0 Qzfef Qzff1.
Import Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1 Qzef Qzd0.
Import Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0 Qzf3 Qz2c5 Qz4e8 Qz610.
Import Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f Qze80 Qz6b4 Qz456 Qz2df.
Import Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qz304 Qzfa7 Qzfd0 Qzff2.
Import Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc Qz6f5 Qz1000 Qz1001.
Import Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6 Qz4a5 Qz11eb Qz11ec.
Import Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7 Qzcb7 Qzd5d Qzd64 Qzd5e.
Import Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906 Qz1195 Qz1196 Qz8d7 Qz115c.
Import Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51 Qz1191 Qz1194 Qzab5 Qz109b.
Import Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157 Qz114e Qzdd7 Qz8c3 Qzdd9.
Import Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzc0c Qze30.
Import Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff Qzb00 Qzaea Qze0 Qz628.
Import Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453 Qz8d4 Qz6a4 Qz6a6.
Import Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362.
Import Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qzc4a.
Import Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab.
Import Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qzcb3.
Import Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57.
Import Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455 Qz2f2 Qz197 Qzcee Qzd14.
Import Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5 Qz11e6 Qzde0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Lower side of StaticRule's global tracking: globals assigned from alloc(const) inside one
   activation hold at least the heap floor while tracked. *)



Section GTL.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F)(L:N).
Hypothesis C:code e=guest_table.
Hypothesis HAg:forall g x(s:state 64 F),lreach b e(panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x])s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.








End GTL.

(* Alloc call sites of the global-assignment form see the root-entry floor. *)







(* Class theorem: a store inside an activation of a gtrack-certified function, entered from a state
   reached from a floor-checked root, misses every word below the root-entry floor. *)



Import Qz11ed Qz382.



Import Qz11f3.
(* Census sites newly covered (beyond the parameter class): all in bn254_init. *)
End Qz11f6.

Module Qz11f7.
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
Import Qz1024 Qz102a Qz11f1 Qz75 Qz76 Qze43 Qz6b4 Qz63 Qzf3 Qz173 Qz8f Qz5f7 Qz318 Qz1e Qz11f3.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import Qz11f2 Qz11f5 Qz3ae Qz332 Qz7c1 Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c.
Import Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9.
Import Qz1b3 Qz81 Qz54 Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159.
Import Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6.
Import Qz473 Qze66 Qz4c0 Qz4b7 Qze67 Qze6a Qze68 Qz479 Qz31e Qze50.
Import Qzdf7 Qz2ac Qz120 Qzdb Qze1 Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f.
Import Qze71 Qz4f5 Qze8f Qze8e PlacedSites Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68.
Import Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca Qze89 Qzfcc SiteEm Qzfbe.
Import Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459.
Import Qz458 Qz45c Qze82 Qze78 Qzfd6 Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3.
Import Qze7a Qze7e Qze7d Qze77 CoreSites3 Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz67 Qz2ef.
Import Qz100f Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e.
Import Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d.
Import Qz1c6 Qz101e Qz97d Qz101f Qz1020 Qz1021 Qz1022 Qz1023 Qz11f4 Qz1029 Qzc54.
Import Qz3ab Qz11ed Qz382 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz3ac Qz319 Qz5be.
Import Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9 Qzbcc Qzab2 Qz873.
Import Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb Qzcef Qzfdd Qzfde.
Import Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f Qz32a Qz23 Qz31b.
Import Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a Qz649 Qz629.
Import Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf Qzfe0 Qz5d5 Qz5bd.
Import Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330 Qz5fd Qz64e Qz389.
Import Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647 Qzff0 Qzfef.
Import Qzff1 Qz16f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1 Qzef Qzd0.
Import Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0 Qz2c5 Qz4e8 Qz610 Qz2ec.
Import Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f Qze80 Qz456 Qz2df Qze83 Qze84.
Import Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9.
Import LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc Qz6f5 Qz1000 Qz1001 Qz1002.
Import Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6 Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006.
Import Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7 Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2.
Import Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906 Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136.
Import Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51 Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b.
Import Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157 Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099.
Import Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f.
Import Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff.
Import Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453 Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd.
Import Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03.
Import Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55.
Import Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9.
Import Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1.
Import Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663.
Import Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455 Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb.
Import Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5 Qz11e6 Qzde0 Qz11f6 Qz87.
Import Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337 Qz369 Qz7e.
Import Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf Qz393 Qz35d.
Import Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396 Qz1c Qz26.
Import Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d.
Import Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc Qz2e0 Qz45b.
Import Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Continuation-record stores: right after frame_open, cur_cont is the fresh record at scratch_ptr,
   inside the ordered scratch arena. The tracker keeps that fact across statements and callees
   that preserve cur_cont, and requires every cur_cont-based store to occur while it holds, within
   104 bytes of the record. *)
Definition cck:=strlit "cur_cont".
Definition fopen_call(a:prog 64):bool:=match a with panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "frame_open") |_=>false end.
Definition cpost(d:nat)(fl:bool)(a:prog 64):bool:=fopen_call a || (fl && gk d cck a).
Fixpoint ctr(d:nat)(se:senv)(fl:bool)(p:prog 64):bool:=match p with
| Seq a b=>ctr d se fl a && ctr d se(cpost d fl a)b
| If _ a b=>ctr d se fl a && ctr d se fl b
| While _ b=>ctr d se(fl && gk d cck b)b
| Dec y sh _ b=>ctr d((y,sh)::se)fl b
| DecCall y sh f _ b=>ctr d((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl && preserves_key cck d f))b
| panLang.Call o f _=>match o with Some(_,Some(_,(key,h)))=>ctr d(srem key se)(fl && preserves_key cck d f)h |_=>true end
| panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && match vsize se dv with Some n=>c+8*n<=?104 |None=>false end else true |None=>true end
| StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && (c+1<=?104) else true |None=>true end
| _=>true end.
Definition fopen_obs(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "frame_open") |_=>false end.













Lemma entry_sok {F}(s:state 64 F) f args bd ls rt:code s=guest_table ->Qz81.entry_call s f args bd ls rt ->sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs & Av & Lk & _);unfold lookup_code in Lk;rewrite C in Lk.
unfold params;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate Lk].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in Lk;[injection Lk as <- <- <-|discriminate Lk].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
- exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
- apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
Qed.

Section CT.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->fopen_obs q=true ->mapped s /\guest_arenas s.








End CT.

(* Class theorem: a cur_cont-based store in an activation of a function passing the tracker,
   entered from a state reached from root, misses every word below scratchStart, given ordered
   arenas at the frame_open calls of the run. *)



(* For cur_cont stores outside the tracker (process_message after depth0_prepare, the entry stores of
   frame_start and frame_exception): given the record bounds at the store state, the store misses
   every word below scratchStart. The value size is taken syntactically (constants). *)
End Qz11f7.

Module Qz11f8.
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
Import Qz1024 Qz102a Qz11f1 Qz75 Qz76 Qze43 Qz6b4 Qz63 Qzf3 Qz173 Qz8f Qz5f7 Qz318 Qz1e Qz11f3 Qz11f7 Qz17c Qze78.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import Qz11f2 Qz11f5 Qz3ae Qz332 Qz7c1 Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c.
Import Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9.
Import Qz1b3 Qz81 Qz54 Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159.
Import Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6.
Import Qz473 Qze66 Qz4c0 Qz4b7 Qze67 Qze6a Qze68 Qz479 Qz31e Qze50.
Import Qzdf7 Qz2ac Qz120 Qzdb Qze1 Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f.
Import Qze71 Qz4f5 Qze8f Qze8e PlacedSites Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68.
Import Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca Qze89 Qzfcc SiteEm Qzfbe.
Import Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459.
Import Qz458 Qz45c Qze82 Qze78 Qzfd6 Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3.
Import Qze7a Qze7e Qze7d Qze77 CoreSites3 Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz67 Qz2ef.
Import Qz100f Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e.
Import Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d.
Import Qz1c6 Qz101e Qz97d Qz101f Qz1020 Qz1021 Qz1022 Qz1023 Qz11f4 Qz1029 Qzc54.
Import Qz3ab Qz11ed Qz382 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz3ac Qz319 Qz5be.
Import Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9 Qzbcc Qzab2 Qz873.
Import Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb Qzcef Qzfdd Qzfde.
Import Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f Qz32a Qz23 Qz31b.
Import Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a Qz649 Qz629.
Import Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf Qzfe0 Qz5d5 Qz5bd.
Import Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330 Qz5fd Qz64e Qz389.
Import Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647 Qzff0 Qzfef.
Import Qzff1 Qz16f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1 Qzef Qzd0.
Import Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0 Qz2c5 Qz4e8 Qz610 Qz2ec.
Import Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f Qze80 Qz456 Qz2df Qze83 Qze84.
Import Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9.
Import LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc Qz6f5 Qz1000 Qz1001 Qz1002.
Import Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6 Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006.
Import Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7 Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2.
Import Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906 Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136.
Import Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51 Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b.
Import Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157 Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099.
Import Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f.
Import Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff.
Import Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453 Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd.
Import Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03.
Import Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55.
Import Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9.
Import Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1.
Import Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663.
Import Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455 Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb.
Import Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5 Qz11e6 Qzde0 Qz11f6 Qz87.
Import Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337 Qz369 Qz7e.
Import Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf Qz393 Qz35d.
Import Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396 Qz1c Qz26.
Import Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d.
Import Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc Qz2e0 Qz45b.
Import Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The cur_cont tracker with a depth-free keep check: callowK holds for functions whose call closure
   writes no cur_cont (reach fixpoint), and callow_table checks the closure condition for every
   function. *)
Fixpoint writes_g(g:varname)(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>writes_g g a||writes_g g b
| While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>writes_g g b
| panLang.Call(Some(Some(Global,k),h))_ _=>bool_decide(k=g)||match h with Some(_,(_,b))=>writes_g g b |None=>false end
| panLang.Call(Some(_,Some(_,(_,b))))_ _=>writes_g g b
| Assign Global k _=>bool_decide(k=g)
| _=>false end.
Definition fnames:=map fst(functions guestAst).
Definition inl(l:list funname)(f:funname):bool:=existsb(fun g=>bool_decide(g=f))l.
Fixpoint grow(n:nat)(R:list funname):list funname:=match n with O=>R |S n=>
grow n(R++List.filter(fun f=>negb(inl R f) && existsb(inl R)(callees(body_named f)))fnames) end.
Definition cur_reach:=Eval vm_compute in grow 40(List.filter(fun f=>writes_g cck(body_named f))fnames).
Definition callowK(f:funname):bool:=negb(inl cur_reach f).


(* A handler that never completes normally: a handled call that completes normally did so through
   the callee's own normal return. *)
Fixpoint nofall(p:prog 64):bool:=match p with
| panLang.Return _|Raise _ _=>true
| Seq a b=>nofall a || nofall b
| If _ a b=>nofall a && nofall b
| _=>false end.


Definition dest_ok(dst:option(varkind*varname)):bool:=match dst with Some(Global,k)=>negb(bool_decide(k=cck)) |_=>true end.
Definition handled_ok(a:prog 64):bool:=match a with panLang.Call(Some(dst,Some(_,(_,h))))f _=>callowK f && nofall h && dest_ok dst |_=>false end.




Fixpoint kk(p:prog 64):bool:=keeps_key cck callowK p || handled_ok p || match p with
| Seq a b=>kk a && kk b
| If _ a b=>kk a && kk b
| Dec _ _ _ b=>kk b
| DecCall _ _ f _ b=>callowK f && kk b
| _=>false end.


Definition kpost(fl:bool)(a:prog 64):bool:=fopen_call a || (fl && kk a).
Fixpoint ctk(se:senv)(fl:bool)(p:prog 64):bool:=match p with
| Seq a b=>ctk se fl a && ctk se(kpost fl a)b
| If _ a b=>ctk se fl a && ctk se fl b
| While _ b=>ctk se(fl && keeps_key cck callowK b)b
| Dec y sh _ b=>ctk((y,sh)::se)fl b
| DecCall y sh f _ b=>ctk((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl && callowK f))b
| panLang.Call o f _=>match o with Some(_,Some(_,(key,h)))=>ctk(srem key se)(fl && callowK f)h |_=>true end
| panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && match vsize se dv with Some n=>c+8*n<=?104 |None=>false end else true |None=>true end
| StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && (c+1<=?104) else true |None=>true end
| _=>true end.



Section CK.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->fopen_obs q=true ->mapped s /\guest_arenas s.








End CK.

(* Class theorem for the closure-based tracker; process_message passes it (process_message_tracked),
   covering its cur_cont store after depth0_prepare and state_snapshot. *)
End Qz11f8.

Module Qz11f9.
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
Import Qz1024 Qz102a Qz11f1 Qz75 Qz76 Qze43 Qz6b4 Qz63 Qzf3 Qz173 Qz8f Qz5f7 Qz318 Qz1e Qz11f3 Qz11f7 Qz17c Qze78 Qz11f8.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import Qz11f2 Qz11f5 Qz3ae Qz332 Qz7c1 Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c.
Import Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9.
Import Qz1b3 Qz81 Qz54 Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159.
Import Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6.
Import Qz473 Qze66 Qz4c0 Qz4b7 Qze67 Qze6a Qze68 Qz479 Qz31e Qze50.
Import Qzdf7 Qz2ac Qz120 Qzdb Qze1 Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f.
Import Qze71 Qz4f5 Qze8f Qze8e PlacedSites Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68.
Import Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca Qze89 Qzfcc SiteEm Qzfbe.
Import Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459.
Import Qz458 Qz45c Qze82 Qze78 Qzfd6 Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3.
Import Qze7a Qze7e Qze7d Qze77 CoreSites3 Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz67 Qz2ef.
Import Qz100f Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e.
Import Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d.
Import Qz1c6 Qz101e Qz97d Qz101f Qz1020 Qz1021 Qz1022 Qz1023 Qz11f4 Qz1029 Qzc54.
Import Qz3ab Qz11ed Qz382 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz3ac Qz319 Qz5be.
Import Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9 Qzbcc Qzab2 Qz873.
Import Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb Qzcef Qzfdd Qzfde.
Import Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f Qz32a Qz23 Qz31b.
Import Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a Qz649 Qz629.
Import Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf Qzfe0 Qz5d5 Qz5bd.
Import Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330 Qz5fd Qz64e Qz389.
Import Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647 Qzff0 Qzfef.
Import Qzff1 Qz16f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1 Qzef Qzd0.
Import Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0 Qz2c5 Qz4e8 Qz610 Qz2ec.
Import Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f Qze80 Qz456 Qz2df Qze83 Qze84.
Import Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9.
Import LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc Qz6f5 Qz1000 Qz1001 Qz1002.
Import Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6 Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006.
Import Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7 Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2.
Import Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906 Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136.
Import Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51 Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b.
Import Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157 Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099.
Import Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f.
Import Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff.
Import Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453 Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd.
Import Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03.
Import Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55.
Import Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9.
Import Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1.
Import Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663.
Import Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455 Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb.
Import Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5 Qz11e6 Qzde0 Qz11f6 Qz87.
Import Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337 Qz369 Qz7e.
Import Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf Qz393 Qz35d.
Import Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396 Qz1c Qz26.
Import Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d.
Import Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc Qz2e0 Qz45b.
Import Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* frame_start's entry store: frame_start is called only from start_child and process_message, and
   ctkn requires the fresh-record flag at every call to frame_start. Its body is checked with the
   flag set on entry. *)
Fixpoint ctkn(se:senv)(fl:bool)(p:prog 64):bool:=match p with
| Seq a b=>ctkn se fl a && ctkn se(kpost fl a)b
| If _ a b=>ctkn se fl a && ctkn se fl b
| While _ b=>ctkn se(fl && keeps_key cck callowK b)b
| Dec y sh _ b=>ctkn((y,sh)::se)fl b
| DecCall y sh f _ b=>(negb(bool_decide(f=strlit "frame_start")) || fl) && ctkn((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl && callowK f))b
| panLang.Call o f _=>(negb(bool_decide(f=strlit "frame_start")) || fl) && match o with Some(_,Some(_,(key,h)))=>ctkn(srem key se)(fl && callowK f)h |_=>true end
| panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && match vsize se dv with Some n=>c+8*n<=?104 |None=>false end else true |None=>true end
| StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && (c+1<=?104) else true |None=>true end
| _=>true end.




Section CKN.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->fopen_obs q=true ->mapped s /\guest_arenas s.










End CKN.



(* A cur_cont store inside a frame_start activation, entered from a call in an activation of a
   ctkn-checked caller, misses every word below scratchStart. *)
End Qz11f9.

Module Qz11fa.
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
Import Qz1024 Qz102a Qz11f1 Qz75 Qz76 Qze43 Qz6b4 Qz63 Qzf3 Qz173 Qz8f Qz5f7 Qz318 Qz1e Qz11f3 Qz11f7 Qz17c Qze78 Qz11f8.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import Qz11f2 Qz11f5 Qz3ae Qz332 Qz7c1 Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c.
Import Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9.
Import Qz1b3 Qz81 Qz54 Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159.
Import Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6.
Import Qz473 Qze66 Qz4c0 Qz4b7 Qze67 Qze6a Qze68 Qz479 Qz31e Qze50.
Import Qzdf7 Qz2ac Qz120 Qzdb Qze1 Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f.
Import Qze71 Qz4f5 Qze8f Qze8e PlacedSites Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68.
Import Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca Qze89 Qzfcc SiteEm Qzfbe.
Import Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459.
Import Qz458 Qz45c Qze82 Qze78 Qzfd6 Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3.
Import Qze7a Qze7e Qze7d Qze77 CoreSites3 Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz67 Qz2ef.
Import Qz100f Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e.
Import Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d.
Import Qz1c6 Qz101e Qz97d Qz101f Qz1020 Qz1021 Qz1022 Qz1023 Qz11f4 Qz1029 Qzc54.
Import Qz3ab Qz11ed Qz382 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz3ac Qz319 Qz5be.
Import Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9 Qzbcc Qzab2 Qz873.
Import Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb Qzcef Qzfdd Qzfde.
Import Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f Qz32a Qz23 Qz31b.
Import Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a Qz649 Qz629.
Import Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf Qzfe0 Qz5d5 Qz5bd.
Import Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330 Qz5fd Qz64e Qz389.
Import Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647 Qzff0 Qzfef.
Import Qzff1 Qz16f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1 Qzef Qzd0.
Import Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0 Qz2c5 Qz4e8 Qz610 Qz2ec.
Import Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f Qze80 Qz456 Qz2df Qze83 Qze84.
Import Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9.
Import LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc Qz6f5 Qz1000 Qz1001 Qz1002.
Import Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6 Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006.
Import Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7 Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2.
Import Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906 Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136.
Import Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51 Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b.
Import Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157 Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099.
Import Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f.
Import Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff.
Import Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453 Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd.
Import Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03.
Import Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55.
Import Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9.
Import Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1.
Import Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663.
Import Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455 Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb.
Import Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5 Qz11e6 Qzde0 Qz11f6 Qz87.
Import Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337 Qz369 Qz7e.
Import Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf Qz393 Qz35d.
Import Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396 Qz1c Qz26.
Import Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d.
Import Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc Qz2e0 Qz45b.
Import Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qz11f9 Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff4 Qzff6 Qzff7 Qze86.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* R3: frame_exception's `st cur_cont + 32, 1`. frame_exception is called only from frame_start
   (failure path, before frame_start moves cur_cont) and from run_frames' rf_handler. Its body passes
   ctkn from the flag "cur_cont holds a record in [scratchStart, scratchEnd]", so each case reduces
   to that flag at the frame_exception call state. *)
Definition fexc:=strlit "frame_exception".






(* Arena pointers at every reached frame_exception call. *)







(* The run_frames invariant gives the flag: cur_cont = rec, rec+104<=ev<=scratchEnd-280 by the
   chain top, and scratchStart<=frame_mem_ptr<=scratch_ptr<=rec by the arenas and scratch_order. *)


(* pop_branch_low's handler invariant: the finish_child evm-exception postcondition (Pz, Oz in
   pop_branch_low) transfers to the rf_handler state, whose memory and globals are those of z1. *)



(* ctkr r: ctkn with the flag required at calls to r instead of frame_start. *)
Fixpoint ctkr(r:funname)(se:senv)(fl:bool)(p:prog 64):bool:=match p with
| Seq a b=>ctkr r se fl a && ctkr r se(kpost fl a)b
| If _ a b=>ctkr r se fl a && ctkr r se fl b
| While _ b=>ctkr r se(fl && keeps_key cck callowK b)b
| Dec y sh _ b=>ctkr r((y,sh)::se)fl b
| DecCall y sh f _ b=>(negb(bool_decide(f=r)) || fl) && ctkr r((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl && callowK f))b
| panLang.Call o f _=>(negb(bool_decide(f=r)) || fl) && match o with Some(_,Some(_,(key,h)))=>ctkr r(srem key se)(fl && callowK f)h |_=>true end
| panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && match vsize se dv with Some n=>c+8*n<=?104 |None=>false end else true |None=>true end
| StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck) then fl && (c+1<=?104) else true |None=>true end
| _=>true end.


Section CKR.
Context {F:Type}(fr:funname)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->fopen_obs q=true ->mapped s /\guest_arenas s.




End CKR.



Section Act.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis C:code en=guest_table.
Hypothesis HOall:forall q0 t,reached root en q0 t ->fopen_obs q0=true ->mapped t /\guest_arenas t.


(* A cur_cont store in the activation of g, entered from a reached call with the flag set,
   when g's body passes ctkn from true. *)


(* The flag at a call to r inside the activation of g, when g's body passes ctkr r. *)


(* The flag at a frame_start call inside a ctkn-checked caller activation entered from false. *)


(* R3, frame_start failure path: caller (start_child or process_message, ctkn from false) ->
   frame_start (ctkr fexc from true) -> frame_exception (ctkn from true). *)


(* R3, run_frames path: at a reached rf_handler call with the run_frames invariant and arena
   pointers (fexc_arenas), the frame_exception store misses every word below scratchStart. *)


End Act.
End Qz11fa.

Module Qz11fb.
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
Import Qz1024 Qz102a Qz11f1 Qz75 Qz76 Qze43 Qz6b4 Qz63 Qzf3 Qz173 Qz8f Qz5f7 Qz318 Qz1e Qz11f3 Qz11f7 Qz17c Qze78 Qz11f8.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import Qz11f2 Qz11f5 Qz3ae Qz332 Qz7c1 Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c.
Import Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9.
Import Qz1b3 Qz81 Qz54 Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159.
Import Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6.
Import Qz473 Qze66 Qz4c0 Qz4b7 Qze67 Qze6a Qze68 Qz479 Qz31e Qze50.
Import Qzdf7 Qz2ac Qz120 Qzdb Qze1 Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f.
Import Qze71 Qz4f5 Qze8f Qze8e PlacedSites Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68.
Import Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca Qze89 Qzfcc SiteEm Qzfbe.
Import Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459.
Import Qz458 Qz45c Qze82 Qze78 Qzfd6 Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3.
Import Qze7a Qze7e Qze7d Qze77 CoreSites3 Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz67 Qz2ef.
Import Qz100f Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e.
Import Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d.
Import Qz1c6 Qz101e Qz97d Qz101f Qz1020 Qz1021 Qz1022 Qz1023 Qz11f4 Qz1029 Qzc54.
Import Qz3ab Qz11ed Qz382 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz3ac Qz319 Qz5be.
Import Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9 Qzbcc Qzab2 Qz873.
Import Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb Qzcef Qzfdd Qzfde.
Import Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f Qz32a Qz23 Qz31b.
Import Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a Qz649 Qz629.
Import Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf Qzfe0 Qz5d5 Qz5bd.
Import Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330 Qz5fd Qz64e Qz389.
Import Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647 Qzff0 Qzfef.
Import Qzff1 Qz16f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1 Qzef Qzd0.
Import Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0 Qz2c5 Qz4e8 Qz610 Qz2ec.
Import Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f Qze80 Qz456 Qz2df Qze83 Qze84.
Import Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9.
Import LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc Qz6f5 Qz1000 Qz1001 Qz1002.
Import Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6 Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006.
Import Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7 Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2.
Import Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906 Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136.
Import Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51 Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b.
Import Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157 Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099.
Import Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f.
Import Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff.
Import Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453 Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd.
Import Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03.
Import Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55.
Import Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9.
Import Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1.
Import Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663.
Import Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455 Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb.
Import Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5 Qz11e6 Qzde0 Qz11f6 Qz87.
Import Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337 Qz369 Qz7e.
Import Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf Qz393 Qz35d.
Import Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396 Qz1c Qz26.
Import Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d.
Import Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9 Qz93 Qz3e9.
Import Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449.
Import Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc Qz2e0 Qz45b.
Import Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qz11f9 Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff4 Qzff6 Qzff7 Qze86.
Import Qz11fa.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The reached run_frames handler: every rf_handler state that a run_frames activation reaches
   satisfies frame_inv, given frame_inv at the activation's entry. The proof inverts the local
   reach relation along the run_frames spine and reuses rf_iter, disp_run, frag_inv and
   marked_finish_child_evm_R; the other branches cannot reach a frame_exception call. *)
Fixpoint has_fexc(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>has_fexc a || has_fexc b
| While _ b|Dec _ _ _ b=>has_fexc b
| DecCall _ _ f _ b=>bool_decide(f=fexc) || has_fexc b
| panLang.Call o f _=>bool_decide(f=fexc) || match o with Some(_,Some(_,(_,h)))=>has_fexc h |_=>false end
| _=>false end.



















Lemma lreach_dec_inv {F} y sh ex b(e:state 64 F) q x:lreach(Dec y sh ex b)e q x ->
(q=Dec y sh ex b /\x=e) \/exists v,eval e ex=Some v /\sh=shape_of v /\lreach b(set_var y v e)q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(v & Ev & Sh & A)].
- inversion L;subst;right;eexists;split;[eassumption|split;[first[eassumption|reflexivity]|apply lr0]].
- right;exists v;split;[exact Ev|split;[exact Sh|exact(lrs _ _ _ _ _ _ A L)]].
Qed.
Lemma lreach_seq_inv {F} a b(e:state 64 F) q x:lreach(Seq a b)e q x ->
(q=Seq a b /\x=e) \/lreach a e q x \/exists u,evaluate(a,e)=(None,u) /\lreach b u q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|[A|(w & Ew & A)]].
- inversion L;subst;[right;left;apply lr0|right;right;eexists;split;[eassumption|apply lr0]].
- right;left;exact(lrs _ _ _ _ _ _ A L).
- right;right;exists w;split;[exact Ew|exact(lrs _ _ _ _ _ _ A L)].
Qed.
Lemma lreach_if_inv {F} g a b(e:state 64 F) q x:lreach(If g a b)e q x ->
(q=If g a b /\x=e) \/exists w,eval e g=Some(ValWord w) /\lreach(if negb(bool_decide(w=n2w 0))then a else b)e q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(w & G & A)].
- inversion L;subst;right;eexists;split;[eassumption|apply lr0].
- right;exists w;split;[exact G|exact(lrs _ _ _ _ _ _ A L)].
Qed.
Lemma lreach_call_inv {F} o f args(e:state 64 F) q x:lreach(panLang.Call o f args)e q x ->
(q=panLang.Call o f args /\x=e) \/exists dst tag key h body ls rt exn u sh,o=Some(dst,Some(tag,(key,h))) /\entry_call e f args body ls rt /\
evaluate(body,set_locals ls(dec_clock e))=(Some(Exception tag exn),u) /\FLOOKUP(eshapes e)tag=Some sh /\shape_of exn=sh /\
is_valid_value e Local key exn=true /\lreach h(set_var key exn(set_locals(locals e)u))q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(dst & tag & key & h & body & ls & rt & exn & u0 & sh & Eo & En & Bb & Sp & Sx & Vv & A)].
- inversion L;subst;right;do 10 eexists;split;[reflexivity|].
do 5(split;[first[eassumption|reflexivity]|]);apply lr0.
- right;exists dst,tag,key,h,body,ls,rt,exn,u0,sh;do 6(split;[assumption|]);exact(lrs _ _ _ _ _ _ A L).
Qed.
Inductive witer {F}(g:exp 64)(p:prog 64)(e:state 64 F):state 64 F->Prop:=
| wi0:witer g p e e
| wi1 w wv r u:witer g p e w ->eval w g=Some(ValWord wv) ->wv<>n2w 0 ->clock w<>0 ->evaluate(p,dec_clock w)=(r,u) ->(r=None \/r=Some Continue) ->witer g p e u.
Lemma lreach_while_inv {F} g p(e:state 64 F) q x:lreach(While g p)e q x ->exists w,witer g p e w /\
((q=While g p /\x=w) \/exists wv,eval w g=Some(ValWord wv) /\wv<>n2w 0 /\clock w<>0 /\lreach p(dec_clock w)q x).
Proof.
induction 1 as[|p0 s q u R IH L];[exists e;split;[apply wi0|left;split;reflexivity]|].
destruct IH as(w & Wi & [[-> ->]|(wv & G & Nz & Ck & A)]).
- inversion L;subst.
+ eexists;split;[exact Wi|right;eexists;split;[eassumption|split;[eassumption|split;[eassumption|apply lr0]]]].
+ eexists;split;[eapply wi1;eassumption|left;split;reflexivity].
- exists w;split;[exact Wi|right;exists wv;split;[exact G|split;[exact Nz|split;[exact Ck|exact(lrs _ _ _ _ _ _ A L)]]]].
Qed.




Section RH.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.


(* disp_run's callee summary, rebuilt from the exported disp_run. *)


(* Every node a disp_ok Off fragment locally reaches either calls no frame_exception, or is
   disp_ok in some phase, with frame_inv when the phase is Off. *)
Definition dinv(q:prog 64)(x:state 64 F):=has_fexc q=false \/exists ph,disp_ok ph q=true /\(ph=Off ->frame_inv base oev ocont x).






(* rf_pop: the frame_exception call reached in the finish_child handler. *)






(* One loop iteration: both frame_exception calls (dispatch handler and finish_child handler). *)


(* The reached run_frames handlers: every frame_exception call that a run_frames activation,
   entered with frame_inv, locally reaches has frame_inv at the call state. *)


End RH.
End Qz11fb.

Module Qz11fc.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qzef Qzd0 Qzed Qzf0 Qzd4 Qz2c.
Import Qzf1.
Import Qz4c Qz42.
Import Qz3a0 Qz2b5 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55.
Import Qz81 Qze1 Qz17a Qze74 Qz88c.
Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qze75 Qzdbc Qz6f5 Qz6b4 Qzf3.
Import Parameters.
Import Qze8e Qzff4.
Import Qzfd1 Qze86 Qz459 Qzffe Qzfff.
Import Qz1000 Qz11ef Qz11ee Qz318 Qz44a Qz11f0 Qz49e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section PmEntry.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis ResLA:residual_low_av W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->calls_here p g args ->
entry_call s g args q ls rt ->forall a,low a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->calls_here p(strlit "child_message")args ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.


Ltac feed H:=repeat lazymatch type of H with
| forall _:word 64,_=>fail
| forall _:funname->bool,_=>specialize(H W)
| forall _:_,_=>specialize(H ltac:(assumption)) end.

(* A finish selector reached from a process_message activation entered as pm_low requires (pm_open_ready) has the
   ordered frame stack: the guard and depth0_prepare branch cannot reach it, the base frame_open gives frame_inv
   (as in pm_low), depth_low keeps it through a completed depth branch, and pm_rest_selector finishes. *)


End PmEntry.
End Qz11fc.

Module Qz11fd.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qzef Qzd0 Qzed Qzf0 Qzd4 Qz2c.
Import Qzf1.
Import Qz4c Qz42.
Import Qz3a0 Qz2b5 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55.
Import Qz81 Qze1 Qz17a Qze74 Qz88c.
Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qze75 Qzdbc Qz6f5 Qz6b4 Qzf3.
Import Parameters.
Import Qze8e Qzff4.
Import Qzfd1 Qze86 Qz459 Qzffe Qzfff.
Import Qz1000 Qz11ef Qz11ee Qz318 Qz44a Qz11f0 Qz49e.
Import Qz11fb.
Import alignment.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import Qz1024 Qz102a Qz11f1 Qz75 Qz76 Qze43 Qz173 Qz5f7 Qz1e Qz11f3 Qz11f7 Qz11f8.
Import Qz11f2 Qz11f5 Qz3ae Qz332 Qz7c1 Qz2c8 Qz899 Qz8b0 Qz378 Qz101d Qz4a Qz8b1.
Import Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz54 Qz8b6 Qzd65 Qzd66 Qzddd Qz159 Qz4f.
Import Qzdde Qze65 Qz2ee Qz3c8 Qzc Qz10 Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz479 Qze50 Qzdf7 Qz120 Qzdb Qze6b Qze6c.
Import Qz477 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f PlacedSites Qzfc7 Qzfc8 Qzfc9 Qz4c4.
Import Qzf24 Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca Qzfcc SiteEm.
Import Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd6.
Import HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a CoreSites3 Qz100d Qz17d Qz9d Qz1a8.
Import Qz100e Qz2ef Qz100f Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzf9e.
Import Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz1c6.
Import Qz101e Qz97d Qz101f Qz1020 Qz1021 Qz1022 Qz1023 Qz11f4 Qz1029 Qzc54 Qz3ab.
Import Qz11ed Qz382 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz3ac Qz5be Qz11e9 Qz11df.
Import Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9 Qzbcc Qzab2 Qz873 Qz874.
Import Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb Qzcef Qzfdd Qzfde Qzbce Qzab1.
Import Qz150 Qz898 Qzcf0 Qz5c0 Qz44f Qz32a Qz23 Qz31b Qz31f Qz6ad.
Import Qzcfc Qz45a Qzaac Qz3de Qz41a Qz64a Qz649 Qz629 Qz627 Qz3b3 Qz5f9.
Import Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf Qzfe0 Qz5d5 Qz5bd Qz61c.
Import Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330 Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97.
Import Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647 Qzff0 Qzfef Qzff1 Qz16f Qz5bb.
Import Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1 Qz1001 Qz1002 Qz4a2.
Import Qz1003 Qz1007 Qz450 Qz4a6 Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75.
Import Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7 Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5.
Import Qz679 Qzbfc Qz1197 Qz8b8 Qz906 Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca.
Import Qz876 Qz6ac Qzccc Qz10aa Qzd51 Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f.
Import Qz1182 Qz1180 Qz114a Qz111f Qz1157 Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181.
Import Qzde2 Qzd60 Qz670 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08.
Import Qz184 Qz662 Qz11e3 Qz957 Qzaff Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890.
Import Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453 Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676.
Import Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5.
Import Qz8fd Qz8fe Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d.
Import Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63.
Import Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f.
Import Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3.
Import Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07.
Import Qzd5f Qzd6f Qz6a8 Qzdda Qz455 Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e.
Import Qz927 Qze2f Qz64 Qz11e4 Qz11e5 Qz11e6 Qzde0 Qz11f6 Qz87 Qz4e.
Import Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337 Qz369 Qz7e Qz2d7.
Import Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf Qz393 Qz35d.
Import Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396 Qz1c Qz26 Qz1c5.
Import Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9 Qz93 Qz3e9 Qz3e8.
Import Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449 Qz411.
Import Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc Qz2e0 Qz45b Qz45f.
Import Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460 Qz11f9 Qze8b Qz481.
Import Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fa Qz11fc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The run_frames frame_exception sites of an initialized process_message activation: from a
   process_message activation entered as pm_low requires (pm_open_ready), the run_frames call it
   locally reaches has frame_inv (base frame_open, depth branch, snapshot, the cur_cont+24 store and
   frame_start keep it, as in pm_entry_selector), and every frame_exception call that the run_frames
   activation locally reaches then has frame_inv by rf_fexc_inv. *)
Fixpoint hasc(r:funname)(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>hasc r a || hasc r b
| While _ b|Dec _ _ _ b=>hasc r b
| DecCall _ _ f _ b=>bool_decide(f=r) || hasc r b
| panLang.Call o f _=>bool_decide(f=r) || match o with Some(_,Some(_,(_,h)))=>hasc r h |_=>false end
| _=>false end.
Lemma lchild_hasc {F} r p(s:state 64 F) q u:lchild p s q u ->hasc r q=true ->hasc r p=true.
Proof.
destruct 1;cbn[hasc];intros Hq;
first[exact Hq|rewrite Hq;reflexivity|rewrite Hq;apply orb_true_r|destruct(negb _);rewrite Hq;[reflexivity|apply orb_true_r]].
Qed.
Lemma lreach_hasc {F} r root(e:state 64 F) q x:lreach root e q x ->hasc r q=true ->hasc r root=true.
Proof. induction 1 as[|p s q u R IH L];[auto|intros Hq;exact(IH(lchild_hasc r p s q u L Hq))]. Qed.
Lemma hasc_here r q args:calls_here q r args ->hasc r q=true.
Proof.
intros H;destruct q;cbn[calls_here]in H;try contradiction;destruct H as[-> _];cbn[hasc];
rewrite bool_decide_eq_true_2 by reflexivity;reflexivity.
Qed.
Lemma no_call_reach {F} r p(e x:state 64 F) q args:lreach p e q x ->calls_here q r args ->hasc r p=false ->False.
Proof. intros L Hq N;rewrite(lreach_hasc r p e q x L(hasc_here r q args Hq))in N;discriminate N. Qed.
Lemma lreach_deccall_inv {F} k sh f args b(e:state 64 F) q x:lreach(DecCall k sh f args b)e q x ->
(q=DecCall k sh f args b /\x=e) \/exists body ls rt val u,Qz81.entry_call e f args body ls rt /\
evaluate(body,set_locals ls(dec_clock e))=(Some(panSem.Return val),u) /\shape_of val=sh /\shape_of val=rt /\
lreach b(set_var k val(set_locals(locals e)u))q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(body & ls & rt & val & u0 & En & Bb & S1 & S2 & A)].
- inversion L;subst;right;do 5 eexists;do 4(split;[first[eassumption|reflexivity]|]);apply lr0.
- right;exists body,ls,rt,val,u0;do 4(split;[assumption|]);exact(lrs _ _ _ _ _ _ A L).
Qed.
Lemma plain_call_none {F}(y y':state 64 F) f args:evaluate(panLang.Call(Some(None,None))f args,y)=(None,y') ->
exists pc ls sh v u,Qz81.entry_call y f args pc ls sh /\evaluate(pc,set_locals ls(dec_clock y))=(Some(panSem.Return v),u) /\
shape_of v=sh /\y'=set_locals(locals y)u.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock y=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[o u]eqn:B.
destruct o as[[| | | |v|tag exn|event]|];try discriminate E.
destruct(negb _)eqn:Sh in E;[discriminate E|];apply Bool.negb_false_iff,bool_decide_spec in Sh.
injection E as <-;exists pc,ls,sh,v,u;split;[exists vs;auto|split;[exact B|split;[first[exact Sh|exact(eq_sym Sh)]|reflexivity]]].
Qed.

Section PmFexc.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis ResLA:residual_low_av W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->calls_here p g args ->
Qz81.entry_call s g args q ls rt ->forall a,low a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->calls_here p(strlit "child_message")args ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
Qz81.entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.


Ltac feed H:=repeat lazymatch type of H with
| forall _:word 64,_=>fail
| forall _:funname->bool,_=>specialize(H W)
| forall _:_,_=>specialize(H ltac:(assumption)) end.







Lemma skip_run(y:state 64 F):evaluate(panLang.Skip,y)=(None,y).
Proof. rewrite evaluate_eqn;reflexivity. Qed.
(* The run_frames call of an initialized process_message activation has frame_inv. *)


(* Composition: every frame_exception call that the run_frames activation of an initialized
   process_message activation locally reaches has frame_inv. *)


(* R3 at the run_frames handlers of an initialized process_message activation: the
   frame_exception cur_cont store misses every word below scratchStart, given the arena pointers
   at the frame_exception call (fexc_arenas) and mapped/guest_arenas at frame_open observers. *)


End PmFexc.
End Qz11fd.

Module Qz11fe.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qzef Qzd0 Qzed Qzf0 Qzd4 Qz2c.
Import Qzf1.
Import Qz4c Qz42.
Import Qz3a0 Qz2b5 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55.
Import Qz81 Qze1 Qz17a Qze74 Qz88c.
Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qze75 Qzdbc Qz6f5 Qz6b4 Qzf3.
Import Parameters.
Import Qze8e Qzff4.
Import Qzfd1 Qze86 Qz459 Qzffe Qzfff.
Import Qz1000 Qz11ef Qz11ee Qz318 Qz44a Qz11f0 Qz49e Qz11fc Qz1001 Qz1b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import alist.

Definition pm_name:=strlit "process_message".
Definition rf_allowed f:=negb(bool_decide(f=strlit "run_frames")).
(* Every function other than process_message and run_frames excludes the selector and never calls run_frames;
   process_message is the only caller of run_frames. *)





Definition pm_entry_ok(it:funname*(list(varname*shape)*(prog 64*shape))):bool:=
bool_decide(fst it=pm_name) ||negb(rf_allowed(fst it)) ||excludes_site sel_mark rf_allowed(fst(snd(snd it))).




Strategy opaque [pm_entry_ok].
Local Transparent guest_table.


Local Opaque guest_table.






(* Every point reached from a root that excludes the selector (calls to process_message allowed) is still excluded
   or lies inside a process_message activation entered on the way. *)



(* A process_message activation that is ready in the sense of BoMessageRuns.process_run_ready (the instantiation of
   pm_low used by process_message_word) has the ordered frame stack at each finish selector it reaches. *)



(* Composed: at every finish selector reached from a root that excludes it outside process_message, given readiness of
   each reached process_message activation, the ordered frame stack holds. *)




(* The initialized instance: SourceEntry.entry_call. *)
End Qz11fe.

Module Qz11ff.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qzef Qzd0 Qzed Qzf0 Qzd4 Qz2c.
Import Qzf1.
Import Qz4c Qz42.
Import Qz3a0 Qz2b5 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55.
Import Qz81 Qze1 Qz17a Qze74 Qz88c.
Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qze75 Qzdbc Qz6f5 Qz6b4 Qzf3.
Import Parameters.
Import Qze8e Qzff4.
Import Qzfd1 Qze86 Qz459 Qzffe Qzfff.
Import Qz1000 Qz11ef Qz11ee Qz318 Qz44a Qz11f0 Qz49e.
Import Qz11fb.
Import alignment.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import Qz1024 Qz102a Qz11f1 Qz75 Qz76 Qze43 Qz173 Qz5f7 Qz1e Qz11f3 Qz11f7 Qz11f8.
Import Qz11f2 Qz11f5 Qz3ae Qz332 Qz7c1 Qz2c8 Qz899 Qz8b0 Qz378 Qz101d Qz4a Qz8b1.
Import Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz54 Qz8b6 Qzd65 Qzd66 Qzddd Qz159 Qz4f.
Import Qzdde Qze65 Qz2ee Qz3c8 Qzc Qz10 Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz479 Qze50 Qzdf7 Qz120 Qzdb Qze6b Qze6c.
Import Qz477 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f PlacedSites Qzfc7 Qzfc8 Qzfc9 Qz4c4.
Import Qzf24 Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca Qzfcc SiteEm.
Import Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd6.
Import HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a CoreSites3 Qz100d Qz17d Qz9d Qz1a8.
Import Qz100e Qz2ef Qz100f Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzf9e.
Import Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz1c6.
Import Qz101e Qz97d Qz101f Qz1020 Qz1021 Qz1022 Qz1023 Qz11f4 Qz1029 Qzc54 Qz3ab.
Import Qz11ed Qz382 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz3ac Qz5be Qz11e9 Qz11df.
Import Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9 Qzbcc Qzab2 Qz873 Qz874.
Import Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb Qzcef Qzfdd Qzfde Qzbce Qzab1.
Import Qz150 Qz898 Qzcf0 Qz5c0 Qz44f Qz32a Qz23 Qz31b Qz31f Qz6ad.
Import Qzcfc Qz45a Qzaac Qz3de Qz41a Qz64a Qz649 Qz629 Qz627 Qz3b3 Qz5f9.
Import Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf Qzfe0 Qz5d5 Qz5bd Qz61c.
Import Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330 Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97.
Import Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647 Qzff0 Qzfef Qzff1 Qz16f Qz5bb.
Import Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1 Qz1002 Qz4a2.
Import Qz1003 Qz1007 Qz450 Qz4a6 Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75.
Import Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7 Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5.
Import Qz679 Qzbfc Qz1197 Qz906 Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca.
Import Qz876 Qz6ac Qzccc Qz10aa Qzd51 Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f.
Import Qz1182 Qz1180 Qz114a Qz111f Qz1157 Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181.
Import Qzde2 Qzd60 Qz670 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08.
Import Qz184 Qz662 Qz11e3 Qz957 Qzaff Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890.
Import Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453 Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676.
Import Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5.
Import Qz8fd Qz8fe Qz8ff Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d.
Import Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63.
Import Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f.
Import Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3.
Import Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07.
Import Qzd5f Qzd6f Qz6a8 Qzdda Qz455 Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e.
Import Qz927 Qze2f Qz64 Qz11e4 Qz11e5 Qz11e6 Qzde0 Qz11f6 Qz87 Qz4e.
Import Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337 Qz369 Qz7e Qz2d7.
Import Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf Qz393 Qz35d.
Import Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396 Qz1c Qz26 Qz1c5.
Import Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9 Qz93 Qz3e9 Qz3e8.
Import Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447 Qz448 Qz449 Qz411.
Import Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc Qz2e0 Qz45b Qz45f.
Import Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460 Qz11f9 Qze8b Qz481.
Import Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fa Qz11fc.
Import Qz11fd Qz8b8 Qz1001 Qz11ef.
Import Qz895 Qz1008 Qz11fe Qz466.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* R3 as an observed store: every cur_cont store executed in a frame_exception activation that is
   reached inside a process_message activation entered from a reached call (with selector_run_ready
   at that entry) misses every word below scratchStart. activation_split on the frame_exception call
   names its caller: run_frames (whose call sits in the process_message body itself) or frame_start
   (called from the process_message body or from a start_child activation); a nested process_message
   activation is unreachable. *)
Local Transparent guest_table.


Local Opaque guest_table.
















(* No process_message call is reached inside a process_message activation. *)


Lemma lookup_body {F}(s:state 64 F) f args b ls rt ps bb sh:code s=guest_table ->Qz81.entry_call s f args b ls rt ->
FLOOKUP guest_table f=Some(ps,(bb,sh)) ->b=bb.
Proof.
intros C(vs & _ & L & _) Lk;unfold lookup_code in L;rewrite C,Lk in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L].
Qed.
Lemma fs_lookup:exists ps,FLOOKUP guest_table(strlit "frame_start")=Some(ps,(function_body guestFn_frame_start,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
End Qz11ff.
