From Candidate Require Import ProofBatch0059 ProofBatch0053 ProofBatch0051 ProofBatch0039 ProofBatch0012 ProofBatch0010 ProofBatch0002 ProofBatch0044 ProofBatch0040 ProofBatch0006 ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0021 ProofBatch0011 ProofBatch0055 ProofBatch0054 ProofBatch0052 ProofBatch0038 ProofBatch0034 ProofBatch0001 ProofBatch0060 ProofBatch0089 ProofBatch0027 ProofBatch0022 ProofBatch0024 ProofBatch0023 ProofBatch0003 ProofBatch0042 ProofBatch0048 ProofBatch0056 ProofBatch0014 ProofBatch0075 ProofBatch0061 ProofBatch0062 ProofBatch0041 ProofBatch0050 ProofBatch0073 ProofBatch0043 ProofBatch0025 ProofBatch0045 ProofBatch0066 ProofBatch0063 ProofBatch0071 ProofBatch0067 ProofBatch0070 ProofBatch0077 ProofBatch0076 ProofBatch0028 ProofBatch0029 ProofBatch0049 ProofBatch0078 ProofBatch0036 ProofBatch0064 ProofBatch0058 ProofBatch0057 ProofBatch0037 ProofBatch0065 ProofBatch0069 ProofBatch0013 ProofBatch0030 ProofBatch0035 ProofBatch0009 ProofBatch0080 ProofBatch0081 ProofBatch0082 ProofBatch0031 ProofBatch0033 ProofBatch0068 ProofBatch0016 ProofBatch0088 ProofBatch0015 ProofBatch0085 ProofBatch0086 ProofBatch0087 ProofBatch0083 ProofBatch0008 ProofBatch0026 ProofBatch0032 ProofBatch0005 ProofBatch0019 ProofBatch0020.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require ZArith Relations.Relation_Operators Relations.

Module Qz1f80.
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
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Import Qz1030 Qzde4 Qz8d5 Qz103a.
Import SourceSemantics.
Import Qz103c Qzde2 Qz103b Qz1054 Qzcdb Qz8d7 Qzcee Qzd14 Qz5d5 Qz44f Qz8e9 Qz23 Qz8b8.

Import Qz10ce Qz1f7f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).

(* block_lookup_tail inside idx_start_account keeps owned block/transaction-group words above the nibble buffer and sponge. *)
Theorem withdrawal_lookup_owned input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->
FLOOKUP(globals entry)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->
w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->memory t a=memory s a.
Proof.
intros D start Root At Nib NibBs SpBs G Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cs.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr rv (reached_root _ _) Cs Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)].
- change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder /\
forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->
w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->memory(state_frame t)a=memory s a).
rewrite Fr;split;[exact G|reflexivity].
- destruct(block_mark_from_peer_owned en fin bs pl rows n bo arr tx log builder addr val
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))
ltac:(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G) Arg Fit
ltac:(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query) Mark)as(New & Keep).
assert(Gb:active_block_transaction_tables before bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_ & _ & _ & Closed & Key).
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
pose proof Gb as(hp & xs & ys & H & Al & Max & BL & TL & _ & _ & _ & _ & _ & _ & Bounds).
split.
+ change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit.
exact(withdrawal_group_witness_return input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv D Full Nb NibBs U P Gb SpBs Read Time).
+ intros b len a Own C NibA SpA.
destruct(Bounds b len Own)as(_ & _ & Top).
pose proof(witness_word_kept before last a rv (path_code _ _ (proj1 M) _ _ Full)
(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Full H Max ltac:(unfold contained_word in C;lia) Nb NibA SpA U P Read Time) Read)as W.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Eq.
change(memory last a=memory en a);rewrite W;change(memory(state_frame before)a=memory en a);rewrite Back;exact(Keep b len a Own C).
Qed.
End Qz1f80.

Module Qz1f81.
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
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Parameters.
Import Qz102e Qz103a Qz1091 Qz629 Qz10bd Qz10ca Qz378 Qz2db Qz5be Qz17c Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz1e Qz31b Qz44f Qz7c1 Qz628 Qzccc Qzad2 Qz318 Qz6ad Qz5bf Qz1084 Qz10cb Qz55.
Import Qz10cc Qz1052 Qz107e Qz107b Qz10c7 Qz103b Qz10bf Qze97 Qz107a Qz104a.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz10e1 Qz10cd Qz632 Qz600.
Import Qz10e5 Qz10e7 Qze99 Qze98 Qze50 Qz1c7 Qz670 Qz17c.
Import Qz10e8 Qz10e9 Qz183f.
Theorem withdrawal_index_alloc_output {F}(s t:state 64 F) bs pl rows n bo arr tx log buf rv:
mapped s -> has_word s(strlit "kb")buf ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
active_builder_index s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) buf ->
w2n bo+72<=w2n arr -> w2n bo+72<=w2n buf -> w2n buf+64<=w2n tx ->
evaluate(alloc_body,s)=(Some(panSem.Return rv),t) ->
forall a,contained_word bo 72 a ->memory t a=memory s a.
Proof.
intros M KB Group Index BoArr BoBuf BufTx Run a Cell.
pose proof Group as(hp & old & fresh & H & Al & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
assert(Own:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx bo 72)
by(left;unfold withdrawal_block_regions;right;right;right;left;left;right;left;auto).
destruct(Bounds bo 72 Own)as(Low & _ & End).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Rest).
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
refine(allocated_builder_index_word false alloc_body s s t a buf hp rv M Fit _ H _ Max _ (reached_root _ _) KB Run);
try solve[unfold contained_word in Cell;lia].
intros vs cmd ls rt en fin val Look Site Do.
lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(builder_fill_setter_source false s en (proj1 M) Site)as(tab & key & value & Global & Tab & Key & Val).
destruct(observed_output_floor table_set_entry_observer alloc_body s en setter (w2n hp)
setter_floor_checked (proj1 M) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Site eq_refl)as(h & Heap & Grow & Limit).
destruct(incoming_index_destination s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) buf M KB Fit Group
(active_index_before_allocation _ _ _ _ _ _ _ _ _ _ _ Index) hp old fresh H B T Gr en tab h Site Global Heap)
as(q & Address & Ready & Apart).
rewrite(proj2(reached_keeps_key _ _ (proj1 fill_preserves_builder_index) _ _ _ _ (proj1 M)(proj2 fill_preserves_builder_index) Site)),Name in Global.
injection Global as <-.
assert(Tq:has_word en(strlit "t")(table_address q))by(rewrite Address;exact Tab).
assert(Early:w2n bo+72<=w2n(table_address q))by(rewrite Address;lia).
exact(reusable_set_earlier_segment en fin h q key value val bo 72 a Ready Heap Limit
(path_mapped _ _ _ _ M Site) Tq Key Val Do Low ltac:(lia) Early Cell).
Qed.
End Qz1f81.

Module Qz1f82.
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
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Import Qz1030 Qzde4 Qz8d5 Qz103a.
Import SourceSemantics.
Import Qz103c Qzde2 Qz103b Qz1054 Qzcdb Qz8d7 Qzcee Qzd14 Qz5d5 Qz44f Qz8e9 Qz23 Qz8b8.
Import Qz10ce Qz1f7f.
Import Qz102d.
Import Qz450 Qz10cd Qz10cf Qz1051 Qz1052 Qz107b.
Import Qz117a Qz117b Qz10e9 Qz10e8 Qz10e5 Qz8b7.
Import alignment.
Import Parameters.
Import Qz117c Qz117d Qz1183 Qz1157 Qz1159 Qz1144 Qz111f Qz114e Qz1136 Qz116d Qz1180.
Import Qz114c.
Import Qz1049 Qz104a.
Import extra.
Import asm.
Import Qze7 Qz156 Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz42 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qz1d0 Qz710 Qz378 Qz1044 Qz679 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173.
Import Qz7ed.
Import Qz1f80 Qz1184 Qz1049 Qz8b8.
Import Qz1f81.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).

(* IDX assembly: idx_start_account keeps the block-output words bo..bo+72, via the invariant hooks of
   initialized_catalog_index_transfer_invariant with I x := forall a,contained_word bo 72 a ->memory x a=memory s a.
   Hook (i) key pieces: builder_key_piece_frame (bo+72<=buf). Hook (ii) block_lookup_tail: withdrawal_lookup_owned.
   Hook (iii) index_record_alloc false: withdrawal_index_alloc_output. *)
Theorem withdrawal_index_output input ctxt s0 k s t bs pl rows n bo arr tx log buf nib (cell:word 64) pins lower rv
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
w2n bs<=w2n bo ->w2n bo+72<=w2n buf ->
w2n bo+72<=w2n arr ->
forall a,contained_word bo 72 a ->memory t a=memory s a.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut
BsBo BoBuf BoArr.
set(I:=fun x:state 64 HostMemory.HostMemory=>forall a,contained_word bo 72 a ->memory x a=memory s a).
assert(OwnBo:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx bo 72)
by(left;unfold withdrawal_block_regions;right;right;right;left;left;right;left;auto).
refine(proj1(initialized_catalog_index_transfer_invariant input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor I D Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut
ltac:(intros a _;reflexivity) _ _ _)).
- intros p x y Piece Mx Kx Gx Ev Ix a C.
destruct(builder_key_piece_frame x y buf p Piece(proj1 Mx)Kx ltac:(pose proof(w2n_lt tx);lia)Ev)as(_ & Around).
change(memory y a=memory s a);rewrite(Around a ltac:(unfold contained_word in C;lia));exact(Ix a C).
- intros x y addr val At Gx Ax Fx Qx Ev Ix a C.
assert(Time:lower<=clock y)by(pose proof(reached_return_time _ _ _ _ At)as E;rewrite Run,Ev in E;cbn[snd]in E;lia).
destruct(withdrawal_lookup_owned input ctxt s0 k s x y bs pl rows n bo arr tx log builder addr nib lower val D Root At Nib
ltac:(lia) ltac:(lia) Gx Ax Fx Qx U P Ev Time)as(_ & Keep).
change(memory y a=memory s a);rewrite(Keep bo 72 a OwnBo C ltac:(unfold contained_word in C;lia) ltac:(unfold contained_word in C;lia));exact(Ix a C).
- intros x y val At Kx Gx Ix Ev Ix0 a C.
change(memory y a=memory s a);assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
rewrite(withdrawal_index_alloc_output x y bs pl rows n bo arr tx log buf val
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) At) Kx Gx Ix BoArr BoBuf Hi Ev a C);exact(Ix0 a C).
Qed.
End Qz1f82.

Module Qz1f83.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz670 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz1 Qz3 Qz5 Qz17c.
Import Qzd6e.
Import Qz103a.
Import SourceSemantics.
Import Qz103b Qz5d5 Qz44f Qz8e9 Qz23 Qz8b8.
Import Qz1051.
Import Qz10d6 Qz10d4 Qz10d7 Qz8e8 Qzab6 Qz5ff Qz628.
Import Qz1094 Qz10df Qz8b7.
Import alignment.
Import Qz1157 Qz111f Qz114e Qz116d Qz1180.
Import Parameters.
Import extra.
Import asm.
Import Qz1f82.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).

(* owned_catalog_iteration_index_change with the block-output frame: idx_start_account keeps bo..bo+72
   (FirstIndexOutput.withdrawal_index_output with the lead's allocation hook), given bs<=bo, bo+72<=buf, bo+72<=arr. *)
Theorem owned_index_output input ctxt s0 k body en fin w pl rows n bo arr idx buf (cell:word 64) pins (nib:word 64) lower b x u z val hp directory segments records zones floor:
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
w2n(w_bs w)<=w2n bo ->w2n bo+72<=w2n buf ->w2n bo+72<=w2n arr ->
forall a,contained_word bo 72 a ->memory z a=memory u a.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor BsBo BoBuf BoArr.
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
refine(withdrawal_index_output input ctxt s0 k u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w) buf nib cell pins lower val
hp directory segments records zones floor D (reached_trans _ _ _ _ _ _ Root Full) Key Ni NL Floor Before ltac:(lia) Align Hi(withdrawal_pinned_transaction_rows pins Off)G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _ BsBo BoBuf BoArr).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
exact(iteration_index_item_operand start x u pre (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) buf M (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ B It))) Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia) HH).
-
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia.
Qed.
End Qz1f83.

Module Qz1f84.
Import Qz629.
Import Qz8f2.
Import Qz5d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz5ff Qz1 Qz628.
Import Parameters.
Import Qz1e Qz18.
Import Qze3 Qz159.
Import SourceSemantics.
Import Qz2ac Qz23 Qz6a5 Qz184.
Import lemmas.
Import Qz450 Qzd4 Qz44f.
Import Qz54.
Import Qzc08.
Import Qz8c5.
Import Qz670.
Import alignment.
Import Qzd60 Qzd64.
Import extra.
Import option.
Import Qz118b Qz8b7.
Import asm.
Import list.
Import alist.
Import Qz8e9.
Import ffi.
Import Qz176d.
Import Qz6fe.
Import Qz111f Qz1180.
Import Qz116d.
Import Qz10e4 Qzed2.
Import Qz114e Qz1157.
Import Qzd6e.
Import Qz1051.
Import Qz103a.
Import Qz1030.
Import Qz10d6 Qz10d4.
Import Qz10bc Qz1094.
Import Qz10f3 Qz10dd Qz64f Qz10d2 Qz10d1 Qz10d0 Qz1032.
Import Qz1179 Qz1185 Qz114c Qz118a Qz1189 Qz1136.
Import Qz1033.
Import Qz1f7a Qz1f7b Qz1f7c Qz1f7d Qz1f83.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

(* withdrawal_merge_output with [IDX] discharged by owned_index_output (lead allocation hook, 953c10d0). *)
Theorem withdrawal_merge_output_idx input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_withdrawals)body ->reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(system_incorporate_call,en)=(None,fin) ->lower<=clock fin ->
active_block_transaction_tables en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
pinned_sources en(w_ts w)pins ->
scan_out en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
active_block_transaction_tables fin (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog fin (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor /\memory fin cell=memory en cell /\
(forall a,contained_word bo 72 a ->memory fin a=memory en a).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in *;set(tx:=w_ts w)in *;set(log:=w_log w)in *;set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(path_code _ _ (proj1 M) _ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
destruct(returning_merge_stages en fin C Merge)as(b & next & tail & z & val & B & Build & B0 & E & E0 & TailRun & Last & Clock).
pose proof(path_code _ _ C _ _ B)as Cb.
destruct(withdrawal_builder_account_stages b next Cb Build)as(first & mid & Here & Entry & Loop & Tail & Exit).

pose proof Group as(hp0 & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tx & _ & Gr & _).
destruct(row_binding_member en tx tx_rows fresh (Build_record_table 16 20 24 32) Tx (or_intror(or_introl eq_refl)))
as(pre & item & post & Row & Slot & Width & _).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:leaf_table_slot b tx 16(table_address item))by(change(leaf_table_slot(state_frame b)tx 16(table_address item));rewrite B0;exact Slot).
assert(Peer:account_write_member en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,state_frame(state_frame x)=state_frame x)
by(intros [];reflexivity).
destruct(withdrawal_key_at_merge en bo arr idx w W
(initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(KeyId & KeyLow & KeyEnd).
change(w2n bs+80<=w2n(block_key_address bs))in KeyLow.
change(w2n(block_key_address bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & Log & Out & _).
change(w_buf w=block_key_address bs)in KeyId;rewrite <-KeyId;lia. }
assert(BoAfter:w2n(block_key_address bs)+52<=w2n bo).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BL0 & LB0 & _).
change(w_buf w=block_key_address bs)in KeyId;rewrite <-KeyId;lia. }
assert(BoTx:w2n bo+88<=w2n tx).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BA0 & AT0 & _);lia. }
assert(BoFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(BsBo:w2n bs<=w2n bo)by lia.
assert(BoArr:w2n bo+72<=w2n arr).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BA1 & _);lia. }
assert(BoBuf:w2n bo+72<=w2n buf)by lia.
set(Q:=fun y:state 64 HostMemory.HostMemory=>
active_block_transaction_tables y bs pl rows n bo arr tx log builder /\pinned_sources y tx pins /\
account_write_member y bs pl rows n bo arr tx log builder item /\memory y cell=memory en cell /\
scan_out y bs pl rows n bo arr tx log buf cell directory floor /\(forall a,contained_word bo 72 a ->memory y a=memory en a)).
assert(Start:Q(state_frame first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
split;[exact(scan_out_frame en (state_frame en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en) Catalog)|intros;reflexivity]. }
assert(Step:normal_frame builder_incorporation_call b Q account_scan_body).
{ intros x out r It Body Good Init.
pose proof Init as(Gx & _ & Px & _ & _).
assert(Aw:forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw).
{ pose proof(captured_account_write_table b x tx (table_address item) Cb Tb SlotB It)as Saved.
intros aw Loc;unfold has_word in Loc,Saved;rewrite Saved in Loc;injection Loc as <-;exact(proj1 Px). }
pose proof(path_code _ _ Cb _ _ It)as Cx.
refine(checked_normal_frame_control account_scan_body x Q Cx (fun _=>false) account_scan_writer (account_scan_writer_calls _ x Q Cx _) ltac:(intros q X;discriminate X) account_scan_body ltac:(vm_compute;reflexivity) x out r(reached_root _ _) Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run (Gu & Pu & Present & Cell & Current & OutU).
unfold listed_builder_call in Check;apply existsb_exists in Check as(name & Inside & Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(scan_out_frame (state_frame u) u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u)) Current)
as(h & parts & records & zones & Dir & Snapshot & Iu & HeapFloor & FloorBound & Regions & ProtBo).
pose proof Regions as(BlockOwned & TxOwned & CellOwned & BufOwned & CodeOwned).
pose proof Gu as(h' & _ & _ & Ptr & _ & _ & _ & FitTx & BsU & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
assert(Change:exists top more rs zs,w2n h<=w2n top /\directory_growth h parts records zones more rs zs /\
catalog_directory result top directory more rs zs /\catalog_table_snapshot result top bs pl rows n bo arr tx log builder more rs zs /\
active_block_transaction_tables result bs pl rows n bo arr tx log builder /\
separated_builder_index result bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,pinned_word tx cell pins a ->memory result a=memory u a) /\retains_account_write u result bs pl rows n bo arr tx log builder /\
(forall a,contained_word bo 72 a ->memory result a=memory u a)).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup (function_body guestFn_get_code).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) Under))as Mu.
destruct(initialized_withdrawal_key_address input ctxt s0 k body _ u D Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' & Name & Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as <-.
destruct(catalog_indexed_get_code_output u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly (proj1 CodeOwned)(proj2 CodeOwned)BoAfter BoFit Run)
as(top & more & Grow & Progress & Final & Tables & GroupResult & Ix & Write & _ & OutG).
pose proof(indexed_get_code_change input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(separated_builder_index_active u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_ & _ & Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write OutG)))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+ lookup_merge_table_body Lookup (function_body guestFn_idx_start_account).
destruct(owned_catalog_iteration_index_change input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top & more & Grow & Progress & GroupResult & Ix & Final & Tables & Keep & Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write(owned_index_output input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor BsBo BoBuf BoArr))))))))).
+ assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[withdrawal_account_changes map List.In]in *;intuition congruence).
assert(Target:List.In(f,cmd)account_vector_targets).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup (function_body guestFn_add_balance_change)|lookup_merge_table_body Lookup (function_body guestFn_add_nonce_change)|
lookup_merge_table_body Lookup (function_body guestFn_add_code_change)|lookup_merge_table_body Lookup (function_body guestFn_bal_remove_change)];
cbn[account_vector_targets List.In];tauto. }
assert(Operand:forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(account_scan_vector_query start x u f cmd key bs pl rows n bo arr tx log builder (proj1 M)
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) It) Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:table_address q=table_address item).
{ pose proof(proj1 Px)as SlotI;change(gas_cell x tx 16=Word(table_address item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(account_write_member_in_group x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q (in_or_app _ _ _ (or_intror Member))))as Qready.
pose proof(proj1(proj1 All item (in_or_app _ _ _ (or_intror InI))))as Iready.
pose proof(reusable_address_unique x h0 h0 q item (fresh_instance_is_reusable x h0 q Qready)
(fresh_instance_is_reusable x h0 item Iready) EqAddr)as ->.
exact(proj2 Present). }
destruct(catalog_indexed_vector_transfer start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M (declaration_base _ _ _ D) ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Operand)
as(top & more & rs & zs & V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8).
exists top,more,rs,zs;split;[exact V1|split;[exact V2|split;[exact V3|split;[exact V4|split;[exact V5|split;[exact V6|split;[exact V7|split;[exact V8|]]]]]]]].
intros a I;exact(vector_region_kept start en b u result bs pl rows n bo arr tx log buf h directory parts records zones f vs cmd ls rt v bo 88
M (declaration_base _ _ _ D) ToMerge Names Lookup B Under Run Gu Dir Snapshot ProtBo Operand a ltac:(unfold contained_word in *;lia)). }
destruct Change as(top & more & rs & zs & Grow & Progress & Final & Tables & GroupResult & Ix & Keep & Write & OutK).
split;[exact GroupResult|split;[exact(pinned_sources_frame u result tx cell pins Pu (proj1(evaluate_invariants _ _ _ _ Run)) Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _ (or_introl eq_refl));exact Cell|].
split.
2:{ intros a I;change(memory result a=memory en a);rewrite(OutK a I);exact(OutU a I). }
apply(scan_out_frame result (state_frame result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+ exact(catalog_address_floor_after_growth h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+ split;[lia|split].
* exact(withdrawal_scan_regions_grow h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia) FitTx ltac:(lia) ltac:(lia) ltac:(lia) Regions).
* exact(catalog_protected_region_after_growth h parts records zones more rs zs bo 88 ProtBo ltac:(lia) Progress). }
pose proof(normal_frame_loop builder_incorporation_call b Q outer_guard account_scan_body Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm & Pins & _ & Value & (Sm0 & OutM)).
pose proof(scan_out_catalog (state_frame mid)bs pl rows n bo arr tx log buf cell directory floor Sm0)as Sm.
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] & Eq & Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32 & Zero).
assert(Empty:withdrawal_empty_outer mid).
{ destruct Gm as(h & xs & ys & _ & _ & _ & _ & _ & _ & T & _);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0 (Exit Empty))as EqTail.
assert(Gt:active_block_transaction_tables tail bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(withdrawal_scan_catalog_frame(state_frame mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid))) Sm)as St.
assert(Et:withdrawal_empty_outer tail)by(change(withdrawal_empty_outer(state_frame tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(state_frame tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(catalog_direct_merge_prefix_out start tail z bs pl rows n bo arr tx log buf cell directory floor val
M (reached_trans _ _ _ _ _ _ ToMerge E) Gt St Low Before TailRun)as(m2 & _ & Eval2 & G2 & S2 & K2 & EI & KO).
pose proof(empty_outer_tail_frame m2 z val(EI Et)Eval2)as Ez.
split;[|split;[|split]].
- change(active_block_transaction_tables(state_frame fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(active_block_transaction_tables(state_frame z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(withdrawal_scan_catalog_frame m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(state_frame(state_frame fin)=state_frame z);rewrite Last;reflexivity.
- change(memory(state_frame fin)cell=memory en cell);rewrite Last.
change(memory(state_frame z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
- intros a I;change(memory(state_frame fin)a=memory en a);rewrite Last.
change(memory(state_frame z)a=memory en a);rewrite Ez;change(memory m2 a=memory en a);rewrite(KO a I).
change(memory(state_frame tail)a=memory en a);rewrite EqTail;exact(OutM a I).

Qed.
End Qz1f84.

Module Qz1f85.
Import Qz150.
Import Qz8f2.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz1 Qz6ac.
Import Parameters.
Import Qz6ad Qz876 Qz1e Qz8f Qz18 Qz7.
Import Qze3 Qz32a Qz890.
Import SourceSemantics.
Import Qz2ac Qz23.
Import lemmas.
Import Qz450 Qzd4 Qz44f.
Import Qz1c6.
Import Qzd1f.
Import Qzd57 Qz54.
Import Qzcca.
Import Qz670.
Import alignment.
Import Qz906.
Import extra.
Import option.
Import Qz1393 Qz8b7.
Import Qz13ac.
Import asm.
Import list.
Import alist.
Import Qz8e9 Qzab6.
Import ffi.
Import Qz8c7.
Import Qzce0.
Import Qz176d.
Import Qzd54.
Import Qz10e9.
Import Qzd1d.
Import Qz1157.
Import Qzd6e.
Import Qzdd8.
Import Qz1f62.
Import Qz5f3.
Import Qz1f66 Qz1f6e.
Import Qz10a9.
Import Qz10aa.
Import Qz10bb Qz1f6f.
Import Qz1f70.
Import Qz10d7 Qz1051.
Import Qz13a2 Qz1f74 Qz103a.
Import Qz1255 Qz160f.
Import Qz140c.
Import Qz138b.
Import Qz10d6 Qz10d4.
Import Qz1f75.
Import Qz1657.
Import Qz1f77.
Import Qz1f78 Qz140e Qz1f79.
Import Qz1f7e Qz1f84.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).

(* withdrawal_call_catalog_out with no merge premise left: [IDX] is discharged inside withdrawal_merge_output_idx. *)
Theorem withdrawal_call_catalog_observed input ctxt s0 k u v lower bo arr pl rows n bs cell nibu:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start withdrawal_stmt u ->evaluate(withdrawal_stmt,u)=(None,v) ->lower<=clock v ->
has_word u(strlit "pl")pl ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
FLOOKUP(globals u)nibble_key=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->
w2n sponge_frontier<=w2n pl ->w2n nibu+64<=w2n pl ->
prior_withdrawal_catalog u bo arr pl rows n bs(pl+n2w 48)%w ->prior_withdrawal_catalog u bo arr pl rows n bs(pl+n2w 56)%w ->
prior_withdrawal_catalog u bo arr pl rows n bs cell ->prior_withdrawal_catalog v bo arr pl rows n bs cell /\gas_cell v bo 64=gas_cell u bo 64 /\memory v cell=memory u cell.
Proof.
intros D start U P AtCall Whole Cut Pl CSp CellBs Nu NibC Spl NibPl C48 C56 CatU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
destruct(observed_block_allocation withdrawal_call_site withdrawal_stmt start u lower withdrawal_after_block_record M Base U P AtCall ltac:(pose proof(evaluate_clock _ _ _ _ Whole);lia))as(b0 & out & _ & Out & _ & CallSite).
pose proof Whole as Run0.
destruct(ordinary_call_exit _ _ _ _ _ Run0 Logic.I)as(vs & pc & ls & sh & rv & t & Args & Look & Run & _ & ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Pl;rewrite Pl in Args;injection Args as <-.
change(lower<=clock t)in Cut.
assert(Fn:FLOOKUP guest_table(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(s:=st)in * end.
assert(AtBody:reached withdrawal_stmt u wb s).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=One);exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Whole)]]]. }
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(prior_withdrawal_catalog_frame u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).
assert(Pls:has_word s(strlit "pl")pl)by reflexivity.
destruct(returning_sequence Qz8c7.fresh_tx_call _ s t rv eq_refl Run)as(mid & New & Rest).
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|apply seq_left_run]).
assert(Cut0:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(fresh_passive_withdrawal_state start s mid lower bo arr idx M Base Fresh U P Cut0 New O)as(w & suffix & stop & W & Passive).
destruct(fresh_call_block_frame start s mid lower M Base Fresh U P Cut0 New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->gas_cell mid pl off=gas_cell s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:has_word mid(strlit "pl")pl)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ New);exact Pls).
assert(At:reached wb s (match wb with Seq _ q=>q|_=>panLang.Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
(* sk key address: installed at the initialized tail and kept up to the withdrawal body *)
assert(Key:w_buf w=block_key_address bs).
{ assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Init & _).
destruct withdrawal_key_checks as(BadW & Kw).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' & Bs' & Sk').
pose proof(path_code _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_ & _ & _ & _ & Kst & Tall & _).
destruct sys_cut_checks as(_ & Kt & Ball & _).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(reached_keeps_key _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs')))by(rewrite(proj2(reached_keeps_key _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(reached_trans _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(reached_keeps_key _ _ Tall _ _ _ _ (proj1 Mu) Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt & z & ReadN & A1 & E1 & ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm (eq_trans(Field 56 ltac:(lia))Nslot) ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr & y & ReadP & A2 & E2 & ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply bind_other;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot) ReadP)as -> end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i & x & [= <-] & A3 & E3 & ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(byte_flow_sound (While withdrawal_guard withdrawal_iteration) eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.
assert(BodyLoop:reached wb s (While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(tables_at_frame mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:has_word b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply bind_same|apply bind_other;[discriminate|]]).
assert(Rw:has_word b(strlit "wd")rows)by(unfold b;apply bind_other;[discriminate|apply bind_same]).
destruct(returning_sequence withdrawal_merge _ en x rv eq_refl Tail)as(fin & Merge & Done).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(withdrawal_block_before_output input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(reached_trans _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)nibble_key=Some(ValWord nibu))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) withdrawal_stmt u _ _ (proj1 Mu) ltac:(vm_compute;reflexivity) LocalLoop));exact Nu).
destruct(fresh_call_catalog_indexed_tables start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P Cut0 New Src Bs InputIndex Dir Views HeapFloor (proj2 FloorRange) BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)
as(tx & log & Start & J0 & Align & ArrB & Fit & Group & Catalog).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof W as(h0 & aa & dd & ee & _ & _ & _ & _ & Jw & _ & _ & Tw & _).
rewrite Tw in Ts0;injection Ts0 as <-.
destruct journal_globals_fixed as[(_ & Fixed) _].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(run_keeps_key _ _ Fixed (_,s)(path_code _ _ (proj1 M) _ _ Fresh)(eq_refl:keeps_key(strlit "journal") after_init_name Qz8c7.fresh_tx_call=true) _ _ New);exact J0).
rewrite Jw in J1;injection J1 as <-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:active_builder_index mid (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top & more & rs & zs & _ & _ & I & _).
exact(separated_builder_index_active mid (w_bs w) pl rows n bo arr (w_ts w) (w_log w) (BuilderKeyBuffer keybuf) keybuf more rs zs I). }
assert(Initial:withdrawal_complete_catalog b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(catalog_commit_at_frame bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LogEnd & OutEnd & ArrBeforeTx & _).
assert(LoopCut:lower<=clock en)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Complete:withdrawal_complete_catalog en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(withdrawal_loop_catalog bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia) Before Fit ltac:(lia) ltac:(lia)
input ctxt s0 k out rows (w2n n) lower D Out Order Rlow ltac:(now rewrite <-Eq) Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut). }
assert(MergeSite:reached wb s withdrawal_merge en)
by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(ReturnSite:reached wb s (panLang.Return(panLang.Const(n2w 0)))fin)
by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_right_run;exact Merge]).
pose proof(reached_trans _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
assert(TimeFin:lower<=clock fin)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Done);lia).
assert(We:withdrawal_complete_tables suffix stop en bo arr idx w).
{ apply(withdrawal_loop_complete suffix stop input ctxt s0 k out bo arr idx w rows (w2n n) lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend) Nlim U P b en 0 Here (conj Wb Passive) Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut). }
pose proof(proj2 We)as(_ & _ & _ & Source & _).
destruct(withdrawal_code_read_pins en w suffix stop Source)as(pins & Offsets & Pin).
assert(Nib0:FLOOKUP(globals en)nibble_key=Some(ValWord nibu))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) withdrawal_stmt u _ _ (proj1 Mu) ltac:(vm_compute;reflexivity) CallerMerge));exact Nu).
pose proof CSp as Front0;pose proof Before as Before0;pose proof NibC as Nlo.
pose proof Complete as((Wen & (Gen & _)) & Cen).
assert(MergeKey:FLOOKUP(globals en)builder_key=Some(ValWord keybuf))
by(rewrite(withdrawal_reached_builder_key s en _ (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Out Site)) MergeSite);exact BufName).
pose proof Wen as(hpe & ae0 & de0 & ee0 & He & Ale & Hie & SkE & JE & CapE & BsE & TsE & LoE & BLE & LBE & BAE & ATE & SpE & _ & _ & _ & _ & _ & _ & OutE & _ & _ & _ & _ & _ & ApE & _).
assert(BoLo:88<=w2n bo)by lia.
assert(BoFl:w2n bo+88<=floor)by lia.
destruct(withdrawal_merge_output_idx input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nibu lower directory floor
D (reached_trans _ _ _ _ _ _ Out Site) MergeSite Wen MergeKey ArrB Align Fit Front0 Before0 Nib0 Nlo Offsets U P Merge TimeFin Gen Pin
(scan_out_of_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor Cen BoLo BoFl)
ltac:(lia) ltac:(lia))as(Gf & Cf & CellM & OutM).
assert(OutFm':forall a0,List.In a0[(bo+n2w 56)%w;(bo+n2w 64)%w] ->memory fin a0=memory en a0).
{ intros a0 [<-|[<-|[]]];apply OutM;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia. }
destruct(withdrawal_key_at_merge en bo arr idx w Wen(initialized_withdrawal_key_address input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite))
as(KeyId & KeyLow & KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)
by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
assert(Journal:journal_output_state en bo arr idx).
{ rewrite KeyId in SkE,LoE,BLE,ApE.
destruct(active_group_journal_read_layout en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf hpe Gen He SpE ApE)as(tab & Rd).
exists hpe,(block_key_address(w_bs w)),(w_log w),(w_bs w),tab.
exact(conj He(conj SkE(conj JE(conj CapE(conj LoE(conj BLE(conj LBE(conj BAE(conj OutE Rd))))))))). }
assert(Keys:forall key,List.In key[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals fin)key=FLOOKUP(globals en)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))merge_catalog_key_checks key ltac:(cbn[List.In]in *;tauto))as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(run_keeps_key _ _ Closed (withdrawal_merge,en)(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) MergeSite)) Good _ _ Merge). }
assert(BoKey:FLOOKUP(globals fin)(strlit "bo")=FLOOKUP(globals en)(strlit "bo")).
{ pose proof((proj1(forallb_forall _ _))merge_catalog_key_checks(strlit "bo")ltac:(cbn[List.In];tauto))as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(run_keeps_key _ _ Closed (withdrawal_merge,en)(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) MergeSite)) Good _ _ Merge). }
assert(OutF:output_fields fin bo(w2n arr+128)[(56,arr);(64,idx)]).
{ pose proof Gf as(hpf & _ & _ & Hf & _ & Limf & _ & TxHf & _).
apply(output_fields_kept en fin bo arr idx OutE BoKey(proj1(evaluate_invariants _ _ _ _ Merge))OutFm').
exists hpf;split;[exact Hf|lia]. }
pose proof NibPl as NibU.
(* the payload cells across the merge: rerun the loop catalog and the merge theorem with the catalog for that cell *)
assert(CellKeep:forall c,prior_withdrawal_catalog u bo arr pl rows n bs c ->w2n sponge_frontier<=w2n c ->w2n c+8<=w2n bs ->w2n nibu+64<=w2n c ->
memory fin c=memory en c).
{ intros c Cc Sc Bc Nc.
pose proof(prior_withdrawal_catalog_frame u s bo arr pl rows n bs c Mu eq_refl Cc)as Cs.
destruct Cs as(_ & _ & Ix' & hp' & dir' & parts' & recs' & zones' & kb' & fl' & Dir' & Views' & HF' & FR' & BN' & SkE' & BR' & CR' & KR' & SR').
destruct(fresh_call_catalog_indexed_tables start s mid lower bs pl rows n bo arr hp' dir' parts' recs' zones' kb' c fl'
M Base Fresh U P Cut0 New Src Bs Ix' Dir' Views' HF' (proj2 FR') BN' Bc SkE' BR' CR' KR' SR')
as(tx' & log' & _ & J0' & Al' & AB' & Fit' & Gr' & Cat').
pose proof Gr' as(h' & old' & fresh' & _ & _ & _ & _ & _ & _ & Ts0' & _).
rewrite Tw in Ts0';injection Ts0' as <-.
assert(J1':FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log'))by(rewrite(run_keeps_key _ _ Fixed (_,s)(path_code _ _ (proj1 M) _ _ Fresh)(eq_refl:keeps_key(strlit "journal") after_init_name Qz8c7.fresh_tx_call=true) _ _ New);exact J0').
rewrite Jw in J1';injection J1' as <-.
rewrite Eq in Gr',Cat',SkE'.
assert(Bc':w2n c+8<=w2n(w_bs w))by(rewrite<-Eq;exact Bc).
assert(MI':active_builder_index mid (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer kb')kb').
{ destruct Cat' as(top & more & rs & zs & _ & _ & I & _).
exact(separated_builder_index_active mid (w_bs w) pl rows n bo arr (w_ts w) (w_log w) (BuilderKeyBuffer kb') kb' more rs zs I). }
assert(In':withdrawal_complete_catalog b bo arr idx w pl rows n kb' c dir' fl').
{ apply(catalog_commit_at_frame bo arr idx w pl rows n kb' c dir' fl' mid b eq_refl).
exact(conj(conj W(conj Gr' MI'))Cat'). }
assert(Co':withdrawal_complete_catalog en bo arr idx w pl rows n kb' c dir' fl').
{ exact(withdrawal_loop_catalog bo arr idx w pl rows n kb' c dir' fl'
ltac:(lia) Bc' Fit' ltac:(lia) ltac:(lia)
input ctxt s0 k out rows (w2n n) lower D Out Order Rlow ltac:(now rewrite <-Eq) Nlim U P b en 0 Here
In' Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut). }
pose proof Co' as((Wen' & (Gen' & _)) & Cen').
assert(KB':FLOOKUP(globals en)builder_key=Some(ValWord kb'))
by(rewrite(withdrawal_reached_builder_key s en _ (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Out Site)) MergeSite);exact BN').
destruct(withdrawal_merge_scan_catalog input ctxt s0 k s en fin w pl rows n bo arr idx kb' c pins nibu lower dir' fl'
D (reached_trans _ _ _ _ _ _ Out Site) MergeSite Wen' KB' AB' Al' Fit' Sc Bc' Nib0 Nc Offsets U P Merge TimeFin Gen' Pin Cen'
ltac:(lia) ltac:(lia))as(_ & _ & Mc).
exact Mc. }
assert(Off48:w2n(pl+n2w 48)%w=w2n pl+48)by(apply frame_slot_offset;pose proof(w2n_lt bs);lia).
assert(Off56:w2n(pl+n2w 56)%w=w2n pl+56)by(apply frame_slot_offset;pose proof(w2n_lt bs);lia).
assert(EarlyM:forall a,system_early_catalog_cells pl bo a ->memory fin a=memory en a).
{ intros a0 [<-|[<-|[<-|[<-|[]]]]].
- apply CellKeep;[exact C48|rewrite Off48;lia|rewrite Off48;lia|rewrite Off48;lia].
- apply CellKeep;[exact C56|rewrite Off56;lia|rewrite Off56;lia|rewrite Off56;lia].
- apply OutFm';cbn[List.In];tauto.
- apply OutFm';cbn[List.In];tauto. }
assert(LoopW:forall c,c<=56 ->memory en(pl+n2w c)%w=memory b(pl+n2w c)%w).
{ intros c Hc.
assert(Off:w2n(pl+n2w c)%w=w2n pl+c)by(apply frame_slot_offset;pose proof(w2n_lt bs);lia).
refine(withdrawal_loop_earlier_word input ctxt s0 k out bo arr idx w rows (w2n n) lower (pl+n2w c)%w nibu D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend) Nlim U P
ltac:(rewrite Off;lia) ltac:(rewrite Off,<-Eq;lia) ltac:(rewrite Off;rewrite KeyId in BLE;rewrite Eq in Plend;lia) ltac:(rewrite Off;lia)
b en 0 Here Wb Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut NibB). }
assert(BsKey:FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs")).
{ destruct merge_bs_check as[Closed Good];exact(run_keeps_key _ _ Closed (withdrawal_merge,en)(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) MergeSite)) Good _ _ Merge). }
assert(PayF:block_payload_words fin pl rows n(w_bs w)).
{ rewrite<-Eq;split;[rewrite BsKey,BsE,Eq;reflexivity|].
split;[exact Low|split;[exact Plend|split;[exact Rlow|split;[exact Rend|split]]]].
- unfold gas_cell;rewrite EarlyM by(unfold system_early_catalog_cells;cbn[List.In];tauto);rewrite LoopW by lia.
exact(eq_trans(Field 48 ltac:(lia))Rslot).
- unfold gas_cell;rewrite EarlyM by(unfold system_early_catalog_cells;cbn[List.In];tauto);rewrite LoopW by lia.
exact(eq_trans(Field 56 ltac:(lia))Nslot). }
pose proof(system_catalog_after_return en fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor idx idx
Geo Journal ltac:(rewrite SkE,KeyId;reflexivity) BsE JE Keys OutF PayF Gf Cf)as Pfin.
rewrite<-Eq in Pfin.
pose proof(mapped_preserved _ _ _ _ Merge(mapped_preserved _ _ _ _ Loop(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Here))))as Mfin.
pose proof(prior_withdrawal_catalog_frame fin x bo arr pl rows n bs cell Mfin(direct_return_frame _ _ _ _ Done)Pfin)as Px.
split;[apply(prior_withdrawal_catalog_frame x _ bo arr pl rows n bs cell(mapped_preserved _ _ _ _ Done Mfin));[reflexivity|exact Px]|].
split.
2:{ change(memory(state_frame x)cell=memory u cell);rewrite(direct_return_frame _ _ _ _ Done).
change(memory fin cell=memory u cell);rewrite CellM.
assert(LoopCell:memory en cell=memory b cell).
{ apply(withdrawal_loop_earlier_word input ctxt s0 k out bo arr idx w rows (w2n n) lower cell nibu D Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend) Nlim U P CSp ltac:(now rewrite <-Eq) ltac:(rewrite KeyId in BLE;lia) NibC
b en 0 Here Wb Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut NibB). }
rewrite LoopCell;change(memory mid cell=memory s cell);apply Older;[assert(88<=w2n sponge_frontier)by(vm_compute;discriminate)|assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia)];lia. }
(* the output index word bo+64 is the call's original idx *)
assert(GE:gas_cell en bo 64=Word idx).
{ destruct OutE as(_ & _ & _ & Fs);exact(proj2(proj2(Fs 64 idx(or_intror(or_introl eq_refl))))). }
assert(GU:gas_cell u bo 64=Word idx).
{ pose proof O as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Fs) & _).
exact(proj2(proj2(Fs 64 idx(or_intror(or_introl eq_refl))))). }
assert(C64:contained_word bo 72(bo+n2w 64)%w)
by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
unfold gas_cell in GE,GU|-*.
change(memory(state_frame x)(bo+n2w 64)%w=memory u(bo+n2w 64)%w).
rewrite(direct_return_frame _ _ _ _ Done);change(memory fin(bo+n2w 64)%w=memory u(bo+n2w 64)%w).
rewrite(OutM _ C64),GE,GU;reflexivity.
Qed.
End Qz1f85.

Module Qz1f86.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qze1 Qze3 Qz5d5 Qzd1d Qz1393 Qz15b5 Qz1f59 Qz1f85 Qz44f Qz8e9 Qz378 Qz81 Qz1 Qz18 Qz5 Qz3 Qz23.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem withdrawal_assertion_frame input ctxt s0 k u v lower bo arr pl rows n bs pivot nib assertion:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start withdrawal_stmt u ->evaluate(withdrawal_stmt,u)=(None,v) ->lower<=clock v ->
has_word u(strlit "pl")pl ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->
w2n sponge_frontier<=w2n pl ->w2n nib+64<=w2n pl ->w2n bs<=w2n bo ->
prior_withdrawal_catalog u bo arr pl rows n bs pivot ->
(forall cell,cells assertion cell ->w2n pl<=w2n cell) ->owned_below assertion bs ->
holds assertion(memory u) ->holds assertion(memory v).
Proof.
intros D start U P At Run Cut Pl Nib Sponge Before End Cat Floor Limit H.
pose proof Cat as((_ & _ & PlBs & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & Gap & _) & _).
pose proof(payload_catalog_slots u bo arr pl rows n bs pivot ltac:(lia) Cat)as Slots.
apply(holds_local assertion (memory u) (memory v));[|exact H].
intros cell C;specialize(Floor cell C);specialize(Limit cell C).
assert(Word:prior_withdrawal_catalog u bo arr pl rows n bs cell).
{ apply(prior_catalog_at_earlier_word u bo arr pl rows n bs pivot cell Cat);
[assert(104<=w2n sponge_frontier)by(vm_compute;discriminate);lia|lia]. }
exact(proj2(proj2(withdrawal_call_catalog_observed input ctxt s0 k u v lower bo arr pl rows n bs cell nib
D U P At Run Cut Pl ltac:(lia) Limit Nib ltac:(lia) Sponge Before
(Slots _ (or_intror(or_introl eq_refl))) (Slots _ (or_intror(or_intror eq_refl))) Word))).
Qed.

Import Qz1926 Qz18d5 Qz4a Qz82c.
Theorem withdrawal_descriptor_frame input ctxt s0 k u v lower bo arr pl rows n bs pivot nib descriptors mark count:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start withdrawal_stmt u ->evaluate(withdrawal_stmt,u)=(None,v) ->lower<=clock v ->
has_word u(strlit "pl")pl ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->
w2n sponge_frontier<=w2n pl ->w2n nib+64<=w2n pl ->w2n bs<=w2n bo ->
prior_withdrawal_catalog u bo arr pl rows n bs pivot ->
(forall cell,cells(descriptor_prefix_assertion descriptors mark count)cell ->memory v cell=memory u cell) ->
holds(execution_withdrawal_frame pl descriptors mark count)(memory u) ->
holds(execution_withdrawal_frame pl descriptors mark count)(memory v).
Proof.
intros D start U P At Run Cut Pl Nib Sponge Before End Cat Rows (Apart & Count & Values).
split;[exact Apart|split].
- apply(withdrawal_assertion_frame input ctxt s0 k u v lower bo arr pl rows n bs pivot nib _
D U P At Run Cut Pl Nib Sponge Before End Cat);[| |exact Count].
all: intros a Eq;change(a=(pl+n2w 56)%w)in Eq;subst a;
pose proof Cat as((_ & _ & PlBs & _) & _);
rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
- exact(holds_local (descriptor_prefix_assertion descriptors mark count) (memory u) (memory v) Rows Values).
Qed.
End Qz1f86.

Module Qz1f87.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzcca Qz6ad Qz876 Qzc74 Qz32a Qz17c Qz1e Qze3 Qz81 Qze1 Qz5 Qz3.
Import Qz927 Qzd13 Qze2e Qz8e9 Qzab6 Qzcc9 Qze2f Qz8e8.
Theorem withdrawal_nibble_bindings input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_withdrawals)sys ->
reached (function_body guestFn_process_withdrawals)sys p u ->exists nib,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib).
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Safe & _).
assert(Bad:before_cut tail_marker system_packet_site safe_before_init(function_body guestFn_process_withdrawals)=false)by(vm_compute;reflexivity).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Visit)as(bs & nib & B & P & Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists nib;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|].
exact(eq_trans(eq_sym(initialized_attempt_nibble_origin input ctxt s0 k st D Visit))P).
Qed.
End Qz1f87.

Module Qz1f88.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qz1e Qz450 Qze3 Qz81 Qze1 Qz1010 Qz378 Qz31e Qzcb8 Qz173 Qz5 Qz5d5 Qzd1d Qzdf Qz1218 Qz1383 Qz1f86 Qz1926 Qz18d5 Qz1393 Qz15b5 Qz44f Qz8e9 Qz2ac Qz18 Qz3 Qz101e Qz1262 Qz1 Qz31b Qz1638 Qz1f87 Qz105f Qz1631.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Lemma lexical_withdrawal_site {F}(b s:state 64 F)site args:
lreach beacon_call_site b site s ->calls_here site(strlit "process_withdrawals")args ->site=withdrawal_stmt.
Proof.
intros Path Call.
assert(Sites:List.filter(is_call_to(strlit "process_withdrawals"))(subs beacon_call_site)=[withdrawal_stmt])by(vm_compute;reflexivity).
assert(In:List.In site(List.filter(is_call_to(strlit "process_withdrawals"))(subs beacon_call_site))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|].
destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];apply bool_decide_spec;reflexivity. }
rewrite Sites in In;destruct In as[<-|[]];reflexivity.
Qed.
Lemma withdrawal_returns_zero {F}(s t:state 64 F) ret:
evaluate(function_body guestFn_process_withdrawals,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0).
Proof.
apply(all_returns_sound (fun e=>match e with panLang.Const w=>bool_decide(w=n2w 0)|_=>false end) (fun v=>v=ValWord(n2w 0))).
- intros e Check u v E;destruct e;try discriminate Check;apply bool_decide_spec in Check;subst;injection E;auto.
- vm_compute;reflexivity.
Qed.
Lemma withdrawal_body_call {F}(s t:state 64 F)args p ls rt rv:
code s=guest_table ->calls_here withdrawal_stmt(strlit "process_withdrawals")args ->
Qz81.entry_call s(strlit "process_withdrawals")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
evaluate(withdrawal_stmt,s)=(None,set_locals(locals s)t).
Proof.
intros C [_ Args] (vs & A & L & T) E.
change([Var Local(strlit "pl")]=args)in Args;subst args.
assert(Fn:FLOOKUP guest_table(strlit "process_withdrawals")=Some([(strlit "pl",One)],(function_body guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
pose proof L as S;unfold lookup_code in S;rewrite C,Fn in S;destruct(_ && _)%bool in S;[injection S as <- _ <-|discriminate S].
pose proof(withdrawal_returns_zero _ _ _ E)as ->.
unfold withdrawal_stmt;rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L.
apply N.eqb_neq in T;rewrite T,fix_clock_evaluate,E,bd_true by reflexivity;reflexivity.
Qed.
Theorem lexical_withdrawal_descriptor input ctxt s0 k b site u args p ls rt ret v lower bo arr pl rows n bs pivot descriptors mark count:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->lreach beacon_call_site b site u ->
calls_here site(strlit "process_withdrawals")args ->Qz81.entry_call u(strlit "process_withdrawals")args p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return ret),v) ->lower<=clock v ->
has_word b(strlit "pl")pl ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->
prior_withdrawal_catalog u bo arr pl rows n bs pivot ->
(forall a,cells(descriptor_prefix_assertion descriptors mark count)a ->memory v a=memory u a) ->
holds(execution_withdrawal_frame pl descriptors mark count)(memory u) ->
holds(execution_withdrawal_frame pl descriptors mark count)(memory v).
Proof.
intros D start U P At Path Here Entry Run Cut Pb Bs Bo Prior Writes Before.
assert(Pl:has_word u(strlit "pl")pl).
{ unfold has_word in *;rewrite(lreach_lkeep (strlit "pl") beacon_call_site b site u ltac:(vm_compute;reflexivity) Path);exact Pb. }
pose proof(lexical_withdrawal_site b u site args Path Here)as ->.
pose proof(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ Path))as Visit.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Visit)as C.
assert(BTime:lower<=clock b).
{ pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ Path)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock v<=clock u-1)in Le;lia. }
destruct(initialized_beacon_spans input ctxt s0 k b lower D U P BTime At)
as(pl0 & bs0 & bo0 & count0 & Bs0 & Order & Floor & Pl0 & _ & _ & _ & Bo0 & End & _).
unfold has_word in Pl0,Pb;rewrite Pb in Pl0;injection Pl0 as <-.
rewrite Bs in Bs0;injection Bs0 as <-;rewrite Bo in Bo0;injection Bo0 as <-.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inner.
pose proof Entry as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "process_withdrawals")=Some([(strlit "pl",One)],(function_body guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock u))in Inner.
destruct(withdrawal_nibble_bindings input ctxt s0 k en _ en D Inner (reached_root _ _))as(nib & Nu & Ns).
pose proof(Order nib Ns)as NibEnd.
exact(withdrawal_descriptor_frame input ctxt s0 k u (set_locals(locals u)v) lower bo arr pl rows n bs pivot nib descriptors mark count
D U P Visit (withdrawal_body_call u v args _ ls rt ret C Here Entry Run) Cut Pl Nu Floor NibEnd End Prior Writes Before).
Qed.

Import Qz1454.
Theorem lexical_withdrawal_calls input ctxt s0 k b bo bs pl descriptors mark count allow:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
reached Qz1e.entry_call start beacon_call_site b ->
has_word b(strlit "pl")pl ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->
(forall u args p ls rt ret v, lreach beacon_call_site b withdrawal_stmt u ->
calls_here withdrawal_stmt(strlit "process_withdrawals")args ->
Qz81.entry_call u(strlit "process_withdrawals")args p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return ret),v) ->
exists arr rows n pivot,prior_withdrawal_catalog u bo arr pl rows n bs pivot /\
(forall a,cells(descriptor_prefix_assertion descriptors mark count)a ->memory v a=memory u a)) ->
let P:=fun u=>holds(execution_withdrawal_frame pl descriptors mark count)(memory u) in
lexical_frame_calls beacon_call_site b P (fun f=>allow f && negb(bool_decide(f=strlit "process_withdrawals"))) ->
lexical_frame_calls beacon_call_site b P allow.
Proof.
intros D start U P At Pl Bs Bo Rows Inv Others site u f args p ls rt Path Here Allowed Entry v ret Run Held.
destruct(bool_decide(f=strlit "process_withdrawals"))eqn:Kind.
- apply bool_decide_spec in Kind;subst f.
pose proof(lexical_withdrawal_site b u site args Path Here)as ->.
destruct(Rows _ _ _ _ _ _ _ Path Here Entry Run)as(arr & rows & n & pivot & Prior & Words).
exact(lexical_withdrawal_descriptor input ctxt s0 k b withdrawal_stmt u args p ls rt ret v 0 bo arr pl rows n bs pivot descriptors mark count
D U P At Path Here Entry Run (N.le_0_l _) Pl Bs Bo Prior Words Held).
- refine(Others site u f args p ls rt Path Here _ Entry v ret Run Held).
cbn beta. now rewrite Allowed,Kind.
Qed.
End Qz1f88.

Module Qz1f89.
Import Qz1010.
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
Import extra.
Import Qz31e Qz31f Qz318 Qz1c2 Qzc58 Qz327 Qze7.
Import Qz1c6 Qzc5f Qz3b8 Qzc5b.
Import Qzc61 Qz190e Qz1917 Qz1912 Qz1910 Qz1e Qz8ad Qzb1e Qzb5b Qz8f3 Qz3ab Qz44f Qz159 Qze1 Qz8ea Qz8f4 Qze3 Qz23 Qz450 Qz362 Qzae8 Qz190d Qz383 Qz18fa.
Import SourceSemantics.
Import Qz1916 Qz191d Qz191e Qz191f Qz1920.
Import Qz1921 Qz1926 Qz19d3 Qz17c Qzc49 Qze0.
Import Qz8f2.
Import Qzd54 Qzd3b Qzd52 Qz3b8 Qz4fa Qzfc Qz2e9 Qz55 Qz32b Qz18f9 Qz1915 Qz890 Qz56 Qz32a Qz7.
Lemma header_journal_before_heap input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start header_binding h ->
exists log hp,FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) /\heap_ptr_at h hp /\
w2n log+journal_bytes<=w2n hp<=w2n heap_limit.
Proof.
intros D start Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct header_scan_checked as(U & Check & Read).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Site)as(st & Origin & Route).
pose proof(path_code _ _ (proj1 M) _ _ Origin)as C.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D) Origin)
as(buf & log & hp & (Sk & J & Cap & H) & _ & Fit).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Check C Route))as(t & Run & Mg).
pose proof(read_only_sound _ (@no_reads_sound _) _ Read _ _ _ C Run)as Same.
assert(G:globals h=globals st)by(rewrite <-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
exists log,hp;unfold heap_ptr_at;rewrite G;auto.
Qed.

Theorem returned_descriptor_journal input ctxt s0 k en fin ret rows descriptors:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
reached payload_header_body en withdrawal_builder_tail rows ->
FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord descriptors) ->
exists log,FLOOKUP(globals fin)(strlit "journal")=Some(ValWord log) /\w2n log+journal_bytes<=w2n descriptors.
Proof.
intros D start At Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq);subst en.
destruct(header_journal_before_heap input ctxt s0 k h D To)as(log & hp & J & H & Fit).
destruct(late_digest_before_withdrawals true _ fin rows hp ret (path_mapped _ _ _ _ M At) H (proj2 Fit) Run Hit)
as(dst & arr & R & W & Hd & Up & _);change(FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord arr))in W.
rewrite Array in W;injection W as <-.
exists log;split;[|lia].
rewrite(run_keeps_key _ _ (proj2(proj1 journal_globals_fixed))(payload_header_body,_) (path_code _ _ (proj1 M) _ _ At) eq_refl _ _ Run);exact J.
Qed.

Theorem builder_withdrawal_journal input ctxt s0 k block site caller descriptors:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start block_body block ->
lreach block_body block site caller ->FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord descriptors) ->
exists log,w2n log+journal_bytes<=w2n descriptors /\
forall p s,reached block_body block p s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Sites At Path Published.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(reached_execute_edge start block M At)as(before & A & Edge).
destruct(reached_returned_header_input start before (proj1 M) A)as(h & en & ret & fin & H & En & Whole & Resume & To & _).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
pose proof(reached_child _ _ _ _ _ _ To Edge)as Visit.
destruct(returned_header_count_and_descriptors input ctxt s0 k en fin ret D Sites En Whole)
as(rows & arr & n & hdr & mark & Hit & Addr & _).
pose proof(execution_uses_published_pointer en rows caller h fin ret site (path_code _ _ (proj1 M) _ _ En)
Hit Whole (reached_trans _ _ _ _ _ _ Visit (lreach_reached _ _ _ _ Path)))as Same.
rewrite Same,Addr in Published;injection Published as <-.
destruct(returned_descriptor_journal input ctxt s0 k en fin ret rows arr D En Whole Hit Addr)as(log & Log & Bound).
exists log;split;[exact Bound|];intros p s Step.
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) constructor_tail resumed p s
(path_code _ _ (proj1 M) _ _ Resume) eq_refl (reached_trans _ _ _ _ _ _ Visit Step))).
exact Log.
Qed.
End Qz1f89.

Module Qz1f8a.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qz159 Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
(* The block record and witness precede the output record. Either table can
   grow later, so its live segments are protected individually. *)
Definition replay_row_word (row:table_instance)(a:word 64):Prop :=
exists b n,instance_segments row b n /\contained_word b n a.
End Qz1f8a.

Module Qz1f8b.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qz159 Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Definition replay_control_word (ws:word 64) (hi:N) (bs a:word 64):Prop :=
a=ws \/ (hi<=w2n a /\w2n a+8<=w2n ws) \/ a=(bs+n2w 32)%w \/ a=(bs+n2w 72)%w.

Theorem replay_layout_updated_rows {F}(start s t:state 64 F) old next ws lo hi bs storage after index:
heap_ptr_at t next ->w2n old<=w2n next<=w2n heap_limit ->
block_before_output start s old ws lo hi bs storage ->block_slot_order s ->
table_address after=table_address storage ->reusable_instance_ready t next after ->table_bytes after=20 ->
leaf_table_slot s bs 72(table_address index) ->truncate_row t next index ->table_bytes index=20 ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,replay_control_word ws hi bs a ->memory t a=memory s a) ->
ordered_live_replay_block start t.
Proof.
intros Hp (Grow & Max) Layout Order Addr Ready Size IndexSlot Index Width D Byte W B Keep.
destruct Layout as(_ & Floor & Room & Hi & Fit & Ws & Registry & Bs & BsFit & _ & S & _ & _ & Low).
assert(Equal:forall off,off=32 \/off=72 ->memory t(bs+n2w off)%w=memory s(bs+n2w off)%w).
{ intros off [->| ->];apply Keep;unfold replay_control_word;auto. }
assert(Field:forall off tab,off=32 \/off=72 ->leaf_table_slot s bs off tab ->leaf_table_slot t bs off tab).
{ intros off tab O (Dom & V);split;[now rewrite D|unfold gas_cell;now rewrite Equal]. }
split.
- exists next,ws,lo,hi,bs,after;split;[exact Hp|]. unfold block_before_output.
split;[exact Max|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[lia|]]]]].
split;[now rewrite W|split;[apply(registered_witness_layout_frame start s t ws lo hi Registry D Byte);[apply Keep;left;reflexivity|intros a L U;apply Keep;right;left;auto]|]].
split;[now rewrite B|split;[lia|split]].
+ exists next,index;exact(conj Hp(conj(Field 72 _ (or_intror eq_refl)IndexSlot)(conj Index Width))).
+ split;[rewrite Addr;exact(Field 32 _ (or_introl eq_refl)S)|split;[exact Ready|split;[exact Size|now rewrite Addr]]].
- apply(slot_order_transfer s t W B);[|exact Order].
intros base off tab K Off(Dom & V);rewrite Bs in K;injection K as <-.
split;[now rewrite <-D|unfold gas_cell in *;rewrite Equal in V by exact Off;exact V].
Qed.
Theorem replay_layout_framed_rows {F}(start s t:state 64 F) old next ws lo hi bs storage index:
heap_ptr_at t next ->w2n old<=w2n next<=w2n heap_limit ->
block_before_output start s old ws lo hi bs storage ->block_slot_order s ->
leaf_table_slot s bs 72(table_address index) ->truncate_row s old index ->table_bytes index=20 ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,replay_control_word ws hi bs a \/replay_row_word storage a \/replay_row_word index a ->memory t a=memory s a) ->
ordered_live_replay_block start t.
Proof.
intros Hp Range Layout Order Slot Index Width D Byte W B Keep.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ready & Size & _).
apply(replay_layout_updated_rows start s t old next ws lo hi bs storage storage index Hp Range Layout Order eq_refl);try assumption.
- destruct Ready as(Base & Wd & Wide & Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
apply(reusable_contents_frame s t old next _ _ _ (table_lanes storage)_ Content (proj1 Range) Wd eq_refl D Byte).
intros b n a Seg Cell;apply Keep;right;left;exists b,n;auto.
- apply(widen_truncate_row t old next index(proj1 Range));apply(truncate_row_segments s t old index Index D Byte).
intros b n a Seg Cell;apply Keep;right;right;exists b,n;auto.
- intros;apply Keep;auto.
Qed.
End Qz1f8b.

Module Qz1f8c.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Definition owned_replay_storage {F}(s:state 64 F)hp bs:=exists x,leaf_table_slot s bs 32(table_address x) /\table_bytes x=20 /\reusable_instance_ready s hp x.
Lemma block_storage_from_instances {F}(s:state 64 F)hp bs old:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
(forall x,List.In x old ->reusable_instance_ready s hp x) ->owned_replay_storage s hp bs.
Proof.
intros R Items.
assert(Pick:forall kinds xs,List.Forall2(represents_block_row s bs)kinds xs ->List.In(Build_record_table 32 20 24 32)kinds ->
exists x,List.In x xs /\leaf_table_slot s bs 32(table_address x) /\table_bytes x=20).
{ intros kinds xs Rep;induction Rep as[|r x rs ys Rep Rest IH];[contradiction|].
intros[Eq|In];[subst r;exists x;split;[now left|exact(conj(proj1 Rep)(proj1(proj2 Rep)))]|].
destruct(IH In)as(z & Zin & Row);exists z;split;[now right|exact Row]. }
destruct(Pick _ _ R ltac:(cbn[block_rows List.app List.In];tauto))as(x & In & Slot & Width).
exists x;exact(conj Slot(conj Width(Items _ In))).
Qed.


Theorem active_replay_storage {F}(t:state 64 F)next bs pl rows n bo arr tx log builder:
heap_ptr_at t next ->active_block_transaction_tables t bs pl rows n bo arr tx log builder ->owned_replay_storage t next bs.
Proof.
intros Hp (hp & oldrows & fresh & Ptr & Al & Lim & BsRange & TxRange & Bs & Tx & Reps & _ & _ & Group & _).
unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
apply(block_storage_from_instances t next bs oldrows Reps);intros x H.
destruct(seed_runtime_group t next _ _ Group)as(Items & _);exact(proj1(Items x ltac:(apply in_or_app;now left))).
Qed.
Theorem replay_after_owned_tables {F}(start s t:state 64 F) old next ws lo hi bs storage:
heap_ptr_at t next ->w2n old<=w2n next<=w2n heap_limit ->
block_before_output start s old ws lo hi bs storage ->block_slot_order s ->
owned_replay_storage t next bs ->
linked_block_index t bs ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,replay_control_word ws hi bs a ->memory t a=memory s a) ->
ordered_live_replay_block start t.
Proof.
intros Hp Grow Layout Order (x & Slot & Width & Ready) (ht & index & Ht & Idx & Link & IdxSize) D Byte W B Keep.
unfold heap_ptr_at in Hp,Ht;rewrite Hp in Ht;injection Ht as <-.
assert(Back:forall off tab,(off=32 \/off=72) ->leaf_table_slot t bs off tab ->leaf_table_slot s bs off tab).
{ intros off tab O(Dom & V);split;[now rewrite <-D|unfold gas_cell in *;rewrite Keep in V;[exact V|unfold replay_control_word;destruct O as[->| ->];auto]]. }
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Field) & _).
destruct(Back 32 _ (or_introl eq_refl)Slot)as(_ & New);rewrite Field in New;injection New as Eq.
exact(replay_layout_updated_rows start s t old next ws lo hi bs storage x index Hp Grow Layout Order (eq_sym Eq)Ready Width (Back 72 _ (or_intror eq_refl)Idx) Link IdxSize D Byte W B Keep).
Qed.
End Qz1f8c.

Module Qz1f8d.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qzdef Qz8f2 Qz9d Qzc01.
Theorem active_scratch_region_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder (buf:word 64) (size:N):
plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx buf 64 ->size<=64 -> active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n buf)size ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Scratch Size (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Low Gl D Byte W ((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & _ & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in B;injection B as <-. unfold heap_ptr_at in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
assert(OldMember:forall spec peer,List.In spec(block_rows++[account_index_table]) ->
leaf_table_slot s bs(record_offset spec)(table_address peer) ->reusable_instance_ready s hp peer ->List.In peer old).
{ intros spec peer I (_ & S) P;destruct(row_binding_member s bs _ _ spec Block I)as(before & p & after & E & ((_ & S') & _)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(seed_runtime_group s hp _ _ Group)as(Items & _).
assert(Eq:peer=p)by(apply(reusable_address_unique s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember account_index_table index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Next:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
apply(replay_layout_framed_rows start s t hp hp ws lo hi bs storage index Next ltac:(lia) Layout Order Ix Link IdxSize D Byte);try now rewrite Gl.
intros addr [Control|Rows].
- apply W;left;destruct Control as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Away:forall item,List.In item old ->replay_row_word item addr ->memory t addr=memory s addr).
{ intros item In (b & len & Seg & C);assert(All:List.In item(old++fresh))by(apply in_or_app;auto).
pose proof(proj2(proj1 Group item All)buf 64 b len Scratch Seg)as Apart.
unfold segment_apart in Apart;unfold contained_word in C;apply W;lia. }
destruct Rows as[StWord|IxWord];[exact(Away storage StIn StWord)|exact(Away index IxIn IxWord)].
Qed.
End Qz1f8d.

Module Qz1f8e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz8b7.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Qz102e Qz1049 ProtectedGlobal Qz74 Qz10c7 Qz103a Qz378.
Import Qz1f8d Qz19fb.
Theorem index_key_piece_replay {F}(start s t:state 64 F)p buf bs pl rows n bo arr tx log:
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
evaluate(p,s)=(None,t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Piece M K Low Hi Group Run.
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K ltac:(pose proof(w2n_lt tx);lia) Run)as(_ & Around).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(active_scratch_region_replay start s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) buf 64);try assumption;try lia.
- left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia].
- apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity.
Qed.
End Qz1f8e.

Module Qz1f8f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Theorem tx_set_preserves_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row tx_rows ->
gas_cell s tx(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros owns (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Member Slot M T K V Fit Query Run ((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & _ & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in B;injection B as <-. unfold heap_ptr_at in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
assert(OldMember:forall spec peer,List.In spec(block_rows++[account_index_table]) ->
leaf_table_slot s bs(record_offset spec)(table_address peer) ->reusable_instance_ready s hp peer ->List.In peer old).
{ intros spec peer I (_ & S) P;destruct(row_binding_member s bs _ _ spec Block I)as(before & p & after & E & ((_ & S') & _)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(seed_runtime_group s hp _ _ Group)as(Items & _).
assert(Eq:peer=p)by(apply(reusable_address_unique s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember account_index_table index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
destruct(row_binding_member s tx _ _ row Tx Member)as(pre & item & post & -> & ((_ & Field) & Size & _)).
rewrite Slot in Field;injection Field as Addr.
rewrite app_assoc in Group,Unique.
destruct(set_group_member s t hp owns (old++pre) item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M ltac:(rewrite <-Addr;exact T) K V Run)as(stop & a & P & Align & Span & Kept & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(replay_layout_framed_rows start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize D Byte).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
- intros addr [Control|Rows].
+ apply(Keep (n2w 88)(w2n bs+80-88)addr);[left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor.
destruct Control as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct Rows as[(b & len & S & C)|(b & len & S & C)];apply(Keep b len addr);try exact C;right;
[exists storage|exists index];split;try exact S;apply in_or_app;left;apply in_or_app;now left.
Qed.
End Qz1f8f.

Module Qz1f90.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qz8c3 Qz1f8f.
Theorem tx_mark_keeps_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->mapped s ->
96<=w2n key ->w2n key+20<=w2n bs ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Active M Low High Arg Run Own;pose proof Active as(hp & old & fresh & Ptr & Al & Lim & Room & _ & _ & Ts & _ & Tx & _).
set(spec:=Build_record_table 8 20 24 32).
assert(Member:List.In spec tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) key(proj1 M)Ts Slot Arg Run)as(en & fin & ret & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Active).
assert(Se:gas_cell en tx(record_offset spec)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset spec)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Bound:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
apply(ordered_replay_frame start fin t Exit).
exact(tx_set_preserves_replay start en fin bs pl rows n bo arr tx log builder spec (table_address item)key(n2w 1)ret Ge Member Se Me T K V ltac:(change(w2n key+20<=dimword 64);lia)
(preblock_query_covered bs pl rows n log bo arr builder tx key 20 Low High Bound)Body(ordered_replay_frame start s en Entry Own)).
Qed.
End Qz1f90.

Module Qz1f91.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qzf79 Qzef0 Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem index_setter_from_post_storage {F}(start s t:state 64 F)bs hp item key value ret:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall stop,heap_ptr_at t stop ->owned_replay_storage t stop bs) ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address item) ->truncate_row s hp item ->table_bytes item=20 ->
supported_set_key(table_address item)(array_order(table_arrays_at item))(array_capacity(table_arrays_at item))key hp(table_bytes item) ->
mapped s ->has_word s(strlit "t")(table_address item) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->
ordered_live_replay_block start t.
Proof.
intros Bs Al Lim Storage H Slot R Size Rel M T K V Run ((old & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & BsFit & _ & St & _).
rewrite Bs in B;injection B as <-.
unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _ & Above);specialize(Above _ Slot).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Ptr & _ & Grow).
assert(After:exists target,table_address target=table_address item /\table_bytes target=table_bytes item /\truncate_row t stop target).
{ destruct(public_set_supported_key s t hp item key (Word value) ret R H Al Lim Rel M T K V Run)as[Same|(ns & ord & ht & Ht & _ & Moved)].
- exists item;split;[reflexivity|split;[reflexivity|exact(widen_truncate_row t hp stop item(proj1 Grow)Same)]].
- unfold heap_ptr_at in Ht,Ptr;rewrite Ptr in Ht;injection Ht as <-.
lazymatch type of Moved with truncate_row _ _ ?r => exists r;exact(conj eq_refl(conj eq_refl Moved)) end. }
destruct After as(target & Addr & Width & Done).
pose proof(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & End & pos & idx & live & slots & Lay & _).
destruct(supported_query_separation s _ hp _ _ _ pos _ key _ _ Lay End Al Lim Rel)as(Sep & Fit).
pose proof(public_separated_key_frame s t hp item key value ret R H Lim Sep Fit M T K V Run)as Cells.
assert(Control:forall a,replay_control_word ws hi bs a ->memory t a=memory s a).
{ intros a A;apply(Cells (n2w 88)(w2n bs+80-88)a).
- right;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor;lia.
- destruct Lay as((NL & NE & _) & KL & KE & _);unfold table_outside_segment,segment_apart;change(w2n(n2w 88:word 64))with 88;repeat split;left;lia.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor.
destruct A as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Linked:linked_block_index t bs).
{ exists stop,target;split;[exact Ptr|split;[rewrite Addr;destruct Slot as(Dom & S);split;[now rewrite D|unfold gas_cell;rewrite Control;[exact S|unfold replay_control_word;auto]]|exact(conj Done(eq_trans Width Size))]]. }
apply(replay_after_owned_tables start s t hp stop ws lo hi bs storage Ptr Grow Layout Order (Storage stop Ptr) Linked D Byte);[| |exact Control].
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
Qed.
End Qz1f91.

Module Qz1f92.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qzde4 Qz8d5 Qz1f91 Qze98 Qzf13.
Local Abbreviation mark := (function_body guestFn_record_pre_state_read).
Theorem withdrawal_mark_keeps_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key ret:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->mapped s ->
96<=w2n key ->w2n key+20<=w2n bs ->has_word s(strlit "addr")key ->
evaluate(mark,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Active M Low High Arg Run Own;pose proof Active as(hp & _ & _ & H & Al & Lim & _ & _ & Bs & _).
pose proof Own as((h & ws & lo & hi & base & storage & _ & _ & _ & _ & _ & _ & Ws & _ & B & _ & (top & item & Ptr & Slot & Row & Size) & St & _) & Order).
rewrite Bs in B;injection B as <-. unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Order _ _ _ Ws Bs St)as(_ & _ & Before);specialize(Before _ Slot).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)as(en & fin & rv & k & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Arg;rewrite Arg in Input;injection Input as <-.
destruct(mark_active_block_read s t bs pl rows n bo arr tx log builder key ret M Active Low High Arg Run)as(After & _).
apply(ordered_replay_frame start fin t Exit).
assert(Bg:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Entry;exact Bs).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Se:leaf_table_slot en bs 72(table_address item))by(change(leaf_table_slot(state_frame en)bs 72(table_address item));rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
apply(index_setter_from_post_storage start en fin bs hp item key (n2w 1) rv Bg Al Lim);try assumption.
- intros stop P;apply(active_replay_storage fin stop bs pl rows n bo arr tx log builder P).
change(active_block_transaction_tables(state_frame fin)bs pl rows n bo arr tx log builder);rewrite <-Exit;exact After.
- exact(truncate_row_frame s en hp item Entry Row).
- left;left;rewrite Size;lia.
- exact(ordered_replay_frame start s en Entry Own).
Qed.
End Qz1f92.

Module Qz1f93.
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
Import Qz8d5 Qz173.
Definition block_lookup_tail:=after_account_mark pre.
Definition after_block_read:=match block_lookup_tail with DecCall _ _ _ _ (Seq _ (Seq _ tail))=>tail|_=>Skip end.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qz8d7 Qzaa0.
Local Abbreviation opttail:=(after_account_mark(function_body guestFn_get_account_optional)).
End Qz1f93.

Module Qz1f94.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qz8c3 Qz1f8f.
Import Qz8b8 Qzddf Qzde4 Qz1f90 Qz1f92 Qzcdb Qzdd9 Qz8d7 Qz1f93 Qz1c6 Qze1 Qz81 Qz7.
Local Abbreviation opt := (function_body guestFn_get_account_optional).
Theorem withdrawal_optional_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder addr rv:
let group:=fun u=>active_block_transaction_tables u bs pl rows n bo arr tx log builder in
mapped s ->group s ->96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall before last v,reached opt s after_block_read before ->has_word before(strlit "addr")addr ->
group before ->ordered_live_replay_block start before ->evaluate(after_block_read,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->ordered_live_replay_block start last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros group M Active Lo Hi A Witness Run Own.
assert(GroupFrame:forall u z,state_frame z=state_frame u ->group u ->group z).
{ intros u z E G;change(group(state_frame z));rewrite E;exact G. }
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(proj1(mark_active_address s u bs pl rows n bo arr tx log builder addr M Active Lo Hi A Mark))as U.
pose proof(tx_mark_keeps_replay start s u bs pl rows n bo arr tx log builder addr Active M Lo Hi A Mark Own)as Ru.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(ordered_replay_frame start u t Frame Ru).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(GroupFrame u m Frame U)as Gm.
pose proof(proj1(mark_active_address m z bs pl rows n bo arr tx log builder addr Mm Gm Lo Hi Key Again))as Gz.
pose proof(tx_mark_keeps_replay start m z bs pl rows n bo arr tx log builder addr Gm Mm Lo Hi Key Again (ordered_replay_frame start u m Frame Ru))as Rz.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(ordered_replay_frame start z t (eq_trans Final Same)Rz).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(GroupFrame z en Entry Gz)as Ge.
pose proof(proj1(mark_active_block_read en f bs pl rows n bo arr tx log builder addr r Me Ge Lo Hi Ae Record))as Gf.
pose proof(withdrawal_mark_keeps_replay start en f bs pl rows n bo arr tx log builder addr r Ge Me Lo Hi Ae Record (ordered_replay_frame start z en Entry Rz))as Rf.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(ordered_replay_frame start last t(eq_trans Final Last)(Witness before last v Visit Ab(GroupFrame f before Exit Gf)(ordered_replay_frame start f before Exit Rf)End Time)).
Qed.
End Qz1f94.

Module Qz1f95.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import SourceSemantics.
Import Qzc54 Qz1e Qz81 Qze1 Qze3 Qzd14 Qzcee Qz8d7 Qze99 Qz19f4 Qz8c7 Qz927 Qz8e9 Qz23 Qz5d5.
Lemma replay_row_bounds {F}(s:state 64 F)hp row a:
reusable_instance_ready s hp row ->replay_row_word row a ->
w2n(table_address row)<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros(Base & Width & Wide & Content)(b & len & Seg & Cell).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Content Base Wide b len Seg)as(_ & _ & Top).
destruct Content as(_ & _ & _ & _ & _ & pos & idx & live & slots & ((NL & NE & _) & KL & KE & _) & _).
unfold contained_word in Cell;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem witness_read_keeps_replay input ctxt s0 k en last nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->
FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->ordered_live_replay_block start en ->ordered_live_replay_block start last.
Proof.
intros D start At Initial Nib Prior Saved Run ((hp & ws & lo & hi & bs & storage & H & Layout) & Order).
pose proof Layout as(Lim & _ & Floor & Hi & WsEnd & Ws & Registry & Bs & BsFit & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & StLow & ILow);specialize(ILow _ Ix).
pose proof Registry as(_ & _ & _ & Nibble & _);specialize(Nibble nib Initial).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=guest_table)by exact(path_code _ _ Cs _ _ At).
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(replay_layout_framed_rows start en last hp next ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (after_block_read,en)C eq_refl _ _ Run).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (after_block_read,en)C eq_refl _ _ Run).
- intros a Where;apply(witness_word_kept en last a rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a 0 rv D At H Lim);try assumption;try apply N.le_0_l;
destruct Where as[[->|[(L & U)|[->| ->]]]|[Storage|Index]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);
try pose proof(replay_row_bounds en hp storage a Ready Storage);
try pose proof(replay_row_bounds en hp index a (proj1 Link) Index);lia.
Qed.
End Qz1f95.

Module Qz1f96.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qz66e Qz671 Qz672 Qz1030 Qz189 Qze96.
Theorem tx_peer_resident_query {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp row key:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->table_bytes row=20 ->
transaction_key_words s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->
let a:=table_arrays_at row in resident_table_query(table_address row)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride row)key 20.
Proof.
intros(top & old & fresh & Ptr & A & High & BF & TF & Bs & Ts & Bl & Tx & ND & Group & Bounds) H (_ & Slot) R Width Query Fit a.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(row_binding_member s bs _ _ account_index_table Bl ltac:(apply in_or_app;right;now left))as(pre & item & post & E & ((_ & S) & _)).
change(gas_cell s bs 72=Word(table_address item))in S;rewrite Slot in S;injection S as Addr.
assert(I:List.In item old)by(rewrite E;apply in_elt).
destruct(seed_runtime_group s hp _ _ Group)as(IG & _).
assert(Eq:row=item)by(apply(reusable_address_unique s hp hp row item (proj1 R)(proj1(IG item ltac:(apply in_or_app;now left))));congruence).
subst item.
specialize(Query hp old fresh Bl Tx Group).
assert(Away:forall q,List.In q fresh ->apart_from(instance_segments q)row).
{ intros q J;apply(proj2 Group);try(apply in_or_app;auto).
rewrite E,<-app_assoc,map_app in ND;cbn[map]in ND;intros Same.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address row) ND).
rewrite <-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;now right. }
pose proof(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & _ & pos & nxt & live & slots & Lay & _).
pose proof Lay as(_ & _ & _ & _ & Size & _);rewrite Width in Size.
apply resident_from_separation;[lia|exact Size|exact Fit| |].
- intros x X;destruct(Query x X)as(q & b & len & J & Seg & Cell).
pose proof(instance_span s hp q b len (proj1(proj1 Group q ltac:(apply in_or_app;now right))) Seg);unfold contained_word in Cell;lia.
- intros x X;destruct(Query x X)as(q & b & len & J & Seg & Cell).
destruct(proj1(apart_as_segments _ _)(Away q J) b len Seg)as(Hd & Ks & Ns & Os).
unfold table_regions;pose proof(contained_outside _ _ _ _ _ Cell Hd);pose proof(contained_outside _ _ _ _ _ Cell Ks);
pose proof(contained_outside _ _ _ _ _ Cell Ns);pose proof(contained_outside _ _ _ _ _ Cell Os);tauto.
Qed.
End Qz1f96.

Module Qz1f97.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qzf79 Qzef0 Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1378 Qz1f96 Qz1030 Qzd5e Qzd5d.
Theorem peer_key_index_set_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp item key value ret:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address item) ->truncate_row s hp item ->table_bytes item=20 ->
transaction_key_words s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->
mapped s ->has_word s(strlit "t")(table_address item) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Active H Slot R Size Query Fit M T K V Run ((old & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Active as(front & _ & _ & Ptr0 & Al & Lim & _ & _ & Bs & _).
unfold heap_ptr_at in Ptr0;rewrite H in Ptr0;injection Ptr0 as <-.
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & BsFit & _ & St & _).
rewrite Bs in B;injection B as <-.
unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _ & Above);specialize(Above _ Slot).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Ptr & _ & Grow).
pose proof(tx_peer_resident_query s bs pl rows n bo arr tx log builder hp item key Active H Slot R Size Query Fit)as Q.
destruct(active_block_peer_set s t bs pl rows n bo arr tx log builder account_index_table (table_address item) key value ret M Active
ltac:(apply in_or_app;right;now left) (proj2 Slot) T K V Fit Query Run)as(New & Words & Counts).
assert(After:exists target,table_address target=table_address item /\table_bytes target=table_bytes item /\truncate_row t stop target).
{ destruct(resident_query_truncate_result s t hp item key value ret R H Al Lim ltac:(rewrite Size;exact Q) M T K V Run)as[Same|(ns & ord & ht & Ht & _ & Moved)].
- exists item;split;[reflexivity|split;[reflexivity|exact(widen_truncate_row t hp stop item(proj1 Grow)Same)]].
- unfold heap_ptr_at in Ht,Ptr;rewrite Ptr in Ht;injection Ht as <-.
lazymatch type of Moved with truncate_row _ _ ?r => exists r;exact(conj eq_refl(conj eq_refl Moved)) end. }
destruct After as(target & Addr & Width & Done).
assert(Control:forall a,replay_control_word ws hi bs a ->memory t a=memory s a).
{ intros a A;apply(Words (n2w 88)(w2n bs+80-88)a).
- left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor.
destruct A as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Linked:linked_block_index t bs).
{ exists stop,target;split;[exact Ptr|split;[rewrite Addr;destruct Slot as(Dom & S);split;[now rewrite D|unfold gas_cell;rewrite Control;[exact S|unfold replay_control_word;auto]]|exact(conj Done(eq_trans Width Size))]]. }
apply(replay_after_owned_tables start s t hp stop ws lo hi bs storage Ptr Grow Layout Order (active_replay_storage t stop bs pl rows n bo arr tx log builder Ptr New) Linked D Byte);[| |exact Control].
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
Qed.
End Qz1f97.

Module Qz1f98.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qzde4 Qz8d5 Qz1f91 Qze98 Qzf13.
Local Abbreviation mark := (function_body guestFn_record_pre_state_read).
Import Qz1030 Qz1f97.
Theorem peer_mark_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key ret:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->mapped s ->
transaction_key_words s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->has_word s(strlit "addr")key ->
evaluate(mark,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Active M Query Fit Arg Run Own;pose proof Active as(hp & _ & _ & H & Al & Lim & _ & _ & Bs & _).
pose proof Own as((h & ws & lo & hi & base & storage & _ & _ & _ & _ & _ & _ & Ws & _ & B & _ & (top & item & Ptr & Slot & Row & Size) & St & _) & Order).
rewrite Bs in B;injection B as <-. unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Order _ _ _ Ws Bs St)as(_ & _ & Before);specialize(Before _ Slot).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)as(en & fin & rv & k & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Arg;rewrite Arg in Input;injection Input as <-.
apply(ordered_replay_frame start fin t Exit).
assert(Bg:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Entry;exact Bs).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Se:leaf_table_slot en bs 72(table_address item))by(change(leaf_table_slot(state_frame en)bs 72(table_address item));rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Active).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder key 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder key 20);rewrite Entry;exact Query).
exact(peer_key_index_set_replay start en fin bs pl rows n bo arr tx log builder hp item key (n2w 1) rv Ge Pe Se (truncate_row_frame s en hp item Entry Row) Size Q Fit Me T K V Body (ordered_replay_frame start s en Entry Own)).
Qed.
End Qz1f98.

Module Qz1f99.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qz8c3 Qz1f8f.
Import Qz8b8 Qzddf Qzde4 Qz1f90 Qz1f92 Qzcdb Qzdd9 Qz8d7 Qz1f93 Qz1c6 Qze1 Qz81 Qz7.
Local Abbreviation opt := (function_body guestFn_get_account_optional).
Import SourceSemantics.
Import Qze3 Qz23 Qz2ac Qz450 Qz1f94 Qz1f87 Qz1f95 Qz1e Qz5d5.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Import Qz1030 Qz1f98.
Theorem initialized_withdrawal_prior_replay input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start withdraw entry ->reached withdraw entry block_lookup_tail s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Root At G Addr Fit Query U P Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Lookup.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr rv (reached_root _ _) (path_code _ _ (proj1 M)_ _ Lookup) Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)].
- exact(ordered_replay_frame start s t Fr Own).
- assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
pose proof(peer_mark_replay start en fin bs pl rows n bo arr tx log builder addr val Ge
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Lookup Visit)) Q Fit Arg Mark(ordered_replay_frame start s en Eq Own))as R.
destruct(withdrawal_nibble_bindings input ctxt s0 k entry _ before D Root (reached_trans _ _ _ _ _ _ At Reach))as(nib & Now & Initial).
exact(ordered_replay_frame start last t Exit(witness_read_keeps_replay input ctxt s0 k before last nib rv D (reached_trans _ _ _ _ _ _ Lookup Reach) Initial Now U P Read(ordered_replay_frame start fin before Back R))).
Qed.
End Qz1f99.

Module Qz1f9a.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Section Protect.
Context {F:Type}(s:state 64 F)(hp ws:word 64)(hi:N)(bs:word 64)(storage index:table_instance).
Lemma separated_replay_words old fresh owns (covered:word 64->N->Prop):
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
instance_group s hp owns(old++fresh) ->
leaf_table_slot s bs 32(table_address storage) ->reusable_instance_ready s hp storage ->
leaf_table_slot s bs 72(table_address index) ->reusable_instance_ready s hp index ->
w2n sponge_frontier<=hi ->hi<=w2n ws ->w2n ws+8<=w2n bs ->w2n bs+80<=w2n hp ->
covered (n2w 88)(w2n bs+80-88) ->
(forall r b len,List.In r old ->instance_segments r b len ->covered b len) ->
forall a,replay_control_word ws hi bs a \/replay_row_word storage a \/replay_row_word index a ->
exists b len,covered b len /\contained_word b len a.
Proof.
intros Block Group St Ready Ix Link Floor Hi Early BsFit Prefix Segments.
assert(OldMember:forall spec peer,List.In spec(block_rows++[account_index_table]) ->
leaf_table_slot s bs(record_offset spec)(table_address peer) ->reusable_instance_ready s hp peer ->List.In peer old).
{ intros spec peer I (_ & S) P;destruct(row_binding_member s bs _ _ spec Block I)as(before & p & after & E & ((_ & S') & _)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(seed_runtime_group s hp _ _ Group)as(Items & _).
assert(Eq:peer=p)by(apply(reusable_address_unique s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember account_index_table index);[apply in_or_app;right;now left|exact Ix|exact Link]).
intros addr [Control|Rows].
- exists(n2w 88),(w2n bs+80-88);split;[exact Prefix|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor.
destruct Control as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct Rows as[(b & len & Seg & Cell)|(b & len & Seg & Cell)];exists b,len;split;try exact Cell;
[exact(Segments storage b len StIn Seg)|exact(Segments index b len IxIn Seg)].
Qed.
End Protect.
End Qz1f9a.

Module Qz1f9b.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qz1f9a.
Theorem replay_through_protected_regions {F}(start s t:state 64 F)hp stop bs old fresh owns (protected:word 64->N->Prop):
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
instance_group s hp owns(old++fresh) ->protected (n2w 88)(w2n bs+80-88) ->
(forall r b len,List.In r old ->instance_segments r b len ->protected b len) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall b len a,protected b len ->contained_word b len a ->memory t a=memory s a) ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros H P Span Bs Block Group Prefix Sep Dom Byte Ws1 Bs1 Keep ((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & BsFit & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in B;injection B as <-. unfold heap_ptr_at in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
apply(replay_layout_framed_rows start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte Ws1 Bs1).
intros a Cell;destruct(separated_replay_words s hp ws hi bs storage index old fresh owns protected Block Group St Ready Ix(proj1 Link) ltac:(lia) Hi Early BsFit Prefix Sep a Cell)as(b & len & R & In).
exact(Keep b len a R In).
Qed.
End Qz1f9b.

Module Qz1f9c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz8b7.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Parameters.
Import Qz102e Qz103a Qz1091 Qz629 Qz10bd Qz10ca Qz378 Qz2db Qz5be Qz17c Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz1e Qz31b Qz44f Qz7c1 Qz628 Qzccc Qzad2 Qz318 Qz6ad Qz5bf Qz1084 Qz10cb Qz55.
Import Qz10cc Qz1052 Qz107e Qz107b Qz10c7 Qz103b Qz10bf Qze97 Qz107a Qz104a.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz10e1 Qz10cd Qz632 Qz600.
Import Qz10e5 Qz10e7 Qze99 Qze98 Qze50 Qz1c7 Qz670 Qz17c.
Import Qz10e8 Qz1152 Qz1153 Qz1154 Qzd5a Qz332 Qz602 Qz649.
Import Qz1155 Qz10e9 Qz10eb.
Import Qz114b Qz114a Qz111f Qz1104 Qz1103 Qz1136 Qz1147 Qz1156 Qz114e Qz114d Qz114f Qz10e4.
Import Qz1f9b Qz19fb Qz1281 Qz889 Qzc49.
Example alloc_preserves_replay_globals:
keeps_key (strlit "ws") outside_state_init alloc_body=true /\ keeps_key (strlit "bs") after_init_name alloc_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem index_allocation_replay {F}(initial s t:state 64 F) bs pl rows n bo arr tx log buf rv:
let region:=BuilderKeyBuffer buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial alloc_body s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
active_block_transaction_tables s bs pl rows n bo arr tx log region ->
active_builder_index s bs pl rows n bo arr tx log region buf ->
evaluate(alloc_body,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block initial s ->ordered_live_replay_block initial t.
Proof.
intros region M Base Root Low Before Hi Align KB (hp & old & fresh & H & A & Max & BL & TL & Bs & Ts & B & T & Unique & Gr & Bounds) Index Run.
destruct(Index hp old fresh H B T Gr)as(r & Global & Width & Order & Ready & Apart & Scratch).
set(owns:=builder_protected_segments bs tx(old++fresh)).
assert(Sep:apart_from(with_builder_buffer owns buf)r).
{ intros b k c len [O|O] Seg;[exact(Apart b k c len O Seg)|exact(Scratch b k c len O Seg)]. }
assert(Range:forall b k,with_builder_buffer owns buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L & W & Wide & Content);exact(table_contents_segments s hp _ _ _ _ Content L Wide b k Seg).
- unfold sourceBase in Low;lia. }
destruct(index_allocation_updates_row_origin initial s t hp r buf rv owns M Base Root H A ltac:(lia) Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia) KB Global Run)
as(top & arrays & Ptr & Al & Span & New & Away & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(replay_through_protected_regions initial s t hp top bs old fresh _ owns H Ptr Span Bs B Gr (or_introl(conj eq_refl eq_refl)) _ D Byte _ _ _).
- intros q b k In Seg;right;right;exists q;split;[apply in_or_app;auto|exact Seg].
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(alloc_body,s)(path_code _ _ (proj1 M) _ _ Root)(proj1 alloc_preserves_replay_globals) _ _ Run).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(alloc_body,s)(path_code _ _ (proj1 M) _ _ Root)(proj2 alloc_preserves_replay_globals) _ _ Run).
- intros b k x O Cell;apply(Words b k x O Cell);unfold contained_word in Cell.
destruct O as[(-> & ->)|[(-> & ->)|(q & In & Seg)]].
+ change(w2n(n2w 88:word 64))with 88 in Cell;unfold sourceBase in Low;lia.
+ lia.
+ assert(Buf:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold withdrawal_block_regions,region;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold segment_apart in *;lia.
Qed.
End Qz1f9c.

Module Qz1f9d.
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
Import Qz1184 Qz1f8e Qz1f99 Qz1f9c Qz19fb Qz19fc.
Theorem initialized_catalog_index_replay input ctxt s0 k entry s t bs pl rows n bo arr tx log buf nib (cell:word 64) pins rv
hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start (function_body guestFn_process_withdrawals)entry ->
reached (function_body guestFn_process_withdrawals)entry index_body s ->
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
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start builder Root At KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(initialized_catalog_index_transfer_invariant input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins 0 rv hp directory segments records zones floor (ordered_live_replay_block start) D Full KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run (N.le_0_l _) (ordered_replay_frame start s (state_frame s) eq_refl Own))as Transfer.
apply(ordered_replay_frame start (state_frame t) t eq_refl).
refine(proj1(Transfer _ _ _)).
- intros p x y Piece Mx Key Active Do O;apply(ordered_replay_frame start y (state_frame y)eq_refl).
exact(index_key_piece_replay start x y p buf bs pl rows n bo arr tx log Piece Mx Key Low Hi Active Do (ordered_replay_frame start (state_frame x)x eq_refl O)).
- intros x y addr val Visit Active Arg Fit Q Read O;apply(ordered_replay_frame start y (state_frame y)eq_refl).
exact(initialized_withdrawal_prior_replay input ctxt s0 k entry x y bs pl rows n bo arr tx log builder addr val D Root (reached_trans _ _ _ _ _ _ At Visit) Active Arg Fit Q U P Read (ordered_replay_frame start (state_frame x)x eq_refl O)).
- intros x y val Visit Key Active Ix Alloc O;apply(ordered_replay_frame start y (state_frame y)eq_refl).
refine(index_allocation_replay start x y bs pl rows n bo arr tx log buf val M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full Visit) _ Low Hi Align Key Active Ix Alloc (ordered_replay_frame start (state_frame x)x eq_refl O)).
change(w2n sponge_frontier)with 2701132496 in Floor;unfold sourceBase;lia.
Qed.
End Qz1f9d.

Module Qz1f9e.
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
Import Qz1f9d Qz19fb.
Theorem catalog_iteration_index_replay input ctxt s0 k body en w pl rows n bo arr idx buf (cell:word 64) pins nib b x u z val hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_withdrawals)body ->
reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->

reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x index_body u ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x (w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
active_block_transaction_tables u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->pinned_sources u(w_ts w)pins ->
separated_builder_index u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
ordered_live_replay_block start u ->ordered_live_replay_block start z.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor Own.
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
refine(initialized_catalog_index_replay input ctxt s0 k body u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w) buf nib cell pins val
hp directory segments records zones floor D Root Full Key Ni NL Floor Before ltac:(lia) Align Hi (withdrawal_pinned_transaction_rows pins Off) G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run Own).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
exact(iteration_index_item_operand start x u pre (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) buf M (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ B It))) Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia) HH).
Qed.
End Qz1f9e.

Module Qz1f9f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qzdef Qz8f2 Qz9d Qzc01.
Import Qz1f8d.
Theorem active_key_buffer_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder:
let buf:=block_key_address bs in active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n buf)52 ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intro buf;apply(active_scratch_region_replay start s t bs pl rows n bo arr tx log builder buf 52).
- exact(active_key_region bs pl rows n bo arr tx log builder).
- lia.
Qed.
End Qz1f9f.

Module Qz1fa0.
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
Import Qzdef Qz8f2.
Import alignment.
Import Qz1f8f Qz19fc Qz19fb.
Theorem mark_active_code_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros M G addr FitKey Addr Run Own;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,query_words addr(record_key_size row)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
apply(ordered_replay_frame start fin t Exit).
exact(tx_set_preserves_replay start en fin bs pl rows n bo arr tx log builder row (table_address item) addr (n2w 1) rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia) Covered Body (ordered_replay_frame start s en Entry Own)).
Qed.
End Qz1fa0.

Module Qz1fa1.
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
Import Qzdf1 Qz1f9f Qz1fa0 Qz19fc Qz19fb Qz19f3.
Lemma replay_same_data {F}(start s t:state 64 F):
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Same D B (Live & O);injection Same as Mem G;split.
- apply(live_replay_block_transfer start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(slot_order_transfer s t);try now rewrite G.
+ intros bs off tab _ _ (H & V);split;[now rewrite <-D|unfold gas_cell in *;now rewrite Mem in V].
+ exact O.
Qed.
Import Qz8de Qz670 Qzd5d.
Theorem active_code_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros buf M G Buf Lo Floor Run Own.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(replay_same_data start s t Data Dom Byte Own).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
pose proof(replay_same_data start s en Before De Be Own)as Oe.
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
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0;
pose proof(active_key_buffer_replay start entry z bs pl rows n bo arr tx log builder Ge0 Lo Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around (ordered_replay_frame start en entry eq_refl Oe))as Oz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
pose proof(mark_active_code_replay start u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write (ordered_replay_frame start z u eq_refl Oz))as Om.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(replay_same_data start mid t All);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Om].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qz1fa1.

Module Qz1fa2.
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
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Parameters.
Import Qz102e Qz103a Qz1091 Qz629 Qz10bd Qz10ca Qz378 Qz2db Qz5be Qz17c Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz1e Qz31b Qz44f Qz7c1 Qz628 Qzccc Qzad2 Qz318 Qz6ad Qz5bf Qz1084 Qz10cb Qz55.
Import Qz5ff Qz10bc Qz10e9 Qz10eb Qz10e4 Qze9a Qz107e Qz103b Qz8b7.
Import Qz116c Qz1157 Qz116f Qz116d Qz1178 Qz1156 Qz114e Qz1136 Qz111f Qz114d Qz1177 Qz1160 Qz116b Qz115e Qz111c Qz1030.
Import Qz114c.
Import Qz116e Qz111d Qz1166.
Theorem catalog_vector_unchanged {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones frame f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
catalog_directory u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
(forall a,cells frame a ->exists base len,catalog_protected_region segments records zones base len /\contained_word base len a) ->
forall a,cells frame a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Geometry.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(path_code _ _ (proj1 Mb) _ _ At)as C.
assert(Vec:List.In f builder_vector_changes)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Full:List.In f Qz10bc.withdrawal_account_changes)by(cbn[Qz10bc.withdrawal_account_changes map List.In]in *;tauto).
pose proof(account_vector_body f vs cmd ls rt Full Vec Look)as Vbody.
assert(Key:exists key,has_word u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(vector_balance_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_nonce_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & _ & K & _ & _);eauto.
- destruct(vector_code_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_remove_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _);eauto. }
destruct Key as(key & K);destruct(Operand key K)as(Fit & Words).
destruct Snapshot as(old & fresh & Bl & Tx & Group & Sep).
assert(EntryDir:framed_directory_entry u frame).
{ refine(directory_from_iterator_key u hp directory key segments (catalog_regions records zones) frame bs pl rows n bo arr tx log builder old fresh
(catalog_directory_resident u hp directory segments records zones Dir) A Bound K Fit Words Bl Tx Group _ _ _).
- intros r base len In Sg;apply(proj1(Sep r ltac:(apply in_or_app;now right) base len Sg)).
- intros x X;destruct(Geometry x X)as(base & len & R & Cell);exact(proj1(catalog_protected_word _ _ _ _ _ _ R Cell)).
- intros x X;destruct(Geometry x X)as(base & len & R & Cell);exact(proj2(catalog_protected_word _ _ _ _ _ _ R Cell)). }
assert(Setup:forall x,reached cmd u(function_body guestFn_bal_ensure_account)x ->framed_directory_entry x frame)by(intros x Here;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(removal_lookup false)x ->resident_directory_entry x frame)by(intros x Here;apply framed_directory_readable;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_intror eq_refl))).
refine(directory_vector_change start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At (proj1 Dir) (proj2 Bound) Setup _ Run).
intros x Here;exact(directory_removal_layout cmd start en u x frame Vbody (proj1 M) Root (reached_trans _ _ _ _ _ _ Bsite At) Removal Here).
Qed.
End Qz1fa2.

Module Qz1fa3.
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
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Parameters.
Import Qz102e Qz103a Qz1091 Qz629 Qz10bd Qz10ca Qz378 Qz2db Qz5be Qz17c Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz1e Qz31b Qz44f Qz7c1 Qz628 Qzccc Qzad2 Qz318 Qz6ad Qz5bf Qz1084 Qz10cb Qz55.
Import Qz5ff Qz10bc Qz10e9 Qz10eb Qz10e4 Qze9a Qz107e Qz103b Qz8b7.
Import Qz116c Qz1157 Qz116f Qz116d Qz1178 Qz1156 Qz114e Qz1136 Qz111f Qz114d Qz1177 Qz1160 Qz1166 Qz116b Qz115e Qz111c Qz111d Qz1030.
Import Qz114c.
Import Qz1fa2 Qz889.
Theorem catalog_vector_regions {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
catalog_directory u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
exists stop,heap_ptr_at z stop /\w2n hp<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") /\
FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals u)(strlit "bs") /\
forall base len a,catalog_protected_region segments records zones base len ->contained_word base len a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(path_code _ _ (proj1 Mb) _ _ At)as C.
assert(Vec:List.In f builder_vector_changes)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Safe:check_marks [] cmd=true /\writes_other_heap cmd=true /\excludes_site mem_init_mark after_memory_init cmd=true /\
keeps_key(strlit "bs")after_init_name cmd=true /\keeps_key(strlit "ws")outside_state_init cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
first [lookup_merge_table_body Look (function_body guestFn_add_balance_change)
|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)
|lookup_merge_table_body Look (function_body guestFn_add_code_change)
|lookup_merge_table_body Look (function_body guestFn_add_storage_write)
|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)
|lookup_merge_table_body Look (function_body guestFn_remove_storage_write)];
repeat split;reflexivity. }
destruct Safe as(Marks & Pure & NoInit & Block & Ws).
destruct(returning_marked_heap_floor cmd u z (w2n hp) rv C Marks Pure NoInit
(ex_intro _ hp(conj(proj1 Dir)(conj(N.le_refl _)(proj2 Bound)))) Run)as(stop & Ptr & Grow).
exists stop;split;[exact Ptr|split;[exact Grow|split;[exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(cmd,u) C Ws _ _ Run)|split;[exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(cmd,u) C Block _ _ Run)|]]]].
intros q len a Reg In.
set(frame:=sender_snapshot (contained_word q len)(memory u)).
refine(catalog_vector_unchanged start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones frame f vs cmd ls rt rv
M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand _ a In).
intros addr Inside;exists q,len;exact(conj Reg Inside).
Qed.
End Qz1fa3.

Module Qz1fa4.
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
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Parameters.
Import Qz102e Qz103a Qz1091 Qz629 Qz10bd Qz10ca Qz378 Qz2db Qz5be Qz17c Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz1e Qz31b Qz44f Qz7c1 Qz628 Qzccc Qzad2 Qz318 Qz6ad Qz5bf Qz1084 Qz10cb Qz55.
Import Qz5ff Qz10bc Qz10e9 Qz10eb Qz10e4 Qze9a Qz107e Qz103b Qz8b7.
Import Qz116c Qz1157 Qz116f Qz116d Qz1178 Qz1156 Qz114e Qz1136 Qz111f Qz114d Qz1177 Qz1160 Qz1166 Qz116b Qz115e Qz111c Qz111d Qz1030.
Import Qz114c.
Import Qz1fa2 Qz889.
Import Qz1fa3 Qz1f9b Qz19fb.
Theorem catalog_vector_replay {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
catalog_directory u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->
catalog_protected_region segments records zones (n2w 88)(w2n bs+80-88) ->
ordered_live_replay_block start u ->ordered_live_replay_block start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Bs Prefix Own.
destruct(catalog_vector_regions start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand)as(stop & Ptr & Grow & Ws & B & Keep).
destruct Snapshot as(old & fresh & Bl & Tx & Group & Sep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(replay_through_protected_regions start u z hp stop bs old fresh _ (catalog_protected_region segments records zones)
(proj1 Dir) Ptr Grow Bs Bl Group Prefix _ D Byte Ws B Keep Own).
intros r base len I Seg;apply(Sep r);[apply in_or_app;now left|exact Seg].
Qed.
End Qz1fa4.

Module Qz1fa5.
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
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Parameters.
Import Qz102e Qz103a Qz1091 Qz629 Qz10bd Qz10ca Qz378 Qz2db Qz5be Qz17c Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz1e Qz31b Qz44f Qz7c1 Qz628 Qzccc Qzad2 Qz318 Qz6ad Qz5bf Qz1084 Qz10cb Qz55.
Import Qz5ff Qz10bc Qz10e9 Qz10eb Qz10e4 Qze9a Qz107e Qz103b Qz8b7.
Import Qz116c Qz1157 Qz116f Qz116d Qz1178 Qz1156 Qz114e Qz1136 Qz111f Qz114d Qz1177 Qz1160 Qz1166 Qz116b Qz115e Qz111c Qz111d Qz1030.
Import Qz114c.
Import Qz1fa2 Qz889.
Import Qz1fa3 Qz1f9b Qz19fb.
Import Qz1fa4 Qz15b3 Qz1180 Qz1104.
Theorem catalog_vector_replay_from_floor {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones floor f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
catalog_directory u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->
96<=w2n bs ->w2n bs+80<=floor<=w2n hp ->catalog_address_floor directory records zones floor ->
ordered_live_replay_block start u ->ordered_live_replay_block start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snap Operand Bs Low Range Floor.
set(prefix:=n2w 88:word 64);set(len:=w2n bs+80-88).
assert(L:w2n prefix=88)by reflexivity.
destruct(protect_catalog_prefix u hp directory segments records zones floor prefix len Dir Floor ltac:(lia) ltac:(unfold len;lia) ltac:(unfold len;lia) (proj2 Range))as(Directory & Prefix).
refine(catalog_vector_replay start en b u z bs pl rows n bo arr tx log builder hp directory (protect_early_region segments prefix len) records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Directory A Bound _ Operand Bs Prefix).
destruct Snap as(old & fresh & Bl & Tx & Group & Sep);exists old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Group|]]].
intros item I q k Sg;destruct(Sep item I q k Sg)as((p & n0 & Part & Lo & Hi) & Outside).
split;[exists p,n0;exact(conj(or_introl Part)(conj Lo Hi))|exact Outside].
Qed.
End Qz1fa5.

Module Qz1fa6.
Import Qz8b7.
Import Base.
Import words.
Import panSem.
Import Qzc0c Qzc08 Qz6a5 Qz184 Qzd4 Qzd60.

Lemma different_row_addresses {F}(s:state 64 F) bs specs items:
List.Forall2(represents_block_row s bs)specs items ->List.NoDup(map table_address items) ->
forall x y,List.In x specs ->List.In y specs ->x<>y ->
exists r q,List.In r items /\List.In q items /\represents_block_row s bs x r /\represents_block_row s bs y q /\table_address r<>table_address q.
Proof.
intros P;induction P as[|spec item more rest Bind Rows IH];intros Unique x y X Y Ne;[contradiction|].
inversion Unique as[|addr addrs Outside Tail];subst.
destruct X as[<-|X],Y as[<-|Y];[contradiction| | |].
- destruct(Qzd60.row_binding_member s bs more rest y Rows Y)as(pre & q & post & Eq & By).
assert(In:List.In q rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists item,q;split;[left;reflexivity|split;[right;exact In|split;[exact Bind|split;[exact By|]]]].
intro E;apply Outside;rewrite E;now apply in_map.
- destruct(Qzd60.row_binding_member s bs more rest x Rows X)as(pre & r & post & Eq & Bx).
assert(In:List.In r rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists r,item;split;[right;exact In|split;[left;reflexivity|split;[exact Bx|split;[exact Bind|]]]].
intro E;apply Outside;rewrite <-E;now apply in_map.
- destruct(IH Tail x y X Y Ne)as(r & q & Ir & Iq & Bx & By & Apart).
exists r,q;split;[right;exact Ir|split;[right;exact Iq|auto]].
Qed.

Import Qz6aa Qz159 Qze97 Qz670.
Open Scope N_scope.




Import Qz1035.



Import Qzd65 Qzd5d Qzd5e Qzd62.
End Qz1fa6.

Module Qz1fa7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qz1fa6.
Lemma bound_replay_peer {F}(s:state 64 F)bs specs items pre item post row spec peer hp owns:
List.Forall2(represents_block_row s bs)specs items ->List.NoDup(map table_address items) ->
instance_group s hp owns items ->items=pre++item::post ->List.In row specs ->List.In spec specs ->row<>spec ->
gas_cell s bs(record_offset row)=Word(table_address item) ->
leaf_table_slot s bs(record_offset spec)(table_address peer) ->reusable_instance_ready s hp peer ->
List.In peer(pre++post).
Proof.
intros Rows ND Group Split Ir Is Ne Slot (_ & Bind) Ready.
destruct(different_row_addresses s bs specs items Rows ND row spec Ir Is Ne)as(x & y & Ix & Iy & ((_ & X) & _) & ((_ & Y) & _) & Diff).
rewrite Slot in X;injection X as Ex;rewrite Bind in Y;injection Y as Ey.
destruct(seed_runtime_group s hp owns items Group)as(G & _).
assert(E:peer=y)by(apply(reusable_address_unique s hp hp peer y Ready(proj1(G y Iy)));congruence).
subst peer;rewrite Split in Iy;apply in_app_or in Iy as[L|[E|R]];[apply in_or_app;auto|subst y;congruence|apply in_or_app;auto].
Qed.
End Qz1fa7.

Module Qz1fa8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qz102c Qz1fa7 Qz1e Qze1 Qz81 Qze3 Qz2ac.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Theorem active_union_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder br tr dst src ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
mapped start ->reached Qz1e.entry_call start union_body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
record_offset br<>32 ->record_offset br<>72 ->gas_cell s bs(record_offset br)=Word dst ->
gas_cell s tx(record_offset tr)=Word src ->has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros owns M At (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Bin Tin Sizes NotSt NotIx D S Dst Src Run ((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & _ & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in B;injection B as <-. unfold heap_ptr_at in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
assert(Subset:forall r,List.In r old ->List.In r(old++fresh))by(intros;apply in_or_app;auto).
assert(OG:instance_group s hp owns old)by(split;[intros r I;exact(proj1 Group r(Subset r I))|intros r q I J;exact(proj2 Group r q(Subset r I)(Subset q J))]).
assert(ND:List.NoDup(map table_address old))by(rewrite map_app in Unique0;now apply NoDup_app_remove_r in Unique0).
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(group_union_returns start s hp owns pre item (post++fresh) other M At ltac:(congruence) ltac:(congruence) Peer
ltac:(congruence) Unique Bounds t ret H Al Limit Group Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(Peers:forall spec peer,List.In spec(block_rows++[account_index_table]) ->br<>spec ->leaf_table_slot s bs(record_offset spec)(table_address peer) ->reusable_instance_ready s hp peer ->List.In peer(pre++(post++fresh))).
{ intros spec peer Member Ne Slot Ready0.
pose proof(bound_replay_peer s bs _ old pre item post br spec peer hp owns Block ND OG OldEq Bin Member Ne ltac:(congruence) Slot Ready0)as InP.
apply in_app_or in InP as[L|R];apply in_or_app;[now left|right;apply in_or_app;now left]. }
assert(StIn:List.In storage(pre++(post++fresh)))by(apply(Peers(Build_record_table 32 20 24 32));[cbn[block_rows List.app List.In];tauto|intros ->;apply NotSt;reflexivity|exact St|exact Ready]).
assert(IxIn:List.In index(pre++(post++fresh)))by(apply(Peers account_index_table);[apply in_or_app;right;now left|intros ->;apply NotIx;reflexivity|exact Ix|exact(proj1 Link)]).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(replay_layout_framed_rows start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (union_body,s)(path_code _ _ (proj1 M)_ _ At)eq_refl _ _ Run).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (union_body,s)(path_code _ _ (proj1 M)_ _ At)eq_refl _ _ Run).
- intros addr [Control|Rows].
+ apply(Keep (n2w 88)(w2n bs+80-88)addr);[left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor.
destruct Control as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct Rows as[(b & len & Seg & Cell)|(b & len & Seg & Cell)];apply(Keep b len addr);try exact Cell;right;[exists storage|exists index];auto.
Qed.
End Qz1fa8.

Module Qz1fa9.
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
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz1437 Qz1039 Qz1033 Qz1032.
Import Qz1441 Qz1fa8 Qz19fc Qz19fb.
Theorem withdrawal_union_field_replay {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder off:
mapped initial ->reached Qz1e.entry_call initial (union_field_call off)s ->
List.In off [24;8;40;16;48] ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
evaluate(union_field_call off,s)=(None,t) ->ordered_live_replay_block initial s ->ordered_live_replay_block initial t.
Proof.
intros M At In G Run Own.
pose proof G as(hp & old & fresh & Ptr & A & Max & BFit & TFit & B & T & Block & Tx & ND & Rest).
destruct(matched_withdrawal_rows off In)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[account_index_table]))by(apply in_or_app;auto).
destruct(row_binding_member s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(row_binding_member s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(direct_union_return s t off bs tx (table_address source)(table_address target)(path_code _ _ (proj1 M) _ _ At)
B T DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:gas_cell en bs(record_offset br)=Word(table_address target))
by(change(gas_cell(state_frame en)bs(record_offset br)=Word(table_address target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:gas_cell en tx(record_offset tr)=Word(table_address source))
by(change(gas_cell(state_frame en)tx(record_offset tr)=Word(table_address source));rewrite Entry,To;exact(proj2 SS)).
apply(ordered_replay_frame initial end_ t Exit).
apply(active_union_replay initial en end_ bs pl rows n bo arr tx log builder br tr (table_address target) (table_address source) val M
(reached_child _ _ _ _ _ _ At Edge) Ge Brow Tr Width);try assumption.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- exact(ordered_replay_frame initial s en Entry Own).
Qed.
End Qz1fa9.

Module Qz1faa.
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
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz1437 Qz1039 Qz1033 Qz1032.
Import Qz1441 Qz1c6 Qz648 Qz44a.
Local Abbreviation body := (function_body guestFn_merge_tx_into_block).
Import Qz1fa9 Qz19fc Qz19fb.
Theorem active_withdrawal_merge_replay {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder storage rv:
mapped initial ->reached Qz1e.entry_call initial body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
96<=w2n bs ->leaf_table_slot s tx 32 storage ->gas_cell s storage 24=Word(n2w 0) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block initial s ->ordered_live_replay_block initial t.
Proof.
intros M Root G Prior Slot Count R Own.
assert(Start:reached body s body s)by(apply reached_root).

do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(returning_sequence p0 q0 _ _ _ eq_refl R)as(mid & Run & Rest)end end;
lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached body s (union_field_call off) st)by(eapply reached_child;[exact Start|apply seq_left_run]);
pose proof(withdrawal_union_field_replay initial st mid bs pl rows n bo arr tx log builder off M (reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G Run Own)as NextReplay;
destruct(active_withdrawal_one_union initial st mid bs pl rows n bo arr tx log builder (n2w 88) storage off M
(reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G ltac:(reflexivity) Prior Slot Count Run)as(New & NewSlot & NewCount & K);
clear Own G Slot Count K At;rename NextReplay into Own,New into G,NewSlot into Slot,NewCount into Count end end;
lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached body s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>assert(Outer:withdrawal_empty_outer u)end.
{ exists tx,storage;destruct G as(h & old & fresh & _ & _ & _ & _ & _ & _ & T & _);exact(conj T(conj Slot Count)). }
exact(ordered_replay_frame initial _ t(empty_outer_tail_frame _ t rv Outer R)Own).
Qed.
End Qz1faa.

Module Qz1fab.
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

Import Qz118b Qz1f9e Qz1fa1 Qz1fa5 Qz1faa Qz19fb Qz19fc.
Theorem catalog_account_scan_replay input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_withdrawals)body ->reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
evaluate(system_incorporate_call,en)=(None,fin) ->
active_block_transaction_tables en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
pinned_sources en(w_ts w)pins ->
withdrawal_scan_catalog en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->w2n(w_bs w)+80<=floor ->
ordered_live_replay_block start en ->ordered_live_replay_block start fin.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Group Pin Catalog NibFloor SpongeFloor PrefixBound Own.
set(bs:=w_bs w)in *;set(tx:=w_ts w)in *;set(log:=w_log w)in *;set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(path_code _ _ (proj1 M) _ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
destruct(returning_merge_stages en fin C Merge)as(b & next & tail & z & val & B & Build & B0 & E & E0 & TailRun & Last & Clock).
pose proof(path_code _ _ C _ _ B)as Cb.
destruct(withdrawal_builder_account_stages b next Cb Build)as(first & mid & Here & Entry & Loop & Tail & Exit).

pose proof Group as(hp0 & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tx & _ & Gr & _).
destruct(row_binding_member en tx tx_rows fresh (Build_record_table 16 20 24 32) Tx (or_intror(or_introl eq_refl)))
as(pre & item & post & Row & Slot & Width & _).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:leaf_table_slot b tx 16(table_address item))by(change(leaf_table_slot(state_frame b)tx 16(table_address item));rewrite B0;exact Slot).
assert(Peer:account_write_member en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,state_frame(state_frame x)=state_frame x)
by(intros [];reflexivity).
destruct(withdrawal_key_at_merge en bo arr idx w W
(initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(KeyId & KeyLow & KeyEnd).
change(w2n bs+80<=w2n(block_key_address bs))in KeyLow.
change(w2n(block_key_address bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & Log & Out & _).
change(w_buf w=block_key_address bs)in KeyId;rewrite <-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>
ordered_live_replay_block start y /\active_block_transaction_tables y bs pl rows n bo arr tx log builder /\pinned_sources y tx pins /\
account_write_member y bs pl rows n bo arr tx log builder item /\memory y cell=memory en cell /\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(state_frame first)).
{ rewrite Entry,B0;split;[exact(ordered_replay_frame start en (state_frame en)eq_refl Own)|];split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en (state_frame en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en) Catalog). }
assert(Step:normal_frame builder_incorporation_call b Q account_scan_body).
{ intros x out r It Body Good Init.
pose proof Init as(_ & Gx & _ & Px & _ & _).
assert(Aw:forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw).
{ pose proof(captured_account_write_table b x tx (table_address item) Cb Tb SlotB It)as Saved.
intros aw Loc;unfold has_word in Loc,Saved;rewrite Saved in Loc;injection Loc as <-;exact(proj1 Px). }
pose proof(path_code _ _ Cb _ _ It)as Cx.
refine(checked_normal_frame_control account_scan_body x Q Cx (fun _=>false) account_scan_writer (account_scan_writer_calls _ x Q Cx _) ltac:(intros q X;discriminate X) account_scan_body ltac:(vm_compute;reflexivity) x out r(reached_root _ _) Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run (InitialReplay & Gu & Pu & Present & Cell & Current).
unfold listed_builder_call in Check;apply existsb_exists in Check as(name & Inside & Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame (state_frame u) u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u)) Current)
as(h & parts & records & zones & Dir & Snapshot & Iu & HeapFloor & FloorBound & Regions).
pose proof Regions as(BlockOwned & TxOwned & CellOwned & BufOwned & CodeOwned).
pose proof Gu as(h' & _ & _ & Ptr & AlignU & LimitU & _ & FitTx & BsU & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
assert(Change:ordered_live_replay_block start result /\exists top more rs zs,w2n h<=w2n top /\directory_growth h parts records zones more rs zs /\
catalog_directory result top directory more rs zs /\catalog_table_snapshot result top bs pl rows n bo arr tx log builder more rs zs /\
active_block_transaction_tables result bs pl rows n bo arr tx log builder /\
separated_builder_index result bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,pinned_word tx cell pins a ->memory result a=memory u a) /\retains_account_write u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup (function_body guestFn_get_code).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) Under))as Mu.
destruct(initialized_withdrawal_key_address input ctxt s0 k body _ u D Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' & Name & Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as <-.
split;[exact(active_code_replay start u result bs pl rows n bo arr tx log builder v Mu Gu Key KeyLow KeyEnd Run (ordered_replay_frame start (state_frame u)u eq_refl InitialReplay))|].
destruct(catalog_indexed_get_code u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly (proj1 CodeOwned)(proj2 CodeOwned)Run)
as(top & more & Grow & Progress & Final & Tables & GroupResult & Ix & Write).
pose proof(indexed_get_code_change input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(separated_builder_index_active u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_ & _ & Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+ lookup_merge_table_body Lookup (function_body guestFn_idx_start_account).
split;[exact(catalog_iteration_index_replay input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor (ordered_replay_frame start (state_frame u)u eq_refl InitialReplay))|].
destruct(owned_catalog_iteration_index_change input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib 0 b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge (N.le_0_l _) B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top & more & Grow & Progress & GroupResult & Ix & Final & Tables & Keep & Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+ assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[withdrawal_account_changes map List.In]in *;intuition congruence).
assert(Target:List.In(f,cmd)account_vector_targets).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup (function_body guestFn_add_balance_change)|lookup_merge_table_body Lookup (function_body guestFn_add_nonce_change)|
lookup_merge_table_body Lookup (function_body guestFn_add_code_change)|lookup_merge_table_body Lookup (function_body guestFn_bal_remove_change)];
cbn[account_vector_targets List.In];tauto. }
assert(Query:forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(account_scan_vector_query start x u f cmd key bs pl rows n bo arr tx log builder (proj1 M)
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) It) Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:table_address q=table_address item).
{ pose proof(proj1 Px)as SlotI;change(gas_cell x tx 16=Word(table_address item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(account_write_member_in_group x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q (in_or_app _ _ _ (or_intror Member))))as Qready.
pose proof(proj1(proj1 All item (in_or_app _ _ _ (or_intror InI))))as Iready.
pose proof(reusable_address_unique x h0 h0 q item (fresh_instance_is_reusable x h0 q Qready)
(fresh_instance_is_reusable x h0 item Iready) EqAddr)as ->.
exact(proj2 Present). }
split.
* refine(catalog_vector_replay_from_floor start en b u result bs pl rows n bo arr tx log builder h directory parts records zones floor f vs cmd ls rt v M (declaration_base _ _ _ D) ToMerge Names Lookup B Under Run Dir AlignU _ Snapshot Query BsU ltac:(lia) ltac:(lia) HeapFloor (ordered_replay_frame start (state_frame u)u eq_refl InitialReplay));lia.
* refine(catalog_indexed_vector_transfer start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M (declaration_base _ _ _ D) ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Query). }
destruct Change as(Replay & top & more & rs & zs & Grow & Progress & Final & Tables & GroupResult & Ix & Keep & Write).
split;[exact(ordered_replay_frame start result (state_frame result)eq_refl Replay)|];split;[exact GroupResult|split;[exact(pinned_sources_frame u result tx cell pins Pu (proj1(evaluate_invariants _ _ _ _ Run)) Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _ (or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result (state_frame result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+ exact(catalog_address_floor_after_growth h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+ split;[lia|].
exact(withdrawal_scan_regions_grow h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia) FitTx ltac:(lia) ltac:(lia) ltac:(lia) Regions). }
pose proof(normal_frame_loop builder_incorporation_call b Q outer_guard account_scan_body Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(ReplayM & Gm & Pins & _ & Value & _).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] & Eq & Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32 & Zero).
assert(Empty:withdrawal_empty_outer mid).
{ destruct Gm as(h & xs & ys & _ & _ & _ & _ & _ & _ & T & _);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0 (Exit Empty))as EqTail.
apply(ordered_replay_frame start z fin Last).
refine(active_withdrawal_merge_replay start tail z bs pl rows n bo arr tx log builder tab val M (reached_trans _ _ _ _ _ _ ToMerge E)
ltac:(change(active_block_transaction_tables(state_frame tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm)
ltac:(lia) ltac:(change(leaf_table_slot(state_frame tail)tx 32 tab);rewrite EqTail;exact Slot32)
ltac:(change(gas_cell(state_frame tail)tab 24=Word(n2w 0));rewrite EqTail;exact Zero) TailRun _).
apply(ordered_replay_frame start (state_frame mid)tail);[rewrite FrameId;exact EqTail|exact ReplayM].
Qed.
End Qz1fab.

Module Qz1fac.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qz8c3 Qz1f8f.
Import Qz8b8 Qzddf Qzde4 Qz1f90 Qz1f92 Qzcdb Qzdd9 Qz8d7 Qz1f93 Qz1c6 Qze1 Qz81 Qz7.
Local Abbreviation opt := (function_body guestFn_get_account_optional).
Import SourceSemantics.
Import Qze3 Qz23 Qz2ac Qz450 Qz1f94 Qz1f87 Qz1f95 Qz1e Qz5d5.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Theorem initialized_withdrawal_lookup_replay input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start withdraw entry ->reached withdraw entry opt s ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
96<=w2n key ->w2n key+20<=w2n bs ->has_word s(strlit "addr")key ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Root Opt Prior Saved G Low Fit Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Opt)as At.
apply(withdrawal_optional_replay start s t bs pl rows n bo arr tx log builder key rv (path_mapped _ _ _ _ M At)G Low Fit Arg);try assumption.
intros before last v Visit _ _ Ready End _.
destruct(withdrawal_nibble_bindings input ctxt s0 k entry _ before D Root (reached_trans _ _ _ _ _ _ Opt Visit))as(nib & Now & Initial).
exact(witness_read_keeps_replay input ctxt s0 k before last nib v D (reached_trans _ _ _ _ _ _ At Visit) Initial Now Prior Saved End Ready).
Qed.
End Qz1fac.

Module Qz1fad.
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

Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzab5 Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Import Qzad2.
Import Qz81 Qze1 Qz2ac Qz889 Qzbfc Qz15f2 Qz19fb Qz19f4 Qz19fc.
Theorem ordered_lookup_at_binding {F} root(start owner s t:state 64 F)ret:
mapped s ->reached root start(function_body guestFn_get_account)s ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
(forall args ls rt val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args ->
lookup_code(code s)(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,rt)) ->
reached root start(function_body guestFn_get_account_optional)(set_locals ls(dec_clock s)) ->
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
ordered_live_replay_block owner z) ->ordered_live_replay_block owner t.
Proof.
intros Map Site Run Optional.
rewrite get_account_shape in Site,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(args & pc & ls & rt & val & z & last & A & L & At & Get & Next & Tail & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)Fn L)as ->.
pose proof(Optional args ls rt val z A L At Get)as Z.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(ordered_replay_frame owner z b eq_refl Z)as B.
pose proof B as ((hp & ws & lo & hi & bs & storage & Hp & Hi & _) & _).
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
apply(ordered_replay_frame owner u t Exit).
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Call)| ->];[|exact B].
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Get Map).
destruct(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (tx_heap_env_sound(w2n hp)) empty_sender_call eq_refl b u None Mb (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (empty_sender_call,b)(proj1 Mb)eq_refl _ _ Call)as WS.
pose proof(run_keeps_key _ _ (proj1 block_pointer_after_init) (empty_sender_call,b)(proj1 Mb)eq_refl _ _ Call)as BS.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory b a)by(intros a Old;apply(empty_sender_call_frame b u hp Mb Hp Hi Call);lia).
apply(ordered_replay_layout_older owner b u hp Hp D WS BS W B).
exact(live_replay_block_older owner b u hp stop Hp H(proj1 Bounds)(proj2 Bounds) D Byte WS BS W(proj1 B)).
Qed.
End Qz1fad.

Module Qz1fae.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qz8c3 Qz1f8f.
Import Qz8b8 Qzddf Qzde4 Qz1f90 Qz1f92 Qzcdb Qzdd9 Qz8d7 Qz1f93 Qz1c6 Qze1 Qz81 Qz7.
Local Abbreviation opt := (function_body guestFn_get_account_optional).
Import SourceSemantics.
Import Qze3 Qz23 Qz2ac Qz450 Qz1f94 Qz1f87 Qz1f95 Qz1e Qz5d5.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Import Qz1fac Qz1fad.
Theorem initialized_withdrawal_get_account input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start withdraw entry ->reached withdraw entry(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
96<=w2n key ->w2n key+20<=w2n bs ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Root Visit Prior Saved Gr Lo Hi Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Visit))as Ms.
apply(ordered_lookup_at_binding withdraw entry start s t rv Ms Visit Run).
intros args ls rt val z A L At Get.
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Arg;rewrite Arg in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?en)=_=>exact(initialized_withdrawal_lookup_replay input ctxt s0 k entry en z bs pl rows n bo arr tx log builder key val D Root At Prior Saved Gr Lo Hi eq_refl Get(ordered_replay_frame start s en eq_refl Own))end.
Qed.
End Qz1fae.

Module Qz1faf.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qzd52 Qzdcd Qzd57 Qz1f95.
Theorem journal_prefix_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp next:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n log ->heap_ptr_at s hp ->heap_ptr_at t next ->w2n hp<=w2n next<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
journal_older_frame s t hp log ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros (h & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Log Hp Next Span D Byte W B Journal ((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & WsEnd & Ws & _ & Bg & Fit & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in Bg;injection Bg as <-. unfold heap_ptr_at in Ptr,Hp,Old,H;rewrite Hp in Ptr,Old,H;injection Ptr as <-;injection Old as <-;injection H as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
assert(OldMember:forall spec peer,List.In spec(block_rows++[account_index_table]) ->
leaf_table_slot s bs(record_offset spec)(table_address peer) ->reusable_instance_ready s hp peer ->List.In peer old).
{ intros spec peer I (_ & S) P;destruct(row_binding_member s bs _ _ spec Block I)as(before & p & after & E & ((_ & S') & _)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(seed_runtime_group s hp _ _ Group)as(Items & _).
assert(Eq:peer=p)by(apply(reusable_address_unique s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember account_index_table index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Away:forall row,List.In row old ->forall a,replay_row_word row a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros row In a (b & len & Seg & Cell) Contact.
destruct(proj1 Group row ltac:(apply in_or_app;now left))as(_ & Apart).
pose proof(Apart log journal_bytes b len ltac:(left;right;right;right;left;right;auto) Seg)as Dis.
unfold contained_word in Cell;unfold segment_apart in Dis;lia. }
apply(replay_layout_framed_rows start s t hp next ws lo hi bs storage index Next Span Layout Order Ix Link IdxSize D Byte W B).
intros a [Control|[S|I]].
- apply Journal;destruct Control as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply Journal;[exact(proj2(replay_row_bounds s hp storage a Ready S))|exact(Away _ StIn a S)].
- apply Journal;[exact(proj2(replay_row_bounds s hp index a (proj1 Link) I))|exact(Away _ IxIn a I)].
Qed.
End Qz1faf.

Module Qz1fb0.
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
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd7 Qzdd6 Qz8f.
Import Qzd64 Qz1192.
Import Qz1faf Qz1f8f Qz19fc Qz19fb Qzd60.
Theorem withdrawal_jset_replay {F}(start s t:state 64 F)bo arr idx w key val ret pl rows n builder:
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->
w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")(w_wr w) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros M State Passive Log Lo Bound T K V Run Own.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)(w_wr w) key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & count & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(active_withdrawal_journal_frame s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(WS:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BS:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(journal_prefix_replay start s en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder hp next Passive Log H Hn Span D B WS BS Write Own)as Pre.
pose proof In as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wr & _).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
pose proof Entry as(_ & _ & _ & _ & _ & _ & Room & _).
assert(Fit:w2n(w_bs w)+80<=dimword 64)by(pose proof(w2n_lt(w_ts w));lia).
apply(ordered_replay_frame start fin t Frame).
exact(tx_set_preserves_replay start en fin (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder spec(w_wr w)key val rv Entry Member(proj2 Wr)(path_mapped _ _ _ _ M Site)Te Ke Ve
ltac:(change(w2n key+20<=dimword 64);lia)(preblock_query_covered (w_bs w) pl rows n (w_log w) bo arr builder (w_ts w) key 20 ltac:(unfold sourceBase in Lo;lia) ltac:(lia) Fit)Call Pre).
Qed.
End Qz1fb0.

Module Qz1fb1.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qz8c3 Qz1f8f.
Import Qz67 Qzdd8 Qzdd7 Qzdd6 Qz4f5 Qz64 Qz906 Qzd6a Qz7 Qz1c6 Qz8c Qz16a.
Section Commit.
Context {F:Type}(P:state 64 F->Prop)(addr:word 64).
Hypothesis Data:data_stable P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdrawal_write_call TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Local Lemma frame s t:state_frame t=state_frame s ->P s ->P t.
Proof. intros E;apply(Data s t (f_equal (@memory _ _)E)(f_equal (@globals _ _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)). Qed.
Local Lemma set_call s t val e1 e2:mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ en fin rv eq_refl E)as(u & Call & End).
exact(frame u t(eq_trans Exit(direct_return_frame _ _ _ _ End))(Put en u (Var Local(strlit "addr"))(Var Local(strlit "a")) val Me(frame s en Entry W)K Va Call)).
Qed.
Local Lemma destroy_returns s t ret:mapped s ->P s ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A Run.
destruct(returning_sequence(withdraw_call(strlit "destroy_storage")[Var Local(strlit "addr")]) _ s t ret eq_refl Run)as(u & ClearRun & Rest).
destruct(withdraw_unary s u (strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_storage) addr (proj1 M)ltac:(vm_compute;reflexivity) A ClearRun)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(frame fin u Exit(Clear en fin v Me(frame s en Entry S)E))as U.
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ ClearRun);exact A).
destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)]) _ u t ret eq_refl Rest)as(z & SetIt & End).
apply(frame z t(direct_return_frame _ _ _ _ End));exact(set_call u z (n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (mapped_preserved _ _ _ _ ClearRun M)U Ku eq_refl SetIt).
Qed.
Theorem commit_from_journal_and_clear s t val ret:mapped s ->P s ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(set_call s u val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S A V Write)as U.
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
exact(frame fin z Exit(destroy_returns en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.

End Commit.
End Qz1fb1.

Module Qz1fb2.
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
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd7 Qzdd6 Qz8f.
Import Qzd64 Qz1192.
Import Qz1faf Qz1f8f Qz19fc Qz19fb Qzd60.
Import Qz1fb0 Qzdd5 Qz1f5e Qz1fb1 Qzdf1 Qzd6a Qz16a Qz54 Qz19f3.
Import Qz8b7.
Section CommitReplay.
Context {F:Type}(start:state 64 F) (pl rows n bo arr idx:word 64)(w:withdrawal_addresses)(builder:builder_region).
Local Definition group(s:state 64 F):=active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Local Definition P(s:state 64 F):=withdrawal_tables s bo arr idx w /\group s /\ordered_live_replay_block start s.
Local Lemma stable:data_stable P.
Proof.
intros s t Mem G D B (St & Gr & Live & O);split;[exact(withdrawal_tables_same bo arr idx w s t Mem G D B St)|split;[apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite Mem,G|exact D|exact B]|split]].
- apply(live_replay_block_transfer start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(slot_order_transfer s t);try now rewrite G.
+ intros bs off tab _ _ (Dom & Field);split;[now rewrite <-D|unfold gas_cell in *;now rewrite Mem in Field].
+ exact O.
Qed.
Local Lemma put s t e1 e2 key val:
w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->P s ->eval s e1=Some(ValWord key) ->eval s e2=Some(ValWord val) ->
evaluate(withdrawal_write_call TransactionWrite e1 e2,s)=(None,t) ->P t.
Proof.
intros Log Lo Hi M (St & Gr & Own) E1 E2 Run.
split;[exact(withdraw_write_return s t bo arr idx w TransactionWrite e1 e2 key val M St Lo Hi E1 E2 Run)|split;[exact(withdraw_write_active_return s t bo arr idx w TransactionWrite e1 e2 key val pl rows n builder M St Gr Lo Hi E1 E2 Run)|]].
pose proof St as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wr & _).
assert(Dst:eval s(writer_field TransactionWrite)=Some(ValWord(w_wr w)))by(eapply withdrawal_field_value;[exact Ts|exact Wr]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field TransactionWrite;e1;e2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,E1,E2 in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>let fin:=match goal with |- ordered_live_replay_block _ ?fin=>fin end in exact(ordered_replay_frame start z fin eq_refl (withdrawal_jset_replay start en z bo arr idx w key val rv pl rows n builder M
(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl St) Gr Log Lo Hi eq_refl eq_refl eq_refl Body (ordered_replay_frame start s en eq_refl Own)))end.
Qed.
Theorem full_withdrawal_commit_replay s t key val ret:
w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->withdrawal_tables s bo arr idx w ->group s ->ordered_live_replay_block start s ->
has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start t.
Proof.
intros Log Lo Hi M St Gr Own Arg V Run.
assert(Empty:forall u z rv,mapped u ->P u ->evaluate(function_body guestFn_destroy_storage,u)=(Some(panSem.Return rv),z) ->P z).
{ intros u z rv Mu H Eval;pose proof(destroy_storage_empty_frame u z rv Mu(withdrawal_tables_empty _ _ _ _ _ (proj1 H)) Eval)as Same;injection Same as Mem G.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(stable u z Mem G D B H). }
exact(proj2(proj2(commit_from_journal_and_clear P key stable (fun u z e1 e2 v=>put u z e1 e2 key v Log Lo Hi) Empty s t val ret M (conj St(conj Gr Own))Arg V Run))).
Qed.
End CommitReplay.
End Qz1fb2.

Module Qz1fb3.
Import Qze3.
Import Qz1f60 Qz8b7 Qz107e.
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
Import Qz109e Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10a4 Qz1f6b Qz1f62 Qz1f5c Qz1f5a Qz1192 Qzdce Qzd6f Qzd6e Qz5d5 Qz1e Qze1 Qz1c3 Qz23 Qz8f Qzdd6 Qzd4 Qz4a Qz8c Qzdcd Qzdd8 Qzdd7 Qz51 Qz906.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1fae Qz1f6c Qz1fb2 Qz19fc Qz19f4 Qz19fb.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Theorem full_withdrawal_credit_replay input ctxt s0 k out entry s t bo arr idx w addr rv pl rows count builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out withdraw entry ->reached withdraw entry credit_body s ->
let layout:=ActiveLayout pl rows count builder in
withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Out Parent Site layout Input Log Order Lo HiKey Akey U P Run Own.
pose proof(reached_trans _ _ _ _ _ _ Parent Site)as All.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo All)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold has_word in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin))in Rest.
pose proof(reached_trans _ _ _ _ _ _ Parent Next)as NextO.
clear Next;rename NextO into Next.

assert(Zs:(withdrawal_complete_tables_layout layout) z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout) input ctxt s0 k out _ z bo arr idx w addr 0 ret D Out (reached_trans _ _ _ _ _ _ Parent Enter) ((complete_tables_at_frame_layout layout) s _ _ _ _ _ eq_refl Input) Order Lo HiKey eq_refl U P Look).
apply N.le_0_l. }
lazymatch type of Look with evaluate(_,?en)=_=>pose proof(initialized_withdrawal_get_account input ctxt s0 k entry en z (w_bs w)pl rows count bo arr(w_ts w)(w_log w)builder addr ret D (reached_trans _ _ _ _ _ _ Out Parent) Enter U P (proj2 Input) ltac:(unfold sourceBase in Lo;lia) ltac:(lia) eq_refl Look (ordered_replay_frame start s en eq_refl Own))as Rz end.
pose proof((complete_tables_at_frame_layout layout) z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp & block_arrays & read_arrays & write_arrays & H & Al & Hi & _).
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached output_init out after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached output_init out commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:fresh_allocation_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:(withdrawal_complete_tables_layout layout) mid bo arr idx w).
{ destruct Fm as(G & Old);apply(complete_tables_across_journal_layout layout b mid bo arr idx w hp(heap_next hp(n2w 56)) State H).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- exact Logic.I. }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid n (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
assert(Rb:ordered_live_replay_block start b)by exact(ordered_replay_frame start z b eq_refl Rz).
destruct Fm as(Gl & Older);assert(Hn:heap_ptr_at mid(heap_next hp(n2w 56)))by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals b)(strlit "ws"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Bs0:FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Rmid:ordered_live_replay_block start mid).
{ apply(ordered_replay_layout_older start b mid hp H Dom Ws Bs0 Older Rb).
exact(live_replay_block_older start b mid hp _ H Hn ltac:(lia)(proj2 Range) Dom Byte Ws Bs0 Older(proj1 Rb)). }
pose proof((complete_tables_at_frame_layout layout) mid en bo arr idx w Entry Sm)as Sen.
apply(ordered_replay_frame start f t(eq_trans End(eq_trans Finish(eq_trans(direct_return_frame _ _ _ _ R)Exit)))).
exact(full_withdrawal_commit_replay start pl rows count bo arr idx w builder en f addr hp v Log Lo HiKey Me(proj1 Sen)(proj2 Sen)(ordered_replay_frame start mid en Entry Rmid)K Val Ev).
Qed.
End Qz1fb3.

Module Qz1fb4.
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
Import Qz109e Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10a4 Qz1f6b Qz1f62 Qz1f5c Qz1f5a Qz1192 Qzdce Qzd6f Qzd6e Qz5d5 Qz1e Qze1 Qz1c3 Qz23 Qz8f Qzdd6 Qzd4 Qz4a Qz8c Qzdcd Qzdd8 Qzdd7 Qz51 Qz906.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1f6c Qz1f6d Qz10a7 Qz41 Qz337 Qz1c Qz26 Qze0 Qz82b Qz5f3.
Import Qze3.
Local Lemma credit_call_clock {F} f args (s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Import Qz1fb3 Qz19fc Qz19fb Qz1f6e.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Theorem withdrawal_row_credit_replay input ctxt s0 k out entry s t bo arr idx w rows j count pl envrows n builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out withdraw entry ->reached withdraw entry withdraw_credit_call s ->
let layout:=ActiveLayout pl envrows n builder in
withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
evaluate(withdraw_credit_call,s)=(None,t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Out Parent Site layout State Log Order Lo Size Active Row U P Run Own.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Code _ _(reached_trans _ _ _ _ _ _ Out (reached_trans _ _ _ _ _ _ Parent Site)))).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(increment_eval s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached withdraw entry credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
lazymatch goal with |- ordered_live_replay_block _ ?fin=>apply(ordered_replay_frame start z fin eq_refl) end.
exact(full_withdrawal_credit_replay input ctxt s0 k out entry en z bo arr idx w addr v pl envrows n builder D Out Parent Path
((complete_tables_at_frame_layout layout) s en bo arr idx w eq_refl State)Log Order Begin End eq_refl U P Body(ordered_replay_frame start s en eq_refl Own)).
Qed.
End Qz1fb4.

Module Qz1fb5.
Import Qze3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz144f Qz1450 Qzcb8 Qz1e Qz5 Qz3 Qz81 Qze1 Qz31e Qz1010 Qz2ac Qz18 Qz8ad Qz6f8 Qz5d5 Qz5f7 Qz385 Qz3ab Qz378 Qz159 Qz3ad Qz3ac Qz5bf Qz318 Qz64f Qz54 Qz44f Qz8c7 Qz173 Qz450 Qz23 Qz330 Qz459 Qz454 Qz63 Qz4f Qz600.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19f4 Qz19f3 Qz17c Qz889 Qzcd8 Qz6ad Qz385 Qz1451.
Local Abbreviation decode:=(function_body guestFn_decode_transaction).
Import Qz19f5 Qz19f8 Qz192f Qz150a Qz19f6 Qz19f7 Qz1454 Qz19ed Qz7ab.
Import Qz19f9 Qz19fd Qz19fb Qz19fc Qz2ef.
Local Abbreviation fresh:=(function_body guestFn_state_fresh_tx).
Import Qz64e Qz19fa Qz1.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Definition withdrawal_balance_calls f := bool_decide(f=strlit "create_ether" \/ f=strlit "incorporate_tx_into_block").
Local Definition allowed f := bool_decide(f=strlit "state_fresh_tx") || returning_frame_reader 8 f || withdrawal_balance_calls f.
Local Definition journal (p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.



Lemma journal_ordered_layout {F}(start s t:state 64 F)e r:
evaluate(Assign Global(strlit "journal_n")e,s)=(r,t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros E Own;destruct Own as [Live Order];pose proof Live as (hp & ws & lo & hi & bs & storage & Ptr & Bound & _).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as <- <-;try exact(conj Live Order).
lazymatch goal with |- ordered_live_replay_block _ ?fin =>
apply(ordered_replay_layout_older start s fin hp Ptr eq_refl);try reflexivity;try exact(conj Live Order);
apply(live_replay_block_older start s fin hp hp Ptr);try reflexivity;try exact Bound;try exact Live end.
all: try (unfold heap_ptr_at in *;cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all: try (cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all: try (intros;reflexivity).
all: match goal with |- ?G => idtac G end.
Qed.
End Qz1fb5.

Module Qz1fb6.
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
Import Qz109e Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10a4 Qz1f6b Qz1f62 Qz1f5c Qz1f5a Qz1192 Qzdce Qzd6f Qzd6e Qz5d5 Qz1e Qze1 Qz1c3 Qz23 Qz8f Qzdd6 Qzd4 Qz4a Qz8c Qzdcd Qzdd8 Qzdd7 Qz51 Qz906.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1f6c Qz1f6d Qz10a7 Qz41 Qz337 Qz1c Qz26 Qze0 Qz82b Qz5f3.
Import Qze3.
Import Qz1f6e Qz1fb4 Qz1fb5 Qz19fb Qz19f3 Qz19fc.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Theorem withdrawal_iteration_replay input ctxt s0 k out entry s t bo arr idx w rows j n pl envrows count builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out withdraw entry ->reached withdraw entry withdrawal_iteration s ->
let layout:=ActiveLayout pl envrows count builder in
(withdrawal_complete_tables_layout layout) s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
evaluate(withdrawal_iteration,s)=(None,t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Out Parent Site layout W Log Order Lo Span Live Rows Iw U P Run Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(indexed_eval s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?entry_state)=_=>set(b:=entry_state)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out (reached_trans _ _ _ _ _ _ Parent A2)))).
destruct(normal_arithmetic_bind _ _ _ _ _ _ (strlit "u256_mul") _ _ (proj1 Mb) ltac:(vm_compute;reflexivity) A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(seq_done _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:has_word en(strlit "w")(indexed_word rows(n2w j)44)).
{ unfold has_word;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout) en bo arr idx w)by(exact((complete_tables_same_layout layout) bo arr idx w b en Mem G Dom Byte ((complete_tables_at_frame_layout layout) s b _ _ _ _ eq_refl W))).
assert(At:reached withdraw entry withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(E:ordered_live_replay_block start en).
{ destruct(ordered_replay_frame start s b eq_refl Own)as(Lb & Ob);split.
- apply(live_replay_block_transfer start b en Mem Dom Byte);[intros;now rewrite G|exact Lb].
- apply(slot_order_transfer b en);try now rewrite G.
+ intros bs off tab _ _ (H & V);split;[now rewrite <-Dom|unfold gas_cell in *;now rewrite Mem in V].
+ exact Ob. }
pose proof(withdrawal_row_credit_replay input ctxt s0 k out entry en mid bo arr idx w rows j n pl envrows count builder D Out Parent At We Log Order Lo Span Live R U P Credit E)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(journal_ordered_layout start mid after _ _ Clear Mid)as Cl.
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
eapply (ordered_replay_frame start z);[reflexivity|]. exact(ordered_replay_frame start last _ Exit(ordered_replay_frame start after last F Cl)).
Qed.
End Qz1fb6.

Module Qz1fb7.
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
Import Qz109e Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10a4 Qz1f6b Qz1f62 Qz1f5c Qz1f5a Qz1192 Qzdce Qzd6f Qzd6e Qz5d5 Qz1e Qze1 Qz1c3 Qz23 Qz8f Qzdd6 Qzd4 Qz4a Qz8c Qzdcd Qzdd8 Qzdd7 Qz51 Qz906.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1f6c Qz1f6d Qz10a7 Qz41 Qz337 Qz1c Qz26 Qze0 Qz82b Qz5f3.
Import Qze3.
Import Qz1f6e Qz1fb6 Qz19fc Qz19fb.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Theorem withdrawal_loop_replay input ctxt s0 k out entry bo arr idx w rows n pl envrows count builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out withdraw entry ->let layout:=ActiveLayout pl envrows count builder in
w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
forall s t j,reached withdraw entry (While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Out Parent layout Log Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j Site W Rows Iw Nw Bound Run Own;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;exact Own].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(payload_guard_bound s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(byte_flow_sound withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout layout input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n 0 D Out (reached_trans _ _ _ _ _ _ Parent Here) ((complete_tables_at_frame_layout layout) s _ _ _ _ _ eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
pose proof(withdrawal_iteration_replay input ctxt s0 k out entry (dec_clock s) mid bo arr idx w rows j n pl envrows count builder D Out Parent Here ((complete_tables_at_frame_layout layout) s _ _ _ _ _ eq_refl W) Log Order Lo Size Live Rows Iw U P Body (ordered_replay_frame start s (dec_clock s) eq_refl Own))as Kept.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(nested_stride_sound(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH (clock mid)L mid eq_refl t (j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia) Run Kept).
Qed.
End Qz1fb7.

Module Qz1fb8.
Import Base.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz1e Qz3 Qz81 Qzd6e Qz10d6 Qz10d4.
Open Scope N_scope.

Theorem initialized_withdrawal_log_after_block input ctxt s0 k entry p s bo arr idx w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_withdrawals)entry ->
reached (function_body guestFn_process_withdrawals)entry p s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w).
Proof.
intros D start Root Site Tables.
destruct(withdrawal_key_at_merge s bo arr idx w Tables
(initialized_withdrawal_key_address input ctxt s0 k entry p s D Root Site))as(Key & Above & _).
rewrite <-Key in Above.
destruct Tables as(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ahead & _);lia.
Qed.
End Qz1fb8.

Module Qz1fb9.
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
Import Qz44f Qz8e9.
Import Qz8de Qz385 Qz63 Qz2ef Qz6ad Qz17c Qz31b Qz5d5 Qz5f7 Qz318 Qz459 Qz454 Qz330.
Import Qzbfd.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import words.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz189 Qz640 Qz63e Qz5ad.
Import Qza9f.
Import Qz8de Qzcd9 Qzcdd Qz8d8 Qz8d6 Qz17c.
Import Qzcd8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8f3 Qz44f.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s /\be t=be s /\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:
block_prefix_frame s t hp ->w2n limit<=w2n hp ->sponge_block_table s limit ->sponge_block_table t limit.
Proof.
intros(G & Dom & End & Mem) Fit L;apply(sponge_block_table_frame s t limit limit L (N.le_refl _) G Dom).
intros a Low High;apply Mem;[assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|lia].
Qed.
Import Qz19fd Qz19fc Qz19fb.
Theorem reached_fresh_call_ordered_layout {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros M B Site U P Run Own;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena fresh_tx_site start s Qz8c7.fresh_tx_call 0 (proj1 fresh_call_visible) fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & Look & Exec & _ & ->).
change(Some []=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>lazymatch goal with |- ordered_live_replay_block _ ?fin =>
exact(ordered_replay_frame start z fin eq_refl (fresh_ordered_layout start en z v Ms Arenas Exec (ordered_replay_frame start s en eq_refl Own)))end end.
Qed.
End Qz1fb9.

Module Qz1fba.
Import Qz10d4 Qz10d6.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Import Qz102d.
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
Import Qzdda Qz1098 Qz1099 Qz1c3 Qz23.
Local Opaque guestAst guest_table.
Import Qz109a Qz109b Qzab5 Qzbfc.
Import Qzdd0 Qz95a Qz156 Qz150 Qz40 Qz1c6 Qz16a Qz86 Qzfd Qz679.

Import Qz1c6 Qz156 Qz4f.
Import Qz109e Qz906 Qzbfc Qz54 Qz4f5 Qzdd1 Qzd50 Qz109c Qz10a1 Qz67 Qz81 Qz3b8 Qzd1f.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz10a2 Qz10a3 Qz10a5 Qz51.
Import Qz890 Qz10a6 Qz41 Qz82b Qz8c Qze0.
Import alist.
Import Qz10a7 Qz10a8 Qz337 Qz1c Qz26.
Import Qz10a9.
Import Qz5f3 Qz4d Qz10aa Qzdc9 Qzce0 Qz8de.
Import Qzd41.
Import Qz10bb Qz1f6f Qzd1d.
Import Qz1f70 Qz1f6e Qz1038 Qz1f62.
Import Qz10d7 Qz1051 Qz1f5c Qzd64 Qzd5d.

Import Qz10e9 Qz10e3 Qz8b7.

Import Qz13a2 Qz1390 Qz1f74 Qz1f66 Qz118b Qz111f Qz116d Qz1180 Qz1157 Qz103a Qzd44 Qz8f2.
Import Qz1fab Qz1fb7 Qz1fb8 Qz1fb9 Qz19fc Qz19fb Qz1f87 Qze2f Qz927.
Theorem withdrawal_body_catalog_replay input ctxt s0 k out s t bo arr idx pl rows n bs rv cell hp directory parts records zones keybuf floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_process_withdrawals)s ->
journal_output_state s bo arr idx ->withdrawal_inputs s pl rows n bs ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
evaluate(function_body guestFn_process_withdrawals,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord cell) ->
indexed_block_tables s bs pl rows n bo arr ->
catalog_directory s hp directory parts records zones ->block_catalog_views s hp bs parts records zones ->
catalog_address_floor directory records zones floor ->w2n arr+128<=floor<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
catalog_protected_region parts records zones bs 80 ->
catalog_protected_region parts records zones cell 8 ->
catalog_protected_region parts records zones keybuf 64 ->
catalog_protected_region parts records zones (block_key_address bs)52 ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Out Site O (Pl & Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) U P Run Wcell
InputIndex Dir Views HeapFloor FloorRange BufName SkEnd BRegion CellRegion BufRegion SkRegion Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(returning_sequence Qz8c7.fresh_tx_call _ s t rv eq_refl Run)as(mid & New & Rest).
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|apply seq_left_run]).
pose proof Own as((oldhp & ws & lo & hi & base0 & storage & Old & Layout) & Ord).
pose proof Layout as(_ & _ & Above & BefWs & _ & Ws & Registry & Base0 & _ & _ & Storage & _).
rewrite Wcell in Ws;injection Ws as <-. rewrite Bs in Base0;injection Base0 as <-.
destruct(Ord _ _ _ Wcell Bs Storage)as(CellEnd & _).
assert(Front:w2n sponge_frontier<=w2n cell)by lia.
pose proof(reached_fresh_call_ordered_layout start s mid M Base Fresh U P New Own)as NewReplay.
destruct(fresh_passive_withdrawal_state start s mid 0 bo arr idx M Base Fresh U P (N.le_0_l _) New O)as(w & suffix & stop & W & Passive).
destruct(fresh_call_block_frame start s mid 0 M Base Fresh U P (N.le_0_l _) New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & Sk & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
assert(Field:forall off,off<=56 ->gas_cell mid pl off=gas_cell s pl off).
{ intros off Bound;unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:has_word mid(strlit "pl")pl)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ New);exact Pl).
assert(At:reached (function_body guestFn_process_withdrawals) s (match function_body guestFn_process_withdrawals with Seq _ q=>q|_=>Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt & z & ReadN & A1 & E1 & ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm (eq_trans(Field 56 ltac:(lia))Nslot) ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr & y & ReadP & A2 & E2 & ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply bind_other;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot) ReadP)as -> end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i & x & [= <-] & A3 & E3 & ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(byte_flow_sound (While withdrawal_guard withdrawal_iteration) eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.

assert(BodyLoop:reached (function_body guestFn_process_withdrawals)s (While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(tables_at_frame mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:has_word b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply bind_same|apply bind_other;[discriminate|]]).
assert(Rw:has_word b(strlit "wd")rows)by(unfold b;apply bind_other;[discriminate|apply bind_same]).
assert(We:withdrawal_complete_tables suffix stop en bo arr idx w).
{ apply(withdrawal_loop_complete suffix stop input ctxt s0 k out bo arr idx w rows (w2n n) 0 D Out (withdrawal_block_before_output input ctxt s0 k out _ b bo arr idx w D Out Here Wb) Rlow ltac:(rewrite Eq in Rend;exact Rend) Nlim U P b en 0 Here (conj Wb Passive) Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop).
apply N.le_0_l. }
destruct(returning_sequence withdrawal_merge _ en x rv eq_refl Tail)as(fin & Merge & Done).
assert(Before:w2n cell+8<=w2n(w_bs w))by(now rewrite <-Eq).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(withdrawal_block_before_output input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(WordBefore:w2n cell+8<=w2n bs)by(rewrite Eq;exact Before).
destruct(fresh_call_catalog_indexed_tables start s mid 0 bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P (N.le_0_l _) New Src Bs InputIndex Dir Views HeapFloor (proj2 FloorRange) BufName WordBefore SkEnd BRegion CellRegion BufRegion SkRegion)
as(tx & log & Start & J0 & Align & ArrB & Fit & Group & Catalog).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof W as(h0 & aa & dd & ee & _ & _ & _ & _ & Jw & _ & _ & Tw & _).
rewrite Tw in Ts0;injection Ts0 as <-.
destruct journal_globals_fixed as[(_ & Fixed) _].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(run_keeps_key _ _ Fixed (_,s)(path_code _ _ (proj1 M) _ _ Fresh)(eq_refl:keeps_key(strlit "journal") after_init_name Qz8c7.fresh_tx_call=true) _ _ New);exact J0).
rewrite Jw in J1;injection J1 as <-.
rewrite Eq in Group,Catalog,SkEnd.
assert(MidIndex:active_builder_index mid (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top & more & rs & zs & _ & _ & I & _).
exact(separated_builder_index_active mid (w_bs w) pl rows n bo arr (w_ts w) (w_log w) (BuilderKeyBuffer keybuf) keybuf more rs zs I). }
assert(Initial:withdrawal_complete_catalog b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(catalog_commit_at_frame bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LogEnd & OutEnd & ArrBeforeTx & _).
assert(Complete:withdrawal_complete_catalog en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(withdrawal_loop_catalog bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia) Before Fit ltac:(lia) ltac:(lia)
input ctxt s0 k out rows (w2n n) 0 D Out Order Rlow ltac:(now rewrite <-Eq) Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop (N.le_0_l _)). }
assert(MergeSite:reached(function_body guestFn_process_withdrawals)s withdrawal_merge en)
by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(MergeKey:FLOOKUP(globals en)builder_key=Some(ValWord keybuf))
by(rewrite(withdrawal_reached_builder_key s en _ (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Out Site)) MergeSite);exact BufName).
pose proof(proj2 We)as(_ & _ & _ & Source & _).
destruct(withdrawal_code_read_pins en w suffix stop Source)as(pins & Offsets & Pin).
destruct(withdrawal_nibble_bindings input ctxt s0 k s _ en D (reached_trans _ _ _ _ _ _ Out Site) MergeSite)as(nib & Nib & Nib0).
pose proof Registry as(_ & _ & _ & Nibble & _);specialize(Nibble nib Nib0).
pose proof(initialized_withdrawal_log_after_block input ctxt s0 k s _ b bo arr idx w D (reached_trans _ _ _ _ _ _ Out Site) BodyLoop Wb)as LogBound.
assert(Replay:ordered_live_replay_block start en).
{ refine(withdrawal_loop_replay input ctxt s0 k out s bo arr idx w rows (w2n n) pl rows n (BuilderKeyBuffer keybuf) D Out Site LogBound Order Rlow _ Nlim U P b en 0 BodyLoop (conj Wb Group) Rw _ Nw (N.le_0_l _) Loop (ordered_replay_frame start mid b eq_refl NewReplay)).
- now rewrite <-Eq.
- unfold b;apply bind_same. }
assert(KeyLower:w2n(w_bs w)+80<=w2n(block_key_address(w_bs w))).
{ destruct(withdrawal_key_at_merge en bo arr idx w (proj1 We) (initialized_withdrawal_key_address input ctxt s0 k s _ en D (reached_trans _ _ _ _ _ _ Out Site) MergeSite))as(_ & K & _);exact K. }
pose proof(catalog_account_scan_replay input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nib directory floor
D (reached_trans _ _ _ _ _ _ Out Site) MergeSite (proj1 We) MergeKey ArrB Align Fit Front Before Nib ltac:(lia) Offsets U P Merge
(proj1(proj2(proj1 Complete))) Pin (proj2 Complete) ltac:(lia) ltac:(lia) ltac:(lia) Replay)as After.
eapply (ordered_replay_frame start x);[reflexivity|].
exact(ordered_replay_frame start fin x (direct_return_frame _ _ _ _ Done) After).
Qed.
End Qz1fba.

Module Qz1fbb.
Import Qze3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz144f Qz1450 Qzcb8 Qz1e Qz5 Qz3 Qz81 Qze1 Qz31e Qz1010 Qz2ac Qz18 Qz8ad Qz6f8 Qz5d5 Qz5f7 Qz385 Qz3ab Qz378 Qz159 Qz3ad Qz3ac Qz5bf Qz318 Qz64f Qz54 Qz44f Qz8c7 Qz173 Qz450 Qz23 Qz330 Qz459 Qz454 Qz63 Qz4f Qz600.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19f4 Qz19f3 Qz17c Qz889 Qzcd8 Qz6ad Qz385 Qz1451.
Local Abbreviation decode:=(function_body guestFn_decode_transaction).
Import Qz19f5 Qz19f8 Qz192f Qz150a Qz19f6 Qz19f7 Qz1454 Qz19ed Qz7ab.
Import Qz19f9 Qz19fd Qz19fb Qz19fc Qz2ef.
Local Abbreviation fresh:=(function_body guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(function_body guestFn_track_ancestor_access).
Import Qz1 Qz32a Qz3b7 Qzd1d Qzdd1 Qz54.
Import extra.
Import finite_map.
Example withdrawal_unique_call:
guest_sites (Qz3b7.invokes_name(strlit "process_withdrawals"))Qz1e.entry_call=[withdrawal_stmt].
Proof. vm_compute;reflexivity. Qed.
Theorem reached_withdrawal_call {F}(start caller:state 64 F)site args body ls rt pl:
code start=guest_table ->reached Qz1e.entry_call start site caller ->
calls_here site(strlit "process_withdrawals")args ->entry_call caller(strlit "process_withdrawals")args body ls rt ->
has_word caller(strlit "pl")pl ->
site=withdrawal_stmt /\args=[Var Local(strlit "pl")] /\body=function_body guestFn_process_withdrawals /\
has_word(set_locals ls(dec_clock caller))(strlit "pl")pl.
Proof.
intros C At Here Enter Pl.
assert(Hit:Qz3b7.invokes_name(strlit "process_withdrawals")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as(-> & ->);reflexivity. }
pose proof(reached_selected _ _ _ _ _ C At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]].
change(strlit "process_withdrawals"=strlit "process_withdrawals" /\[Var Local(strlit "pl")]=args)in Here.
destruct Here as(_ & <-). destruct Enter as(vs & Args & Found & Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Pl;rewrite Pl in Args;injection Args as <-.
rewrite(path_code _ _ C _ _ At)in Found.
assert(Fn:FLOOKUP guest_table(strlit "process_withdrawals")=Some([(strlit "pl",One)],(function_body guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Found)as(m & E & Arg & ->);injection E as <-.
exact(conj eq_refl(conj eq_refl(conj eq_refl Arg))).
Qed.
End Qz1fbb.

Module Qz1fbc.
Import Qz150a.
Import Qz1390 Qz10e3 Qz111f Qz1180 Qz116d Qz8f2 Qzd52 Qz1144 Qz1391 Qz8de Qz159 Qz378.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz5d5 Qz8b8 Qz890 Qz8f Qz450 Qzd1d Qz1c3 Qze3 Qz23 Qz2ac Qz54.
Import Qz102d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz10bb Qzd41 Qzd6e Qzd57 Qz6fe.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import Qz1255 Qz160f.
Import Qz1610 Qz1fba Qz19fc Qz19fb.
Import Qz1fbb Qz19fe Qz1454 Qzcb8 Qz31e Qz1010.
Definition remaining_after_withdrawals f:=other_ordered_block_call f && negb(bool_decide(f=strlit "process_withdrawals")).
Theorem catalog_closes_withdrawal_writer input ctxt s0 k b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
reached Qz1e.entry_call start beacon_call_site b ->
(forall s ws,lreach beacon_call_site b withdrawal_stmt s ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
ordered_live_replay_block start s ->withdrawal_entry_catalog s ws) ->
lexical_frame_calls beacon_call_site b (ordered_live_replay_block start)remaining_after_withdrawals ->
lexical_frame_calls beacon_call_site b (ordered_live_replay_block start)other_ordered_block_call.
Proof.
intros D start U P Outer Supply Other site caller f args body ls rt Here Calls Mark Enter z v Body Own.
destruct(classical_dec(f=strlit "process_withdrawals"))as[->|Diff].
2:{ refine(Other site caller f args body ls rt Here Calls _ Enter z v Body Own);unfold remaining_after_withdrawals;rewrite Mark;destruct(bool_decide(f=strlit "process_withdrawals"))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Here))as At.
assert(Is:site=withdrawal_stmt).
{ assert(Hit:Qz3b7.invokes_name(strlit "process_withdrawals")site=true)
by(destruct site;cbn[calls_here]in Calls;try contradiction;destruct Calls as(-> & ->);reflexivity).
pose proof(Qz32a.reached_selected _ _ _ _ _ (proj1 M) At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]];reflexivity. }
subst site;pose proof(ordered_replay_frame start(state_frame caller)caller eq_refl Own)as Pre.
pose proof Pre as((upper & cell & lo & hi & base & row & Old & Layout) & _).
pose proof Layout as(_ & _ & _ & _ & _ & Ws & _).
destruct(Supply caller cell Here Ws Pre)as(bo & arr & idx & pl & rows & n & bs & Journal & (Pl & Fields) & Index &
hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
destruct(reached_withdrawal_call start caller withdrawal_stmt args body ls rt pl (proj1 M) At Calls Enter Pl)as(_ & Args & -> & Arg).
destruct(observed_block_allocation withdrawal_call_site withdrawal_stmt start caller 0 withdrawal_after_block_record M (declaration_base _ _ _ D) U P At (N.le_0_l _))as(b0 & out & _ & Out & _ & CallSite).
set(en:=set_locals ls(dec_clock caller)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ CallSite Calls Enter)as Visit.
assert(Input:Qzd41.withdrawal_inputs en pl rows n bs)by(split;[exact Arg|exact Fields]).
assert(Same:state_frame en=state_frame caller)by(reflexivity).
pose proof(catalog_directory_same_frame caller en hp directory parts records zones Same Dir)as E.
assert(Older:older_words caller en hp)by(unfold older_words;intros a _ _;reflexivity).
assert(Header:88<=w2n bs /\w2n bs+80<=w2n hp).
{ pose proof Fields as(_ & PlBase & PlEnd & _).
pose proof(proj1 Block)as(base1 & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir))) base1 len R)as(_ & _ & Top).
lia. }
pose proof(older_block_catalog_views caller en hp hp bs (N.le_refl _) eq_refl eq_refl Older Header eq_refl
pl rows n bo arr parts records zones (proj1 Dir) Index Views)as V.
pose proof(older_indexed_block_tables caller en hp hp bs (N.le_refl _) eq_refl eq_refl Older Header eq_refl
pl rows n bo arr (proj1 Dir) (proj1 E) eq_refl eq_refl Index)as I.
apply(ordered_replay_frame start z(state_frame z)eq_refl).
exact(withdrawal_body_catalog_replay input ctxt s0 k out en z bo arr idx pl rows n bs v cell hp directory parts records zones keybuf floor
D Out Visit Journal Input U P Body Ws I E V Address Floor Buf KeyEnd Block Cell Buffer KeyReg
(ordered_replay_frame start caller en Same Pre)).
Qed.
End Qz1fbc.

Module Qz1fbd.
Import Qze3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz5 Qz3 Qz81 Qze1 Qz1010 Qz18 Qz54 Qzcb8 Qzd1d Qzcc3 Qzcc1 Qzcc2 Qz1011 Qz101e Qz2e9 Qz679 Qze3 Qz55 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation withdraw_name := (strlit "process_withdrawals").
Local Abbreviation sys_name := (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody := (function_body guestFn_process_unchecked_system_transaction).
Lemma seq_before_withdrawal_call {F}(s caller:state 64 F)a q:
allcalls withdraw_name a=[] ->lreach(Seq a q)s withdrawal_stmt caller ->
exists mid,evaluate(a,s)=(None,mid) /\lreach q mid withdrawal_stmt caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad & _)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(allcalls_reach withdraw_name a s withdrawal_stmt caller [Var Local(strlit "pl")] Left (conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.

Definition returned_system_call {F} root(start s t:state 64 F):=
exists en z v,reached root start sysbody en /\state_frame en=state_frame s /\
evaluate(sysbody,en)=(Some(panSem.Return v),z) /\state_frame t=state_frame z.
Lemma withdrawal_system_prefix {F} root(start s caller:state 64 F) args tail:
let site:=Seq(panLang.Call(Some(None,None))sys_name args)tail in
code start=guest_table ->reached root start site s ->lreach site s withdrawal_stmt caller ->
exists t,evaluate(panLang.Call(Some(None,None))sys_name args,s)=(None,t) /\returned_system_call root start s t /\ locals t=locals s /\reached root start tail t /\lreach tail t withdrawal_stmt caller.
Proof.
intros site C At Path.
destruct(seq_before_withdrawal_call s caller (panLang.Call(Some(None,None))sys_name args) tail eq_refl Path)as(t & Run & Rest).
destruct(returning_local_call s t None sys_name args Run)as(body & ls & rt & v & z & Enter & Eval & Exit & Loc).
assert(Fn:FLOOKUP guest_table sys_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Found)as ->.
exists t;split;[exact Run|split].
- exists(set_locals ls(dec_clock s)),z,v;split;[|exact(conj eq_refl(conj Eval Exit))].
eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|apply called_run with(rt:=rt);exact Enter].
- split;[exact Loc|split;[eapply reached_child;[exact At|apply seq_right_run;exact Run]|exact Rest]].
Qed.
End Qz1fbd.

Module Qz1fbe.
Import Qze3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz5 Qz3 Qz81 Qze1 Qz1010 Qz18 Qz54 Qzcb8 Qzd1d Qzcc3 Qzcc1 Qzcc2 Qz1011 Qz101e Qz2e9 Qz679 Qze3 Qz55 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation withdraw_name := (strlit "process_withdrawals").
Local Abbreviation sys_name := (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody := (function_body guestFn_process_unchecked_system_transaction).
Import Qzc14 Qz56 Qz1fbd Qz7.
Theorem beacon_path_before_withdrawals {F}(start b caller:state 64 F):
mapped start ->reached Qz1e.entry_call start beacon_call_site b ->
lreach beacon_call_site b withdrawal_stmt caller ->
exists a h v,evaluate(beacon_call,b)=(None,a) /\returned_system_call Qz1e.entry_call start b a /\locals a=locals b /\
reached Qz1e.entry_call start after_beacon a /\
reached Qz1e.entry_call start history_call_site h /\
memory h=memory a /\globals h=globals a /\memaddrs h=memaddrs a /\be h=be a /\
FLOOKUP(locals h)(strlit "pl")=FLOOKUP(locals a)(strlit "pl") /\
evaluate(history_call,h)=(None,v) /\returned_system_call Qz1e.entry_call start h v /\locals v=locals h /\
reached Qz1e.entry_call start after_history v /\lreach after_history v withdrawal_stmt caller.
Proof.
intros M Outer Path.
destruct(withdrawal_system_prefix Qz1e.entry_call start b caller beacon_args after_beacon (proj1 M) Outer Path)
as(a & Beacon & First & L & At & Rest).
destruct history_prefix_shape as(Shape & _ & Pure);rewrite Shape in Rest.
destruct(lreach_first _ _ _ _ Rest)as[(Bad & _)|(q & m & Edge & R)];[discriminate Bad|].
inversion Edge;subst.
lazymatch type of R with lreach _ ?st _ _=>set(u:=st)in * end.
destruct(seq_before_withdrawal_call u caller choose_history_hash history_call_site eq_refl R)as(h & Hash & Later).
assert(Cs:code u=guest_table)by exact(path_code _ _ (proj1 M) _ _ At).
destruct(evaluate_invariants _ _ _ _ Hash)as(D & _ & Byte & _).
pose proof(read_only_sound _ (@no_reads_sound F) _ Pure u h None Cs Hash)as MG.
assert(HAt:reached Qz1e.entry_call start history_call_site h).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite Shape;apply lchild_child;exact Edge]|apply seq_right_run;exact Hash]. }
destruct(withdrawal_system_prefix Qz1e.entry_call start h caller history_args after_history (proj1 M) HAt Later)
as(v & History & Second & Lv & Last & Visit).
exists a,h,v;split;[exact Beacon|];refine(conj First(conj L(conj At(conj HAt(conj(f_equal fst MG)(conj(f_equal snd MG)(conj D(conj Byte(conj _ (conj History(conj Second(conj Lv(conj Last Visit))))))))))))).
rewrite(keeps_local_sound(strlit "pl")(choose_history_hash,u)eq_refl _ _ Hash(or_introl eq_refl));unfold u;cbn[set_var set_locals locals];try reflexivity;try now rewrite FLOOKUP_UPDATE.
Qed.
End Qz1fbe.

Module Qz1fbf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qz1393 Qz1610 Qzd41 Qzd1d Qzd1b Qz1c2 Qz173 Qzc14 Qzd4 Qz159 Qz4a Qz1 Qz2ac Qz18 Qz1e Qz5 Qz3 Qze1 Qz81 Qze3 Qz31b Qz5d5 Qz8b8 Qz8f5 Qzd57 Qzd1f Qz3ab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz1611 Qz1011 Qz101e Qz1010 Qz31e.
Local Abbreviation withdraw_name := (strlit "process_withdrawals").
Local Abbreviation operand := ([Var Local(strlit "pl")]).
Lemma withdrawal_seq_right {F}(s caller:state 64 F)a q:
allcalls withdraw_name a=[] ->lreach(Seq a q)s withdrawal_stmt caller ->
exists mid,evaluate(a,s)=(None,mid) /\lreach q mid withdrawal_stmt caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad & _)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(allcalls_reach withdraw_name a s withdrawal_stmt caller operand Left (conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.

Lemma withdrawal_tail_preserves_catalog {F}(s caller:state 64 F)bo arr pl rows n bs cell:
mapped s ->lreach tx_loop_tail s withdrawal_stmt caller ->
has_word s(strlit "pl")pl ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
withdrawal_entry_catalog caller cell.
Proof.
intros M R Pl State;set(wsite:=Seq withdrawal_stmt(Seq panLang.Skip request_site)).
destruct(withdrawal_seq_right s caller balance_index_write (Seq panLang.Skip wsite) eq_refl R)as(u & Run & Rest).
destruct(withdrawal_seq_right u caller panLang.Skip wsite eq_refl Rest)as(v & Sk & Last);rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(lreach_seq _ _ _ _ _ Last)as[(Bad & _)|[Left|(post & Do & Right)]];[discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & <-)|(q & m & Edge & _)];[|inversion Edge].
apply(withdrawal_catalog_with_payload caller bo arr pl rows n bs cell).
+ exact(eq_trans(keeps_local_sound(strlit "pl")(balance_index_write,s)eq_refl _ _ Run(or_introl eq_refl)) Pl).
+ exact(balance_index_keeps_withdrawal_catalog s caller bo arr pl rows n bs cell M Run State).
- pose proof(allcalls_reach withdraw_name _ _ _ _ operand Right (conj eq_refl eq_refl))as Bad.
change(List.In (operand:list(exp 64)) [])in Bad;contradiction.
Qed.

Theorem completed_transactions_supply_catalog {F}(start entry caller:state 64 F)bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start 0 ->
saved_pair_words Qz1e.entry_call start 0 ->
(forall en last v,reached Qz1e.entry_call start tx_body en ->evaluate(tx_body,en)=(Some(panSem.Return v),last) ->
prior_withdrawal_catalog en bo arr pl rows n bs cell ->prior_withdrawal_catalog last bo arr pl rows n bs cell) ->
reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)entry ->lreach(Seq tx_loop tx_loop_tail)entry withdrawal_stmt caller ->
has_word entry(strlit "pl")pl ->prior_withdrawal_catalog entry bo arr pl rows n bs cell ->withdrawal_entry_catalog caller cell.
Proof.
intros M Base U P Tx Path R Pl Catalog.
destruct(withdrawal_seq_right entry caller tx_loop tx_loop_tail eq_refl R)as(fin & Run & Tail).
assert(Loop:reached Qz1e.entry_call start tx_loop entry)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(End:reached Qz1e.entry_call start tx_loop_tail fin)by(eapply reached_child;[exact Path|apply seq_right_run;exact Run]).
apply(withdrawal_tail_preserves_catalog fin caller bo arr pl rows n bs cell(path_mapped _ _ _ _ M End) Tail).
- exact(eq_trans(keeps_local_sound(strlit "pl")(tx_loop,entry)eq_refl _ _ Run(or_introl eq_refl)) Pl).
- refine(transaction_loop_withdrawal_catalog start entry fin 0 bo arr pl rows n bs cell M Base U P _ Loop Run(N.le_0_l _) Catalog).
intros x z val Site Do _;exact(Tx x z val Site Do).
Qed.
End Qz1fbf.

Module Qz1fc0.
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

Import Qz1fbf Qz1613 Qz1011 Qz1010.
Theorem after_history_catalog_at_call {F}(start s caller:state 64 F) bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start 0 ->
saved_pair_words Qz1e.entry_call start 0 ->
(forall en last v,reached Qz1e.entry_call start tx_body en ->
evaluate(tx_body,en)=(Some(panSem.Return v),last) ->
prior_withdrawal_catalog en bo arr pl rows n bs cell ->prior_withdrawal_catalog last bo arr pl rows n bs cell) ->
reached Qz1e.entry_call start after_history s ->lreach after_history s withdrawal_stmt caller ->
has_word s(strlit "pl")pl ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
withdrawal_entry_catalog caller cell.
Proof.
intros M B U P Tx At R Payload Catalog.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(withdrawal_seq_right s caller panLang.Skip _ eq_refl R)as(u & SkipRun & Ru).
rewrite evaluate_eqn in SkipRun;injection SkipRun as <-.
assert(Root1:reached Qz1e.entry_call start (Seq Qz8c7.fresh_tx_call (Seq history_ancestor_call after_ancestor)) s)by(eapply reached_child;[exact At|apply seq_right_run;reflexivity]).
destruct(withdrawal_seq_right s caller Qz8c7.fresh_tx_call (Seq history_ancestor_call after_ancestor) eq_refl Ru)as(v & Fresh & Rv).
assert(Root2:reached Qz1e.entry_call start (Seq history_ancestor_call after_ancestor)v)by(eapply reached_child;[exact Root1|apply seq_right_run;exact Fresh]).
assert(FreshAt:reached Qz1e.entry_call start Qz8c7.fresh_tx_call s)
by(eapply reached_child;[exact Root1|apply seq_left_run]).
pose proof(fresh_call_prior_withdrawal_catalog start s v 0 bo arr pl rows n bs cell M B U P
(N.le_0_l _) FreshAt Fresh Catalog)as PostFresh.
destruct(withdrawal_seq_right v caller history_ancestor_call after_ancestor eq_refl Rv)as(t & Anc & Rt).
assert(Root:reached Qz1e.entry_call start after_ancestor t)by(eapply reached_child;[exact Root2|apply seq_right_run;exact Anc]).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(history_ancestor_preserves_catalog v t bo arr pl rows n bs cell (path_mapped _ _ _ _ M Root2) Anc PostFresh)as Ct.
assert(Plt:has_word t(strlit "pl")pl).
{ unfold has_word in *.
pose proof(keeps_local_sound(strlit "pl")(history_ancestor_call,v)eq_refl _ _ Anc(or_introl eq_refl))as K1.
pose proof(keeps_local_sound(strlit "pl")(Qz8c7.fresh_tx_call,s)eq_refl _ _ Fresh(or_introl eq_refl))as K2.
exact(eq_trans K1(eq_trans K2 Payload)). }

destruct(lreach_first _ _ _ _ Rt)as[(Bad & _)|(q & m & E & Next)];[discriminate Bad|].
change after_ancestor with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))
(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq tx_loop tx_loop_tail)))in E.
inversion E;subst.
destruct(lreach_first _ _ _ _ Next)as[(Bad & _)|(q & m & E2 & Next2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of Next2 with lreach _ ?st _ _=>set(entry:=st)in * end.
assert(LoopAt:reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)entry)
by(eapply reached_child;[eapply reached_child;[exact Root|apply lchild_child;exact E]|apply lchild_child;exact E2]).
assert(Loop:reached Qz1e.entry_call start tx_loop entry)
by(eapply reached_child;[exact LoopAt|apply seq_left_run]).
assert(PlEntry:has_word entry(strlit "pl")pl)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Plt).
pose proof(prior_withdrawal_catalog_frame t entry bo arr pl rows n bs cell Mt eq_refl Ct)as State.
exact(completed_transactions_supply_catalog start entry caller bo arr pl rows n bs cell M B U P Tx LoopAt Next2 PlEntry State).
Qed.
End Qz1fc0.

Module Qz1fc1.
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

Import Qz1400 Qz140b Qz140a Qze2f.
Theorem initialized_beacon_witness_catalog input ctxt s0 k b sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\has_word b(strlit "pl")pl /\
w2n sponge_frontier<=w2n cell /\w2n cell+8<=w2n bs /\prior_withdrawal_catalog b bo arr pl rows n bs cell.
Proof.
intros D start At Body U P;pose proof(reached_trans _ _ _ _ _ _ At Body)as Sys.
destruct(first_beacon_catalog input ctxt s0 k sys 0 D Sys (N.le_0_l _) U P)
as(b' & first & bo & arr & pl & rows & n & bs & At' & FirstBody & Same & Which & J & W & Index &
hp & directory & parts & keybuf & Dir & Floor & Range & Key & Views & Block & Buffer & KeyReg & Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(unique_beacon_call_state start b b'(proj1 M)At At')as <-.
destruct(initialized_ordered_replay_block input ctxt s0 k sys 0 D Sys(N.le_0_l _) U P)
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
End Qz1fc1.

Module Qz1fc2.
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

Import Qz1400 Qz140b Qz140a Qze2f.
Import Qz1610 Qz1fbd Qz1fbe Qz1fc0 Qz1fc1 Qz1010 Qzd1d Qzcc2 Qzcc3 Qz17c Qz889 Qz1c2 Qzd57 Qz3ab.
Import Qz173 Qz318 Qz159.
Theorem catalog_from_payload_writers input ctxt s0 k b caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->lreach beacon_call_site b withdrawal_stmt caller ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
(forall bo arr pl rows n bs cell t,evaluate(beacon_call,b)=(None,t) ->returned_system_call beacon_call_site b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog b bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell) ->
(forall bo arr pl rows n bs cell s t,reached Qz1e.entry_call start history_call_site s ->evaluate(history_call,s)=(None,t) ->returned_system_call Qz1e.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell) ->
(forall bo arr pl rows n bs cell s t rv,reached Qz1e.entry_call start tx_body s ->
evaluate(tx_body,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell) ->
forall cell,FLOOKUP(globals caller)(strlit "ws")=Some(ValWord cell) ->withdrawal_entry_catalog caller cell.
Proof.
intros D start Outer Path U P Beacon History Tx cell Ws.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Outer)as Mb.
destruct(beacon_path_before_withdrawals start b caller M Outer Path)
as(a & h & v & RunBeacon & (first & end1 & rv & First & Frame1 & Run1 & Exit1) & L1 & At & HAt & Mem & Gl & Dom & Byte & Pl0 & RunHistory & (second & end2 & ret & Second & Frame2 & Run2 & Exit2) & L2 & Last & Visit).
destruct(withdrawal_system_prefix beacon_call_site b b caller beacon_args after_beacon (proj1 Mb)(reached_root _ _) Path)
as(a' & LocalRun & Returned & _).
change(evaluate(beacon_call,b)=(None,a'))in LocalRun.
rewrite RunBeacon in LocalRun;injection LocalRun as <-.
pose proof Returned as(f & z & r & LocalFirst & _).
destruct(initialized_beacon_witness_catalog input ctxt s0 k b f D Outer LocalFirst U P)
as(bo & arr & pl & rows & n & bs & ws & Wb & Pl & Front & Before & Cb).
assert(Stable:keeps_key(strlit "ws")outside_state_init beacon_call_site=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Mb) Stable(lreach_reached _ _ _ _ Path))),Wb in Ws;injection Ws as <-.
pose proof(Beacon bo arr pl rows n bs ws a RunBeacon Returned Wb Pl Before Cb)as Ca.
pose proof Ca as(_ & (idx & Journal) & _ & hp & directory & parts & records & zones & keybuf & floor & Dir & _).
destruct Journal as(h0 & key & log & owner & tab & Ha & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,Ha;rewrite H in Ha,Alloc;injection Alloc as <-.
assert(Ch:prior_withdrawal_catalog h bo arr pl rows n bs ws).
{ apply(prior_withdrawal_catalog_older a h bo arr pl rows n bs ws hp hp (path_mapped _ _ _ _ M At) H
ltac:(unfold heap_ptr_at;now rewrite Gl) (conj(N.le_refl _)(proj2 Range)) Dom Byte).
- intros x _ _;now rewrite Mem.
- intros;now rewrite Gl.
- exact Ca. }
pose proof(History bo arr pl rows n bs ws h v HAt RunHistory (ex_intro _ second(ex_intro _ end2(ex_intro _ ret(conj Second(conj Frame2(conj Run2 Exit2)))))) Wb Pl Before Ch)as Cv.
apply(after_history_catalog_at_call start v caller bo arr pl rows n bs ws M (declaration_base _ _ _ D) U P (fun s t rv X Y=>Tx bo arr pl rows n bs ws s t rv X Y Wb Pl Before) Last Visit).
- unfold has_word in *;now rewrite L2,Pl0,L1.
- exact Cv.
Qed.
End Qz1fc2.

Module Qz1fc3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1922 Qz1924 Qz1925 Qzcb8 Qz18d5 Qz378 Qzb1e Qz159 Qz4a Qz82c Qzb5b Qzcb0 Qz190d Qzae8 Qz44f Qz927 Qze3 Qz81 Qz31e Qz1010 Qz1c2 Qz8ad Qz18 Qz1e Qz3ab Qz23 Qz450 Qz173 Qz1 Qz4f Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz600 Qz3ad Qz3ac Qz5bf Qz318 Qz1c4 Qz144b Qzb5c Qzaff Qze1 Qze3 Qz1011 Qzf7 Qz3 Qz450.
Import Qz1926 Qz1927 Qz1773 Qz8c Qz1c5 Qz362 Qz378.
Import Qz1928 Qz1929 Qz192a Qz144e Qze0 Qzc5b Qz144d Qz1450 Qz192b Qz1900 Qz18ff.
Import Qz1453 Qz19d4 Qz19d5 Qzc49 Qz64f.
Import Qz1454 Qz1f57 Qz19d6 Qz8f2.
Import Qz1f58 Qz1f88 Qz6f8 Qz15b5 Qzd1d Qz5d5 Qz670.
Import Qz10ba Qz10af Qzd6e Qz1f89 Qz1c3 Qz1638 Qz1f87 Qz8e9 Qz44f Qz101e Qz1631 Qz105f Qzd4 Qz906.
Import Qzcc2 Qzcc3 Qz1fbc Qz1fc2 Qz1fc1 Qz1610 Qz1fbd Qzcc1 Qz17c Qz889 Qzd57 Qzfda Qz6ad Qz8eb Qz19fb Qz19fe Qz1393 Qz173.
Definition withdrawal_catalog_history {F}(start b:state 64 F):=
(forall bo arr pl rows n bs cell t,evaluate(beacon_call,b)=(None,t) ->returned_system_call beacon_call_site b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog b bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t,reached Qz1e.entry_call start history_call_site s ->evaluate(history_call,s)=(None,t) ->returned_system_call Qz1e.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t rv,reached Qz1e.entry_call start tx_body s ->
evaluate(tx_body,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell).
Definition reached_withdrawal_catalogs {F}(start:state 64 F):=forall b u,
reached Qz1e.entry_call start beacon_call_site b ->lreach beacon_call_site b withdrawal_stmt u ->
exists cell,FLOOKUP(globals u)(strlit "ws")=Some(ValWord cell) /\withdrawal_entry_catalog u cell.

Theorem histories_supply_withdrawal_catalogs input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
(forall b,reached Qz1e.entry_call start beacon_call_site b ->withdrawal_catalog_history start b) ->
reached_withdrawal_catalogs start.
Proof.
intros D start U P History b u Outer Path.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
pose proof(path_code _ _ C _ _ Outer)as Cb.
destruct(withdrawal_system_prefix beacon_call_site b b u beacon_args after_beacon Cb (reached_root _ _) Path)
as(a & LocalRun & (f & z & r & First & _) & _).
destruct(initialized_beacon_witness_catalog input ctxt s0 k b f D Outer First U P)
as(bo & arr & pl & rows & n & bs & ws & Wb & _).
assert(Wu:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ Cb
(eq_refl:keeps_key(strlit "ws")outside_state_init beacon_call_site=true)(lreach_reached _ _ _ _ Path)));exact Wb. }
destruct(History b Outer)as[Beacon [Hist Tx]];exists ws;split;[exact Wu|].
exact(catalog_from_payload_writers input ctxt s0 k b u D Outer Path U P Beacon Hist Tx ws Wu).
Qed.








Theorem shared_withdrawal_replay input ctxt s0 k b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
reached Qz1e.entry_call start beacon_call_site b ->reached_withdrawal_catalogs start ->
lexical_frame_calls beacon_call_site b (ordered_live_replay_block start)remaining_after_withdrawals ->
lexical_frame_calls beacon_call_site b (ordered_live_replay_block start)other_ordered_block_call.
Proof.
intros D start U P Outer Cats Other;apply(catalog_closes_withdrawal_writer input ctxt s0 k b D U P Outer);[|exact Other].
intros u ws Path Name _;destruct(Cats b u Outer Path)as(cell & Name' & Cat);rewrite Name in Name';now injection Name' as <-.
Qed.
End Qz1fc3.

Module Qz1fc4.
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
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qz60c Qz4f5 Qzc08 Qzf26 Qzf31.
Import Qz1305 Qz1304 Qz1300.
Import Qz701 Qz185 Qz3b9 Qz6ff Qze6f Qz15a1.
Import Qz491 Qz48e Qzf6c Qz1303 Qz1a8 Qz12fe.
Import Qz15ab Qz1577 Qz157d Qz1580 Qz1576 Qz15aa Qz8b6.

Import Qz1b3 Qz1b0 Qz15ac Qz188f Qz188b Qz1893 Qz2ec Qz4b5 Qz190 Qz4c6.

Lemma operand_fault_observations {F}(origin s:state 64 F) ev rec site f args cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
forall p ls rt r z,swap_catalog_state origin s ev rec /\observed_equal origin s ev rec ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
swap_catalog_state origin z ev rec /\observed_equal origin z ev rec.
Proof.
intros Price M Fr Gap Here p ls rt r z (Live & Watch) Entry Body Good.
split;[exact(operand_catalog_invocation origin site s ev rec f args cost Price M Fr Here p ls rt r z Live Entry Body Good)|].
intros a (Observe & Other);rewrite <-(Watch a(conj Observe Other)).
pose proof(proj1(proj1 Live))as Ev.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(observation_outside ev rec a Gap Observe)as Away.
pose proof Entry as(vs & Args & Look & _);set(en:=set_locals ls(dec_clock s))in *.
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Qz4b5.stack_lookup Look)as ->.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+ destruct(active_frame_read en ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp v Ev Read Body)as(_ & _ & Cells).
exact(Cells a(separated_live_slot ev a 16 Away Roof ltac:(lia))).
+ exact(f_equal (fun d=>fst d a)(pop_exception_memory en z tag ex (proj1 M) Body)).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look en z ex (proj1 M) Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
apply(proj2(to_address_masked_writes en z ev v (proj1 M) Ev ltac:(lia) Body)).
unfold outside_live_frame in Away;lia.
Qed.
End Qz1fc4.

Module Qz1fc5.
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
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qz60c Qz4f5 Qzc08 Qzf26 Qzf31.
Import Qz1305 Qz1304 Qz1300.
Import Qz701 Qz185 Qz3b9 Qz6ff Qze6f Qz15a1.
Import Qz491 Qz48e Qzf6c Qz1303 Qz1a8 Qz12fe.
Import Qz15ab Qz1577 Qz157d Qz1580 Qz1576 Qz15aa Qz8b6.

Import Qz15ac Qz2ec Qz4b5 Qz190 Qz4c6.


Import Qz1fc4 Qz189e Qz1893 Qz188f Qz188b Qz1881 Qz188a Qz1888 Qz1597 Qz6f5 Qz1af8 Qz1b3 Qz1b9 Qz1b0 Qz1b73 Qz1bb7 Qzf46.

Lemma operand_binding_bank {F}(s:state 64 F) ev rec f args cost p ls rt r z:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->active_child s ev ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
bank_excludes_record s ev rec ->bank_excludes_record z ev rec.
Proof.
intros Price M Fr Ev Entry Run Good Bank;pose proof Entry as(vs & Args & Look & _).
set(en:=set_locals ls(dec_clock s))in *;unfold operand_binding_price in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Qz4b5.stack_lookup Look)as ->.
exact(pop_bank en z ev rec r M Ev Fr Run Good Bank).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look en z ex (proj1 M) Run). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes en z ev v (proj1 M) Ev ltac:(lia) Run)as(G & Words).
assert(Keep:forall i,i<=232 ->gas_cell z ev i=gas_cell s ev i)by(intros;unfold gas_cell;apply Words;left;rewrite frame_slot_offset by lia;lia).
destruct Bank as(base & cap & top & B & C & T & Geo);exists base,cap,top;rewrite !Keep,G by lia;auto.
Qed.

Lemma short_operand_dispatch_bank {F}(s t:state 64 F) ev rec (b:word 8):
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
cell_nat s ev 16<opcode_pop_prefix(w2w b) ->eval s frame_opcode_fetch=Some(ValWord(w2w b)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros M Fr Gap (St & Bank & Record) Short Fetch Run;apply(frame_call_banked s t ev rec _ Fetch M Fr Gap);[|exact Run].
intros z r Step Flow;set(en:=dispatch_entry s(w2w b))in *.
set(P:=fun x:state 64 F=>(swap_catalog_state s x ev rec /\observed_equal s x ev rec) /\bank_excludes_record x ev rec).
assert(Data:forall x y,memory_globals y=memory_globals x ->P x ->P y).
{ intros x y Eq ((Live & Watch) & B);split;[split;[exact(swap_catalog_data s x y ev rec Eq Live)|]|exact(bank_exclusion_data x y ev rec Eq B)].
intros a A;rewrite(f_equal fst Eq:memory y=memory x);exact(Watch a A). }
assert(Initial:P en)by(exact(conj(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Bank)).
assert(Body:P z).
{ refine(short_operand_dispatch ev rec P (fun x H=>proj1(proj1(proj1 H))) Data _ en z (w2w b) r Short eq_refl M Fr Initial Step Flow).
intros site x f args cost Price Mx Fx Here p ls rt o last (Live & B) Entry Call Good;split.
- exact(operand_fault_observations s x ev rec site f args cost Price Mx Fx Gap Here p ls rt o last Live Entry Call Good).
- exact(operand_binding_bank x ev rec f args cost p ls rt o last Price Mx Fx (proj1(proj1(proj1 Live))) Entry Call Good B). }
destruct Body as(((Live & _) & Watch) & B);split;[split;[exact Live|split;[exact B|]]|exact Watch].
destruct Record as(e & c & E & C & Fe & Low & G & Old).
unfold active_child in E;rewrite(proj1 St)in E;injection E as <-;rewrite(proj1(proj2 St))in C;injection C as <-.
exists ev,rec;split;[exact(proj1 Live)|split;[exact(proj1(proj2 Live))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(W:forall i,i<64 ->i<>32 ->gas_cell z rec i=gas_cell s rec i).
{ intros i Bound Diff;apply Watch;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia]. }
unfold load_table;change(theWord(memory z (rec+n2w 48)%w))with(theWord(gas_cell z rec 48));
change(theWord(memory z (rec+n2w 56)%w))with(theWord(gas_cell z rec 56));rewrite !W by lia;exact Old.
Qed.
End Qz1fc5.

Module Qz1fc6.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1959 Qz1b72 Qz1aea Qz1bb3 Qz1bb4 Qz1bb7 Qz1b73 Qz18b3 Qz18ad Qz1e Qz5d5 Qz1ba3 Qz23 Qz450 Qz18 Qz3 Qz5.
Open Scope N_scope.

Import Qz8b1 Qz55 Qz1fc5 Qz15aa Qz15ac Qz8c Qz1b3 Qz1b0 Qz1bd Qz1a9 Qz1b9 Qz189e Qz1893 Qz188a Qz1da Qzc Qz10 Qzde Qz2ec Qz63 Qz2c.

Definition short_operand_fetch {F}(s:state 64 F):=exists pc (b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\short_stack_at s b.

Lemma short_step_observations {F}(s t:state 64 F) ev rec j:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->
~cleanup_step s t j ->guest_arenas s ->short_operand_fetch s ->bank_words s t ev rec.
Proof.
intros M Fr Gap L Run Work NC _ (pc & b & Pc & Fetch & child & Active & Short).
unfold active_child in Active;rewrite(proj1(proj1 L))in Active;injection Active as <-.
destruct(frame_iteration_split s t j (proj1 M) Run Work)as[Clean|(p & u & byte & h & P0 & B0 & Call & W & End & _)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(short_operand_dispatch_bank (frame_call_state(before_selection s)pc)u ev rec b M Fr Gap L Short Fetch Call)as Seen.
exact(bank_words_data s u t ev rec (f_equal (@memory_globals _)End)Seen).
Qed.

Definition after_short_cases {F}(s t:state 64 F) j:=after_store_cases s t j /\
(cleanup_step s t j \/ ~short_operand_fetch s).
End Qz1fc6.

Module Qz1fc7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1bd8 Qz8af Qz18b1 Qz18ae Qzd04 Qz150a Qz18b3 Qzde Qz1fc6 Qz1e Qz18 Qz3 Qz5 Qz81 Qz4a Qz450 Qz23 Qz1 Qzd4 Qze3 Qz54 Qz3dc Qz618 Qz621 Qzaae Qzcf7 Qzab1 Qzab0 Qzaac Qz1bd7 Qz1bd3 Qzaa5 Qz870 Qzaa4 Qz31e Qzaa6 Qz610 Qz18ad Qz1bb4 Qz1ba3 Qz1bb7 Qz5d5 Qz1da Qz36d Qz17a Qz55 Qze1 Qzaaf Qzcf8 Qzcf9 Qz17c Qz3e4 Qz1bb3 Qz1b73.
Open Scope N_scope.
Definition nonhash_preparation_sites {F}(en:state 64 F) msg addr :=
forall te count,gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word count ->count<>n2w 0 ->
forall entry,reached depth_prepare en deleg_body entry ->forall site s f args b ls rt,
reached deleg_body entry site s ->calls_here site f args ->delegation_unproved f=true ->f<>strlit "keccak256" ->
Qz81.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
End Qz1fc7.

Module Qz1fc8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import Qz5 Qz3 Qz1 Qzb Qzf99 Qz4a Qzd4 Qzde Qz18 Qze9 Qzea Qz127b Qze6f Qzd7b Qz6f5 Qz3c3 Qz63 Qze93 Qz2c2 Qz4d Qz68 Qz18e Qz50 Qz8b1.
Open Scope N_scope.

Import Qz189e Qz1893 Qz188f Qz188b Qz1881 Qz188a Qz1597 Qz2ec.
Import Qz12c1 Qz9d Qz3b9.
Import asm.
Import extra.
Import Qz1b12 Qzfc1 Qz1ada Qzfc0 Qz81 Qze1 Qz2ac Qzd7b Qz51 Qz3d2 Qzd3 Qz149.
Import Qz1b02 Qz1b06 Qz1b05 Qz429 Qz1ac0 Qz60c Qze6a Qze6b Qz190 Qz477 Qz473 Qz1ae6 Qz1af7 Qze93 Qz479 Qz4b5 Qz173 Qz2b5 ProtectedGlobal Qz86 Qz8b6 Qz31e Qz1576 Qze6f Qz165e Qz14f9 Qz1b07 Qz55.
Import Qz1b16 Qzbfc Qz175 Qz1aee Qz6e3 Qz67 Qz3b9 Qz1b15 Qz1b03 Qz54 Qz165f Qz1c6 Qz8f Qz46f Qz2 Qz2c8.
Lemma pop_store_operand {F} root(start origin s t:state 64 F) ev rec key q rv:
let node:=DecCall key quad(strlit "stack_pop")[]q in
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->reached root start node s ->
store_banks origin s ev rec ->evaluate(node,s)=(Some(panSem.Return rv),t) ->
exists x z,reached root start q x /\store_banks origin x ev rec /\spendable x ev=spendable s ev /\
evaluate(q,x)=(Some(panSem.Return rv),z) /\state_frame t=state_frame z.
Proof.
intros node M Fr Gap At Live E.
destruct(binding_returns_with_clock root start s t _ _ _ _ _ rv At E)as(vs & p & ls & rt & val & mid & last & A & Look & _ & Run & Visit & Tail & End & _).
assert(Enter:Qz81.entry_call s(strlit "stack_pop")[]p ls rt)by(exists vs;split;[exact A|split;[exact Look|exact(returned_bind_has_clock _ _ _ _ _ _ _ _ E)]]).
assert(Here:calls_here node(strlit "stack_pop")[])by exact(conj eq_refl eq_refl).
pose proof(store_banked_helper root start origin ev rec node (strlit "stack_pop")[] M Fr Gap eq_refl Here s p ls rt _ mid At Live Enter Run I)as B.
pose proof(neutral_stack_invocation root start ev rec (spendable s ev) M Fr node (strlit "stack_pop")[] eq_refl Here s p ls rt _ mid At (conj(proj1(proj1(proj1 Live)))eq_refl) Enter Run I)as(_ & Bal).
exists(set_var key val(set_locals(locals s)mid)),last;split;[exact Visit|split;[exact(store_banks_data origin mid _ ev rec eq_refl B)|split;[exact Bal|exact(conj Tail End)]]].
Qed.
Definition store_neutral f:=member_name(map strlit ["stack_pop";"pc_add"])f.
Import Qz1b1a.
Lemma store_suffix_check wide:checked_extra_effects (store_op_mark wide) store_neutral (store_after_charge wide)=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Import Qz1b13.
Lemma store_suffix_debit_in_range {F} wide(origin s x t:state 64 F) ev rec cur gas rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->active_child s ev ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->
bank_store_ready wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
reached (store_op_body wide) s (store_after_charge wide) x ->store_banks origin x ev rec ->
evaluate((store_after_charge wide),x)=(Some(panSem.Return rv),t) ->spendable t ev=spendable x ev.
Proof.
intros M Fr Gap Ev Len Gas Bound Align Roof At Live E.
set(P:=fun y:state 64 F=>store_banks origin y ev rec /\spendable y ev=spendable x ev).
assert(T:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v D _ _ (B & A);split;[exact(store_banks_data origin u v ev rec D B)|].
unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite(f_equal fst D:memory v=memory u);exact A. }
assert(Helpers:forall site f args,store_neutral f=true ->calls_here site f args ->preserves_invocation (store_op_body wide) s P site f args).
{ intros site f args H Here u p ls rt r z Hit (B & Bal) Enter Run Good.
assert(S:store_helper f=true)by(apply member_name_in in H;destruct H as[<-|[<-|[]]];reflexivity).
assert(N:neutral_stack_call f=true)by(apply member_name_in in H;destruct H as[<-|[<-|[]]];reflexivity).
split;[exact(store_banked_helper (store_op_body wide) s origin ev rec site f args M Fr Gap S Here u p ls rt r z Hit B Enter Run Good)|].
exact(proj2(neutral_stack_invocation (store_op_body wide) s ev rec (spendable x ev) M Fr site f args N Here u p ls rt r z Hit (conj(proj1(proj1(proj1 B)))Bal) Enter Run Good)). }
assert(W:forall q,(store_op_mark wide) q=true ->preserves_phrase (store_op_body wide) s P q).
{ intros q Mark u r v Hit (B & Bal) Step Good.
destruct(store_op_writer_in_range wide origin s ev rec cur gas M Fr Gap Ev Len Gas Bound Align Roof q Mark u r v Hit B Step Good)as(K & G).
exact(conj K(eq_trans G Bal)). }
exact(proj2(checked_extra_effects_sound (store_op_body wide) s P T store_neutral Helpers M (store_op_mark wide) W
(store_after_charge wide) (store_suffix_check wide) x _ t At (conj Live eq_refl) E I)).
Qed.




Import Qz15d9.
Local Opaque evaluate guest_table guestAst.
Lemma charge_literal_base {F}(s:state 64 F) (base:word 64) args p ls rt:
mapped s ->Qz81.entry_call s(strlit "charge_with_memory")(panLang.Const base::args)p ls rt ->
FLOOKUP ls(strlit "base")=Some(ValWord base).
Proof.
intros M Enter.
apply(forwarded_first_word s(strlit "charge_with_memory")(panLang.Const base)args(strlit "base")base
[(strlit "start",quad);(strlit "size",quad)] One (function_body guestFn_charge_with_memory) One p ls rt
(proj1 M) eq_refl eq_refl ltac:(vm_compute;reflexivity) Enter).
Qed.

Theorem store_op_return_debit_in_range {F} wide(s t:state 64 F) ev rec cur gas rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->store_banks s s ev rec ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->
bank_store_ready wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
evaluate((store_op_body wide),s)=(Some(panSem.Return rv),t) ->spendable t ev+3<=spendable s ev.
Proof.
intros M Fr Gap Live Len Gas Fund Align Roof E.
pose proof E as FirstRun;rewrite store_op_shape in FirstRun.
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
destruct(pop_store_operand (store_op_body wide) s s s t ev rec (strlit "start")(store_after_start wide) rv M Fr Gap
ltac:(rewrite <-store_op_shape;apply reached_root) Live FirstRun)as(x & z & At1 & L1 & Bal1 & End1 & Z1).
destruct(pop_store_operand (store_op_body wide) s s x z ev rec (strlit "value")(store_after_value wide) rv M Fr Gap
At1 L1 End1)as(y & u & At2 & L2 & Bal2 & End2 & Z2).
unfold store_after_value in End2,At2.
destruct(returning_sequence (store_payment wide) (store_after_charge wide) y u rv eq_refl End2)as(after & Charge & End).
assert(Visit:reached (store_op_body wide) s (store_after_charge wide) after)by(eapply reached_child;[exact At2|apply seq_right_run;exact Charge]).
unfold store_payment in Charge.
destruct(ordinary_call_exit _ _ _ _ _ Charge I)as(vs & pc & ls & rt & val & mid & A & Look & Exec & _ & ->).
lazymatch type of Charge with evaluate(panLang.Call _ _ ?args,_) =_=>set(argv:=args)in * end.
assert(Enter:Qz81.entry_call y(strlit "charge_with_memory")argv pc ls rt)by(exists vs;split;[exact A|split;[exact Look|eapply normal_call_has_clock;exact Charge]]).
pose proof(path_mapped _ _ _ _ M At2)as My.
pose proof(store_charge_call s y mid ev rec argv pc ls rt _ My Fr Gap L2 Enter Exec I)as B3.
pose proof(store_suffix_debit_in_range wide s s _ u ev rec cur gas rv M Fr Gap Ev Len Gas Fund Align Roof Visit
(store_banks_data s mid _ ev rec eq_refl B3) End)as Bal3.
destruct(charge_lookup_inputs y argv pc ls rt My Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
assert(Three:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)))by(eapply charge_literal_base;[exact My|exact Enter]).
rewrite Three in Base;injection Base as <-.
destruct L2 as(B & Buf & Arena).
pose proof(proj1(memory_charge_stack (set_locals ls(dec_clock y)) mid val ev rec (n2w 3)
a b c d h i j k My Fr Buf (proj1(proj1 B)) Arena Three Start Size Exec))as Pay.
change(spendable mid ev+3<=spendable y ev)in Pay.
change(spendable u ev=spendable mid ev)in Bal3.
change(spendable(state_frame t)ev+3<=spendable s ev);rewrite Z1,Z2;change(spendable u ev+3<=spendable s ev);lia.
Qed.
End Qz1fc8.

Module Qz1fc9.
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
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.

Import Qz157c Qz157e.
Import Qz189b Qz1594 Qz1591 Qz491 Qz48e Qz1593 Qzf2e.
Import Qz189e Qz1ae8 Qz1582 Qzf33.
Import Qz1af5 Qz165f.
Import Qz1af7 Qz1af8 Qz1afb Qzed Qz1595 Qz476 Qz3c3.
Import Qz1afc Qz1b0e.
Import Qz1b09 Qz1b07 Qz127b Qz63.
Import Qzec Qz1fc8 Qz1b16 Qzfc1.
Import Qz1b1b Qz1b1a.
Import Qz1b13.
Theorem store_op_event_debit_in_range {F} wide(s t:state 64 F)(b:word 8) price ev rec cur gas:
w2n b=memory_store_byte wide ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->store_banks s s ev rec ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->bank_store_ready wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
event_step s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte M Fr Gap Live Len Gas Cap Al Limit (pc & z & rv & Pc & Fetch & Grade & Body & End).
set(en:=dispatch_entry(frame_call_state(before_selection s)pc)(w2w b))in Body.
assert(Route:exists cost,dispatch_route(w2w b:word 64)dispatcher=Some(cost,Some(nullary_leaf(memory_store_name wide)))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;apply memory_store_route. }
destruct Route as(cost & R);destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Body.
pose proof(memory_store_code wide)as Fn.
destruct(nullary_leaf_returns _ _ en z rv (proj1 M) (nullary_lookup _ _ Fn) Body)as(v & last & E & Mem & G).
pose proof(store_op_return_debit_in_range wide (set_locals FEMPTY (dec_clock en)) last ev rec cur gas v M Fr Gap Live Len Gas Cap Al Limit E)as Debit.
change(spendable(state_frame t)ev+3<=spendable s ev);rewrite End;change(spendable z ev+3<=spendable s ev).
unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite Mem;exact Debit.
Qed.

Theorem store_op_event_debit {F} wide(s t:state 64 F)(b:word 8) price ev rec cur gas:
w2n b=memory_store_byte wide ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->store_banks s s ev rec ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
event_step s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof. intros; eapply (store_op_event_debit_in_range wide s t b price ev rec cur gas); eauto; now left. Qed.
End Qz1fc9.

Module Qz1fca.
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
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.

Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qzf47 Qz1b4 Qz60b Qz1959 Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz1957 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582 Qz189e.
Import Qz1bb0 Qz1b73 Qz1b07 Qz127b.
Import Qz1bb7 Qz1bb6 Qz1fc9 Qz1b1b Qzfb0.
Theorem in_range_buffer_store_drop wide input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->checked_live_saved_pairs start ->reached Qz1e.entry_call start frame_loop s ->
mapped s ->driver_active s ->clock s<>0 ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
event_step(dec_clock s)t e ->source_work statement_steps frame_iteration(dec_clock s)=Some j ->
~cleanup_step(dec_clock s)t j ->prepared_store_in_range wide (dec_clock s) ->
reflected_potential d s=Some n ->exists depth,gas_drop_check depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem Input.
pose proof(proj1 Mem)as Fetch.
destruct(banked_tick _ _ (initialized_banked_head input ctxt s0 k D Banks Sites s At On Tick))
as(ev & rec & tail & origin & stack & Live & Nest & Spill & _).
pose proof Live as((Es & Rs & _) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)).
destruct(checked_pair_order start M0 (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M0)Sites))as(U & P).
pose proof(consumer_arenas start s frame_loop 0 M0 (declaration_base _ _ _ D) U P eq_refl At (N.le_0_l _))as Arena.
destruct(store_step_observations_in_range wide (dec_clock s)t ev rec j M Fr Gap Live Run Work NC Arena Mem)as(Next & Watch).
destruct Next as((Et & Rt & _) & _).
destruct(runnable_or_cleanup (dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
destruct Fetch as(addr & Pc0 & B0).
set(byte:=(n2w(memory_store_byte wide):word 8)).
assert(ByteCast:(w2w byte:word 64)=n2w(memory_store_byte wide))by(destruct wide;reflexivity).
rewrite <-ByteCast in B0.
assert(Em:empty_word s)by exact(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D At ltac:(cbn;auto)).
assert(Pay:frame_gas_debit (dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(cleanup_actual_cost (dec_clock s)t j q (proj1 M) Run Work Event).
- pose proof Event as(pc & z & rv & Pc & Fetch & _).
assert(Byte:w2n b=w2n byte)by exact(fetched_byte_agrees (dec_clock s)pc addr b byte Pc Pc0 Fetch B0).
assert(ByteEq:w2n b=memory_store_byte wide)by(destruct wide;exact Byte).
destruct(proj2 Mem ev Es)as(Buf0 & Al & Checked).
destruct(in_range_store_fields wide (dec_clock s) ev rec Fr (proj1 Live) Buf0 Al Checked)as(cur & gas & Len & Gas & Cap & Align & Roof).
pose proof(store_op_event_debit_in_range wide (dec_clock s)t b q ev rec cur gas ByteEq M Fr Gap
(conj(conj Live(fun _ _=>eq_refl))(conj Buf0 Arena)) Len Gas Cap Align Roof Event)as Debit.
unfold frame_gas_debit;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(dispatch_burn_or_keep (dec_clock s)t (opcode_failed b q h) j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+ exfalso;destruct Event as(pc & z & ex & Pc & Fetch & _);destruct Keep as(p & u & P0 & Raise).
rewrite Pc in P0;injection P0 as <-;pose proof(dispatch_revert_byte (frame_call_state(before_selection(dec_clock s))pc) _ b (proj1 M) Raise)as Revert.
pose proof(fetched_byte_agrees (dec_clock s)pc addr b byte Pc Pc0 Fetch B0)as Byte;assert(w2n byte<>253)by(destruct wide;discriminate);lia.
+ unfold frame_gas_debit;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(frame_gas_debit_sound (dec_clock s)t ev rec e (Ready ev rec Es Rs) Rt Event Pay)as Drop.
exact(nested_local_drop (dec_clock s)t ev rec tail origin stack d n Nest (conj Es(conj Rs Spill)) Et Rt Watch Drop Input).
Qed.

Theorem checked_buffer_store_drop wide input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->checked_live_saved_pairs start ->reached Qz1e.entry_call start frame_loop s ->
mapped s ->driver_active s ->clock s<>0 ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
event_step(dec_clock s)t e ->source_work statement_steps frame_iteration(dec_clock s)=Some j ->
~cleanup_step(dec_clock s)t j ->prepared_store_for wide (dec_clock s) ->
reflected_potential d s=Some n ->exists depth,gas_drop_check depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem.
exact(in_range_buffer_store_drop wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC
(prepared_store_check_sound wide (dec_clock s) Mem)).
Qed.

Theorem funded_store_drop wide input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->checked_live_saved_pairs start ->reached Qz1e.entry_call start frame_loop s ->
mapped s ->driver_active s ->clock s<>0 ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
event_step(dec_clock s)t e ->source_work statement_steps frame_iteration(dec_clock s)=Some j ->
~cleanup_step(dec_clock s)t j ->store_fetch_for wide (dec_clock s) ->
(forall ev,active_child s ev ->placed_frame_buffer s ev /\len_aligned s ev) ->
reflected_potential d s=Some n ->n<=200000001 ->exists depth,gas_drop_check depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Fetch Placed Input Limit.
apply(checked_buffer_store_drop wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC);[|exact Input].
split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as[Buf Align].
exact(conj Buf (store_range_from_potential s ev d n Active Align Input Limit)).
Qed.
End Qz1fca.

Module Qz1fcb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ae0 Qz3e1 Qz3e0 Qz3ce Qz3b9 Qz2e2 Qz1b4 Qzf46 Qz2e5 Qz1b3 Qz5 Qz81 Qz54 Qze3 Qz1e Qz18 Qz2ac Qz1da Qz8b1 Qz3d1 Qz3c2 Qzf Qzd4 Qz1a9 Qz6f5 Qz4a Qz326 Qz1b0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz189a Qz6f6 Qz1ba3 Qzf47 Qz1bb6 Qzfb0 Qze1 Qz6f8 Qz8ad Qz5f7 Qz5d5.
Definition bounded_spill_transitions {F} root(start:state 64 F) credit:=
forall s t n,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
gas_potential s n ->n<=credit ->evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->
exists m,gas_potential t m /\m<n.
Lemma bounded_prefix_potential {F} root(start head pre:state 64 F) credit:
mapped start ->reached root start driver head ->(exists n,gas_potential head n /\n<=credit) ->
bounded_spill_transitions root start credit ->Qzf46.driver_prefix head pre ->driver_active pre ->
exists n,gas_potential pre n /\n<=credit.
Proof.
intros M H (n & Seed & Initial) Next Prefix;induction Prefix as[|x y Past IH On Step].
- intros _;exists n;split;[exact(potential_memory head (initial_frames head)n eq_refl eq_refl Seed)|exact Initial].
- intro Active;destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(IH(ex_intro _ w(conj G Pos)))as(m & P & Bound).
pose proof(reached_trans _ _ _ _ _ _ H (buffer_prefix_reached head x Past))as At.
destruct(Next x y m At (path_mapped _ _ _ _ M At)(ex_intro _ w(conj G Pos)) Tick P Bound Step Active)
as(last & End & Less);exists last;split;[exact End|lia].
Qed.
Theorem credit_bounded_driver {F}(start:state 64 F) credit:
mapped start ->timed_credit_bound start credit ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
bounded_spill_transitions Qz1e.entry_call start credit ->
(forall s,reached Qz1e.entry_call start frame_loop s ->driver_active s ->
exists n,gas_potential s n /\n<=credit) /\spill_transitions Qz1e.entry_call start.
Proof.
intros M Roots U P Next.
assert(Heads:forall s,reached Qz1e.entry_call start frame_loop s ->driver_active s ->exists n,gas_potential s n /\n<=credit).
{ intros s At Active;destruct(reached_frame_prefix start s (proj1 M) At)as(head & Driver & Path).
destruct(Roots 0 U P head (N.le_0_l _) Driver)as(n & Read & Limit).
refine(bounded_prefix_potential _ start head s credit M Driver _ Next Path Active).
exists n;split;[apply reflected_potential_exact;exists 1%nat;exact Read|exact Limit]. }
split;[exact Heads|].
intros s t n At Ms Active Tick Pot Run End;destruct(Heads s At Active)as(m & Init & Bound).
rewrite(potential_determined s m n Init Pot)in Bound;exact(Next s t n At Ms Active Tick Pot Bound Run End).
Qed.
End Qz1fcb.

Module Qz1fcc.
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
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3be Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz18 Qz2e2.
Import Qz3cb.
Import Qz3cc Qz3ce.
Import Qz3cf Qz3d0 Qz2c2 Qz3cd.
Import Qz1fcb Qz3d1.
Definition funded_geometry {F} root (start:state 64 F) (credit:N):=
(forall s t b k,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->
event_step(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/ b=n2w 91) ->basic_geometry s) /\
(forall s t b,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->raises_directly b=true ->
failed_frame_call (dec_clock s)t b ->exception_geometry(state_frame s)) /\
(forall s t e n,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->event_step(dec_clock s)t e ->
unpriced_spill_case e ->gas_potential s n ->n<=credit ->exists m,gas_potential t m /\m<n).
Lemma funded_geometry_steps {F} root (start:state 64 F) credit:funded_geometry root start credit ->bounded_spill_transitions root start credit.
Proof.
intros (Basic & Rejected & Other) s t n Site M On Fuel Pot Bound Run Active.
destruct(Qz10.source_work_total statement_steps frame_iteration (dec_clock s)) as (j & W).
destruct(runnable_or_cleanup (dec_clock s)t j Run W) as [Clean|Live].
{ exact(Other s t (frame_cleanup j) n Site M On Fuel Run Active Clean Logic.I Pot Bound). }
destruct(detailed_frame_row (dec_clock s)t j (proj1 M) Run W) as [Cleanup|[(b & k & Returned)|(b & k & h & Failed & Path)]].
- exact(Other s t (frame_cleanup j) n Site M On Fuel Run Active Cleanup Logic.I Pot Bound).
- destruct(classical_dec(b=n2w 0 \/ b=n2w 91)) as [Known|Rest].
+ exact(basic_event_debit s t b k n (proj1 M) Known (basic_geometry_active s Live (Basic s t b k Site M On Fuel Run Active Returned Known)) Pot Returned).
+ apply(Other s t (opcode_returned b k) n Site M On Fuel Run Active Returned);[split;[exact(returned_byte_valid (dec_clock s)t b k Returned)|tauto]|exact Pot|exact Bound].
- destruct(raises_directly b) eqn:B.
+ apply(invalid_opcode_pays (dec_clock s)t b n (proj1 M) (exception_geometry_active (state_frame s) Live (Rejected s t b Site M On Fuel Run Active B Path))).
* exact(potential_memory s (dec_clock s) n eq_refl eq_refl Pot).
* exact B.
* exact Path.
+ exact(Other s t (opcode_failed b k h)n Site M On Fuel Run Active Failed B Pot Bound).
Qed.
End Qz1fcc.

Module Qz1fcd.
Import Base.
Import Qz1b9c.
Open Scope N_scope.







Import Qz60b.

Definition word_grant_literal:N:=2945228945191193617615710952465674043705812926477597500488509384424935014148916843811971614573292566335692666268673211068103536868509642123247014383858046342411.

Theorem word_grant_quote_checked:
quote_grant_score word_root_cap=Some word_grant_literal.
Proof. vm_compute;reflexivity. Qed.
End Qz1fcd.

Module Qz1fce.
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
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.

Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qzf47 Qz1b4 Qz60b Qz1959 Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz1957 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582 Qz189e.
Import Qz1bb0 Qz1b73 Qz1b07 Qz127b.
Import Qz1bb7 Qz1bb6 Qz1fc9 Qz1b1b Qzfb0.
Import Qz1fca Qz1fcc Qz1fcd Qz1b9c Qz208.
Import Submission.
Import Challenge NatE SubmissionModel.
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
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3be Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz18 Qz2e2.
Import Qz3cb.
Import Qz3cc Qz3ce.
Import Qz3cf Qz3d0 Qz2c2 Qz3cd.
Import Qz1fcb Qz3d1.
Definition aligned_store_event {F}(s t:state 64 F):=exists wide j,
source_work statement_steps frame_iteration(dec_clock s)=Some j /\~cleanup_step(dec_clock s)t j /\
store_fetch_for wide (dec_clock s) /\forall ev,active_child s ev ->placed_frame_buffer s ev /\len_aligned s ev.
Definition funded_other_events {F} root (start:state 64 F) (credit:N):=
(forall s t b k,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->
event_step(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/ b=n2w 91) ->basic_geometry s) /\
(forall s t b,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->raises_directly b=true ->
failed_frame_call (dec_clock s)t b ->exception_geometry(state_frame s)) /\
(forall s t e n,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->event_step(dec_clock s)t e ->
unpriced_spill_case e ->gas_potential s n ->n<=credit ->~aligned_store_event s t ->exists m,gas_potential t m /\m<n).
End Qz1fce.

Module Qz1fcf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b13 Qz0 Qz5 Qz3 Qzea Qzfb4 Qz120 Qzdb Qzfc1 Qz1b1a Qz18 Qzc Qz1b3 Qz1a9 Qz1b0 Qz1bd Qz1fc9 Qz1b1b Qz2c Qz1afc Qz1b0f Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.










Import Qzed Qzec Qz1595 Qz8b1 Qz4a Qz1bb7 Qz1fce Qz6f5 Qzd7b Qz3b9 Qz3cb Qz1ba6 Qz1bb5.




Definition store_extends_current_memory {F} (s:state 64 F)(b:word 8):=
exists ev wide a c d h,active_child s ev /\w2n b=memory_store_byte wide /\
fst(evaluate(function_body guestFn_stack_pop,state_frame s))=Some(panSem.Return(call_value a c d h)) /\
w2n(load_table(memory s)ev 32)<w2n(saturated_operand a c d h)+(if wide then 32 else 1) /\ wide=true /\ dimword 64+w2n(load_table(memory s)ev 40)<w2n(saturated_operand a c d h)+32.



Import Qz81 Qz2e2 Qz3cf Qz1bd Qz1da Qze3 Qz1b4 Qz1b3.
End Qz1fcf.

Module Qz1fd0.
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
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.

Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qzf47 Qz1b4 Qz60b Qz1959 Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz1957 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582 Qz189e.
Import Qz1bb0 Qz1b73 Qz1b07 Qz127b.
Import Qz1bb7 Qz1bb6 Qz1fc9 Qz1b1b Qzfb0.
Import Qz1fca Qz1fcc Qz1fcd Qz1b9c Qz208.
Import Submission.
Import Challenge NatE SubmissionModel.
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
Import Qz2ec Qzec Qzeb Qz8c Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3be Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz18 Qz2e2.
Import Qz3cb.
Import Qz3cc Qz3ce.
Import Qz3cf Qz3d0 Qz2c2 Qz3cd.
Import Qz1fcb Qz3d1.
Import Qz6f5 Qz1fce Qz1bb6 Qz1bb7 Qzd4.
Definition saturated_store_debits {F} root(start:state 64 F) credit:=forall s t e n,
reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->event_step(dec_clock s)t e ->
unpriced_spill_case e ->gas_potential s n ->200000001<n<=credit ->aligned_store_event s t ->
(exists ev,active_child s ev /\w2n(load_table(memory s)ev 64)=18446744073709551615) ->
exists m,gas_potential t m /\m<n.
Theorem word_store_geometry input ctxt s0 k credit:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->checked_live_saved_pairs start ->funded_other_events Qz1e.entry_call start credit ->
saturated_store_debits Qz1e.entry_call start credit ->funded_geometry Qz1e.entry_call start credit.
Proof.
intros D start Banks Sites (Basic & Rejected & Other) Saturated;split;[exact Basic|split;[exact Rejected|]].
intros s t e n At M On Tick Run End Event Case Pot Bound.
destruct(classic(aligned_store_event s t))as[Aligned|Miss];[|exact(Other s t e n At M On Tick Run End Event Case Pot Bound Miss)].
destruct(proj1(reflected_potential_exact s n)Pot)as(d & Read).
pose proof Aligned as(wide & j & Work & NC & Fetch & Placed).
destruct(classic(exists ev,active_child s ev /\w2n(load_table(memory s)ev 64)=18446744073709551615))as[Full|Room].
- destruct(N.le_gt_cases n 200000001)as[Low|High].
+ destruct(funded_store_drop wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Fetch Placed Read Low)as(depth & Check).
unfold gas_drop_check in Check;destruct(reflected_potential depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply reflected_potential_exact;exists depth;exact Next|now apply N.ltb_lt].
+ exact(Saturated s t e n At M On Tick Run End Event Case Pot (conj High Bound) Aligned Full).
- assert(Ready:prepared_store_for wide (dec_clock s)).
{ split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as(Buf & len & Len & Align);split;[exact Buf|].
unfold store_range_check;apply andb_true_iff;split.
- apply N.eqb_eq;unfold load_table,gas_cell in *;change(w2n(theWord(memory s(ev+n2w 32)%w)) mod 32=0);now rewrite Len.
- apply N.ltb_lt;change(w2n(load_table(memory s)ev 64)<18446744073709551615).
assert(NotFull:w2n(load_table(memory s)ev 64)<>18446744073709551615)by(intro Eq;apply Room;now exists ev).
pose proof(w2n_lt(load_table(memory s)ev 64));change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(checked_buffer_store_drop wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Ready Read)as(depth & Check).
unfold gas_drop_check in Check;destruct(reflected_potential depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply reflected_potential_exact;exists depth;exact Next|now apply N.ltb_lt].
Qed.
End Qz1fd0.

Module Qz1fd1.
Import Qz741.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz5d5 Qz5f7 Qz1873 Qz89d Qz749 Qz1bd Qz759 Qz6f6 Qz3b9 Qz3c2 Qz2e2 Qz1b4 Qz1b3 Qz3d1 Qz3d2 Qz63 Qz1891 Qz3de Qz74a Qz18 Qz23 Qz450 Qz81 Qze1 Qze3 Qz5 Qz3 Qz1 Qz740 Qz54 Qz2e5 Qzf46 Qzf Qz2c2 Qze6f Qz1da Qz2ac Qz86a Qz3ce Qz3e1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz8ad Qz6f8 Qz751.
Import Qz188a Qz1881 Qz1890 Qz1597 Qz1374 Qz8b1 Qze93 Qzd4 Qz71b.
Import Qz3df Qz1ba4 Qz1959 Qz1892 Qz1fce.
Definition remaining_funded_events {F} root(start:state 64 F) credit:=
forall s t e n,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->event_step(dec_clock s)t e ->
needs_transition_proof e ->push_event e=false ->immediate_event e=false ->
gas_potential s n ->n<=credit ->~aligned_store_event s t ->exists m,gas_potential t m /\m<n.

Theorem banked_funded_events input ctxt s0 k credit:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->checked_live_saved_pairs start ->remaining_funded_events Qz1e.entry_call start credit ->
funded_other_events Qz1e.entry_call start credit.
Proof.
intros D start Banks Sites Other.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(checked_pair_order start M0 (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M0)Sites))as(U & P).
assert(Fields:forall s,reached Qz1e.entry_call start frame_loop s ->driver_active s ->clock s<>0 ->
frame_chain_layout s /\active_operands s /\guest_arenas s /\empty_word s).
{ intros s Hit On Tick.
destruct(initialized_banked_head input ctxt s0 k D Banks Sites s Hit On Tick)
as(ev & rec & tail & root & stack & Live & Nest & Spill & _).
assert(Head:executing_allocated_head s)by(exists ev,rec,tail,root,stack;auto).
pose proof(consumer_arenas start s frame_loop 0 M0 (declaration_base _ _ _ D) U P eq_refl Hit (N.le_0_l _))as Arena.
split;[|split;[|split;[exact Arena|exact(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_loop s (strlit "evm_empty") D Hit (or_introl eq_refl))]]].
- intros child r older Ch;destruct(current_inputs s child r older Ch)as(d & I);apply located_frame_exact.
exact(proj1(executing_allocated_checks s d child r older Head I)).
- intros child r older Ch;destruct(current_inputs s child r older Ch)as(d & I).
destruct Arena as(hp & fp & sp & Ptr & Ord);apply(stack_check_sound s child r older hp fp sp Ptr Ord).
exact(proj2(proj2(executing_allocated_checks s d child r older Head I)hp fp sp Ptr)). }
split;[|split].
- intros s t b j Hit M On Tick _ _ _ _ ev rec tail Ch.
exact(placed_basic ev rec tail (proj1(Fields s Hit On Tick)ev rec tail Ch)).
- intros s t b Hit M On Tick _ _ _ _.
destruct(Fields s Hit On Tick)as(Geo & _ & _ & Empty).
apply(placed_exception (state_frame s) M Empty).
intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(same_memory_chain (state_frame s) s _ _ _ eq_refl Ch)).
- intros s t e n Hit M On Tick Run Active _ _ Pot Bound NoStore.
destruct(Fields s Hit On Tick)as(Geo & Ops & Arena & Empty).
refine(local_frame_debit s t n M Empty Geo (fun _ _ _=>Ops) (fun _ _ _=>conj Ops Arena) _ Run Pot).
intros event Step Need Push Imm Input;exact(Other s t event n Hit M On Tick Run Active Step Need Push Imm Input Bound NoStore).
Qed.
End Qz1fd1.

Module Qz1fd2.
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
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzbce.
Import Qzcfa Qzcf5 Qzcfc Qzbcf.
Import Qzd01 Qzcfd Qzcf3.
Local Opaque guestAst guest_table evaluate.
Definition decoder_writer (p:prog 64) f:=
decoder_rlp f || bool_decide(f=strlit "mpt_fail") ||bool_decide(p=clear_balance).
Example decoder_writer_sites:site_writer_check decoder_store_class (fun _ _=>false) decoder_writer decoder_body=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Theorem decoder_high_writes input ctxt s0 k site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start site s ->calls_here site(strlit "decode_account_from_leaf")args ->
Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->
(forall q u g xs body loc sh,reached b(set_locals ls(dec_clock s))q u ->calls_here q g xs ->
List.In g decoder_rlp_names ->Qz81.entry_call u g xs body loc sh ->table_writes_separate body(set_locals loc(dec_clock u))addr) ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter Floor Rlp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
apply(site_writer_footprint decoder_store_class (fun _ _=>false) decoder_writer decoder_body en addr decoder_writer_sites).
- intros q u g xs body loc sh Visit Call Class Entry;unfold decoder_writer in Class;repeat rewrite Bool.orb_true_iff in Class.
destruct Class as[[Read|Fail]|Clear].
+ unfold decoder_rlp in Read;apply existsb_exists in Read as(name & In & Eq);apply bool_decide_spec in Eq;subst;exact(Rlp _ _ _ _ _ _ _ Visit Call In Entry).
+ apply bool_decide_spec in Fail;subst g.
assert(Fn:FLOOKUP guest_table(strlit "mpt_fail")=Some([(strlit "code",One)],(function_body guestFn_mpt_fail,One)))by(vm_compute;reflexivity).
pose proof Entry as(_vs & _ & Lu & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ en C _ _ Visit) Fn Lu)as ->.
apply(site_writer_footprint (fun _ _=>false)(fun _ _=>false)(fun _ _=>false) (function_body guestFn_mpt_fail) (set_locals loc(dec_clock u)) addr eq_refl);intros;discriminate.
+ apply bool_decide_spec in Clear;subst q;destruct Call as[Name Args];change(strlit "memzero"=g)in Name;subst g;subst xs.
exact(decoder_clear_writes start s u site args _ ls rt body loc sh addr M Base At Here Enter Visit Entry Floor).
- intros a e u dst v Visit Class Dest Val;unfold decoder_store_class in Class;apply Bool.orb_true_iff in Class as[Fixed|Lane].
+ apply existsb_exists in Fixed as(i & Inside & Eq);apply bool_decide_spec in Eq;subst a.
destruct(initialized_decoder_field_width start s u site args _ ls rt i e v (proj1 M)
(installed_root_constants input ctxt s0 k D) At Here Enter Visit Val)as(w & ->).
exact(decoder_scalar_field_misses _ _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit(field_fits i Inside) Floor Dest).
+ apply Bool.andb_true_iff in Lane as[Eq Scalar];apply bool_decide_spec in Eq;subst a.
destruct(scalar_rhs_value e u v Scalar Val)as(w & ->);split;[|exact Logic.I].
pose proof(initialized_lane_room start s site args _ ls rt M Base At Here Enter e u dst Visit Dest);intro Eq;subst;lia.
- intros;discriminate.
Qed.
End Qz1fd2.

Module Qz1fd3.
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
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzbce.
Import Qzcfa Qzcf5 Qzcfc Qzbcf.
Import Qzd01 Qzcfd Qzcf3.
Import Qz150a Qz1fd2 Qz1218 Qz61c Qz2c8.
Local Opaque guestAst guest_table evaluate.
Definition rlp_record_store_sites:=Eval vm_compute in
List.filter any_store (subs(function_body guestFn__rlp_validate_items_body)++subs(function_body guestFn_rlp_list_to_slices)).


Definition unlisted_rlp_store (q:prog 64):=match q with
|Store _ _=>negb(existsb(fun p=>bool_decide(p=q))rlp_record_store_sites)
|StoreByte _ _=>true|_=>false end.
Definition decoder_rlp_callees:=Eval vm_compute in grow_preparation 12 decoder_rlp_names.
Definition in_decoder_rlp:=member_name decoder_rlp_callees.
Example rlp_writers_closed:forallb(excluded_entry unlisted_rlp_store in_decoder_rlp)(functions guestAst)=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Lemma rlp_member g:List.In g decoder_rlp_names ->in_decoder_rlp g=true.
Proof. intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Definition rlp_writes_miss {F}(en:state 64 F) addr:=forall a e u dst v,
List.In (Store a e) rlp_record_store_sites ->reached decoder_body en (Store a e) u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v).
Theorem decoder_from_rlp_stores input ctxt s0 k site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start site s ->calls_here site(strlit "decode_account_from_leaf")args ->
Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->
rlp_writes_miss (set_locals ls(dec_clock s))addr ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Safe.
apply(decoder_high_writes input ctxt s0 k site s args b ls rt addr D At Here Enter High).
intros q u g xs body loc sh Visit Call In Entry.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ start Cs _ _ At)as C.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code L)as ->.
set(en:=set_locals ls(dec_clock s))in *;pose proof(path_code _ en C _ _ Visit)as Cu.
pose proof(excluded_body _ _ rlp_writers_closed u g xs body loc sh Cu Entry (rlp_member g In))as Checked.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Call Entry)as AtBody.
split.
- intros a e st dst v Hit Dest Val.
pose proof(excluded_reach _ _ rlp_writers_closed _ (set_locals loc(dec_clock u)) _ _ Cu Checked Hit)as Listed.
cbn[unlisted_rlp_store]in Listed;apply Bool.negb_false_iff in Listed;apply existsb_exists in Listed as(p & Ip & Eq).
apply bool_decide_spec in Eq;subst p;exact(Safe a e st dst v Ip (reached_trans _ _ _ _ _ _ AtBody Hit) Dest Val).
- intros a e st dst Hit;pose proof(excluded_reach _ _ rlp_writers_closed _ (set_locals loc(dec_clock u)) _ _ Cu Checked Hit);discriminate.
Qed.
End Qz1fd3.

Module Qz1fd4.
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
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzbce.
Import Qzcfa Qzcf5 Qzcfc Qzbcf.
Import Qzd01 Qzcfd Qzcf3.
Import Qz150a Qz1fd2 Qz1218 Qz61c Qz2c8.
Local Opaque guestAst guest_table evaluate.

Import Qz1fd3 Qz876 Qz1bc8 Qzff7 Qzff6 Qz52 Qz51.
Definition push_locals:list(varname*shape):=[(strlit "after",One);(strlit "end",One);(strlit "top",One)].
Lemma parser_push_writes {F}(en:state 64 F) addr:
code en=guest_table ->tab_shaped push_locals en ->msg_scratch_avoids en addr ->
table_writes_separate allocate_and_save en addr.
Proof.
intros C Loc Room;unfold allocate_and_save.
apply(fresh_decall en _ _ _ _ push_locals [] 24 addr C);try reflexivity.
- exact Loc.
- intros h I;contradiction.
- exact(scratch_room en (n2w 24) addr C Room).
Qed.
Definition push_stores:=Eval vm_compute in List.filter any_store(subs save_frame).
Definition push_write(q:prog 64):=match q with Store a (Var Local k)=>
match fixed_offset(strlit "rec")a with Some _=>member_name(map strlit ["after";"end";"top"]) k|_=>false end|_=>false end.
Definition at_push(q:prog 64):=match q with DecCall k One f [Const n] _ =>
bool_decide(k=strlit "rec") && bool_decide(f=strlit "scratch_alloc") && (w2n n=?24)|_=>false end.
Definition decoder_push_names:=Eval vm_compute in grow_preparation 12 [strlit "decode_account_from_leaf"].
Definition decoder_push_call:=member_name decoder_push_names.
Example parser_push_cut:
forallb(cut_entry at_push push_write decoder_push_call)(functions guestAst)=true /\
before_cut at_push push_write decoder_push_call decoder_body=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;auto.
Qed.
Import Qz32a.
Example push_bindings:guest_sites at_push decoder_body=[allocate_and_save].
Proof. vm_compute;reflexivity. Qed.
Example marked_push_stores:forallb push_write push_stores=true.
Proof. vm_compute;reflexivity. Qed.
Definition slice_stores:=Eval vm_compute in List.filter any_store(subs(function_body guestFn_rlp_list_to_slices)).
Example parser_store_partition:rlp_record_store_sites=push_stores++slice_stores.
Proof. reflexivity. Qed.
Theorem decoder_parser_stores {F}(en:state 64 F) addr:
code en=guest_table ->
(forall x,reached decoder_body en allocate_and_save x ->tab_shaped push_locals x /\msg_scratch_avoids x addr) ->
(forall a e u dst v,List.In(Store a e)slice_stores ->reached decoder_body en(Store a e)u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)) ->
rlp_writes_miss en addr.
Proof.
intros C Push Slices a e u dst v Listed Visit Dest Value;rewrite parser_store_partition in Listed.
apply in_app_or in Listed as[Ip|Ip];[|exact(Slices _ _ _ _ _ Ip Visit Dest Value)].
assert(Bad:before_cut at_push push_write decoder_push_call(Store a e)=false).
{ cbn[before_cut at_push];assert(W:push_write(Store a e)=true)by(exact((proj1(forallb_forall _ _))marked_push_stores _ Ip)).
now rewrite W. }
destruct(reached_cut _ _ _ (proj1 parser_push_cut) _ _ _ _ C (proj2 parser_push_cut) Bad Visit)as(q & x & K & At & R).
pose proof(reached_selected at_push _ _ _ _ C At K)as Pick;rewrite push_bindings in Pick;destruct Pick as[<-|[]];destruct(Push x At)as(Sh & Room).
exact(proj1(parser_push_writes x addr(path_code _ _ C _ _ At) Sh Room) a e u dst v R Dest Value).
Qed.
End Qz1fd4.

Module Qz1fd5.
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
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzbce.
Import Qzcfa Qzcf5 Qzcfc Qzbcf.
Import Qzd01 Qzcfd Qzcf3.
Import Qz150a Qz1fd2 Qz1218 Qz61c Qz2c8.
Local Opaque guestAst guest_table evaluate.

Import Qz1fd3 Qz876 Qz1bc8 Qzff7 Qzff6 Qz52 Qz51.

Import alist.
Import Qz1fd4 Qze79 Qz3a0 Qz42 Qz1010 Qz18b6 Qz32a.
Definition push_shape x sh:=match tab_find push_locals x with Some expected=>bool_decide(sh=expected)|None=>true end.
Lemma push_shape_update {F}(s:state 64 F) x sh v:tab_shaped push_locals s ->
push_shape x sh=true ->shape_of v=sh ->tab_shaped push_locals(set_var x v s).
Proof.
intros P Ty <- y sy w Y Found;cbn[set_var set_locals locals]in Found;rewrite FLOOKUP_UPDATE in Found.
destruct(decide _)as[->|_];[injection Found as <-;unfold push_shape in Ty;rewrite Y in Ty;now apply bool_decide_spec in Ty|exact(P _ _ _ Y Found)].
Qed.
Lemma push_shape_run {F} p(s t:state 64 F) r:
shape_checked p=true ->tab_shaped push_locals s ->evaluate(p,s)=(r,t) ->resumes r ->tab_shaped push_locals t.
Proof.
intros Check P Run Ok x sh v X V.
pose proof(shape_checked_sound x p Check s t r Run Ok)as Same;unfold slot_shape in Same;rewrite V in Same.
destruct(FLOOKUP(locals s)x)as[w|]eqn:Old;[injection Same as ->;exact(P _ _ _ X Old)|discriminate].
Qed.
Lemma parser_lexical_shapes {F} p(s u:state 64 F) q:
shape_checked p=true ->decls_good push_shape p=true ->tab_shaped push_locals s ->
lreach p s q u ->tab_shaped push_locals u.
Proof.
intros S D P R;assert(I:shape_checked q=true /\decls_good push_shape q=true /\tab_shaped push_locals u).
{ induction R as[|a st b fin Visit IH Edge];[auto|destruct IH as(C & G & Ts)].
destruct Edge;cbn[shape_checked decls_good]in C,G;try discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply push_shape_update;eauto]].
- apply andb_true_iff in G;apply andb_true_iff in C;tauto.
- apply andb_true_iff in G as[_ G];apply andb_true_iff in C as[K C];split;[exact C|split;[exact G|exact(push_shape_run _ _ _ _ K Ts H Logic.I)]].
- apply andb_true_iff in G;apply andb_true_iff in C;destruct(negb _);tauto.
- auto.
- split;[exact C|split;[exact G|apply(push_shape_run _ (dec_clock s0) _ _ C Ts H2);destruct H3 as[->| ->];exact Logic.I]].
- destruct dst as[[sc nm]|];try destruct sc;discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply(push_shape_update (set_locals(locals s0)u));eauto]].
} tauto.
Qed.
Definition push_owner(d:funname*(list(varname*shape)*(prog 64*shape))):=
match collect_sites at_push(fst(snd(snd d)))with []=>true|_=>function_good push_shape d &&shape_checked(fst(snd(snd d)))end.
Example push_owners:forallb push_owner(functions guestAst)=true.
Proof. vm_compute;destruct(excluded_middle_informative (One=One));congruence. Qed.
Theorem decoder_push_shapes {F}(en x:state 64 F):
code en=guest_table ->reached decoder_body en allocate_and_save x ->tab_shaped push_locals x.
Proof.
intros C Hit;destruct(activation_split _ _ _ _ Hit)as[Inside|(site & s & f & args & b & ls & rt & At & Here & Entry & Inside)].
- pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ at_push Inside eq_refl)as Bad;change(List.In allocate_and_save [])in Bad;contradiction.
- pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ at_push Inside eq_refl)as Mark.
pose proof(path_code _ _ C _ _ At)as Cs.
destruct Entry as(vs & Args & Look & Clock);unfold lookup_code in Look;rewrite Cs in Look.
destruct(FLOOKUP guest_table f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_ && _)%bool eqn:OK in Look;[injection Look as <- <- <-|discriminate Look].
pose proof((proj1(forallb_forall _ _))push_owners _(guest_table_in f _ Fn))as Owner.
unfold push_owner in Owner;cbn[fst snd]in Owner;destruct(collect_sites at_push body);[contradiction|].
apply andb_true_iff in Owner as[G Shape];apply andb_true_iff in G as[Body Params].
refine(parser_lexical_shapes body _ x allocate_and_save Shape Body _ Inside).
intros key sy v T L;cbn[set_locals locals]in L.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in L;destruct(ALOOKUP _ _)as[w|]eqn:A;[injection L as ->|discriminate].
apply ALOOKUP_In in A;apply List.in_rev in A;apply andb_true_iff in OK as[_ OK];apply bool_decide_spec in OK.
pose proof((proj1(forallb_forall _ _))Params _(zip_shapes ps vs key v OK A))as K.
change(push_shape key(shape_of v)=true)in K;unfold push_shape in K;rewrite T in K;now apply bool_decide_spec in K.
Qed.

Definition decoder_parser_sites {F}(en:state 64 F) addr:=
(forall x,reached decoder_body en allocate_and_save x ->msg_scratch_avoids x addr) /\
(forall a e u dst v,List.In(Store a e)slice_stores ->reached decoder_body en(Store a e)u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)).
Theorem decoder_parser_sites_sound {F}(en:state 64 F) addr:
code en=guest_table ->decoder_parser_sites en addr ->rlp_writes_miss en addr.
Proof.
intros C [Room Slices];apply(decoder_parser_stores en addr C);[|exact Slices].
intros x At;split;[exact(decoder_push_shapes en x C At)|exact(Room x At)].
Qed.
End Qz1fd5.

Module Qz1fd6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz16 Qz4f Qz126d Qz1010 Qz18b6 Qz32a Qz18 Qz5 Qz81 Qze1 Qz31e Qze3 Qz23 Qzff7 Qz2c8 Qz17a Qz2ac Qze79 Qz122a Qz1262 Qz12a6 Qz2f2 Qz197 Qz1e.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Definition slice_descriptor_store (q:prog 64):=match q with
|Store(Op Add(Var Local arr::_))e=>bool_decide(arr=strlit "arr") &&
match e with
|Var Local t=>bool_decide(t=strlit "total")
|Op Add[Var Local p;Var Local off]=>bool_decide(p=strlit "p") &&bool_decide(off=strlit "off")
|_=>false end
|_=>false end.
Definition descriptor_owner(d:funname*(list(varname*shape)*(prog 64*shape))):=
match collect_sites slice_descriptor_store(fst(snd(snd d)))with
|[]=>true|_=>bool_decide(fst d=strlit "rlp_list_to_slices")end.
Example descriptor_owners:forallb descriptor_owner(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem descriptor_store_misses_gap input ctxt initial k root en u de dv dst v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call(set_clock k initial)root en ->
mapped en ->collect_sites slice_descriptor_store root=[] ->
slice_descriptor_store(Store de dv)=true ->reached root en(Store de dv)u ->
eval u de=Some(ValWord dst) ->eval u dv=Some v ->scratchStart<=w2n addr ->
misses_words addr dst(flatten v).
Proof.
intros Decls Origin M NoneAtRoot Mark Hit D V Gap.
destruct(activation_split _ _ _ _ Hit)as[Inside|(site & s & f & args & b & ls & rt & At & Here & Entry & Inside)].
- pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ _ Inside Mark)as E;rewrite NoneAtRoot in E;contradiction.
- pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ _ Inside Mark)as InBody.
pose proof(path_code _ _ (proj1 M) _ _ At)as C;pose proof Entry as(vs & _ & Look & _).
unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP guest_table f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof((proj1(forallb_forall _ _))descriptor_owners _(guest_table_in f _ Fn))as Owner.
unfold descriptor_owner in Owner;cbn[fst snd]in Owner;destruct(collect_sites slice_descriptor_store body);[contradiction|].
apply bool_decide_spec in Owner;subst f;destruct sl_lookup as(rf & Lk).
destruct(entry2w s _ _ _ _ _ args body ls rt Lk C Entry)as(-> & P & Len & ->).
pose proof(reached_child _ _ _ _ _ _ At(enter_child _ _ _ _ _ _ _ Here Entry))as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(sl_store_bound _ u 0 P Len de dv dst v Me
ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(intros y shape0 argv tl st Within;
destruct(initialized_allocation_room input ctxt initial k y shape0 argv tl st Decls
(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ Re(lreach_reached _ _ _ _ Within))))
as(hp & Ptr & _ & Hi & _);exists hp;split;[exact Ptr|split;[lia|exact Hi]])
Inside D V)as(_ & Below & Scalar).
apply flatten_one;[exact Scalar|intro E;subst addr;change(w2n heap_limit)with scratchStart in Below;lia].
Qed.
End Qz1fd6.

Module Qz1fd7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz17b Qz5 Qz81 Qze1 Qze3 Qz31b Qz456 Qz458 Qzd0a Qz60f Qz2df Qz36d Qz318 Qz332 Qz459 Qz31e Qz45c.
Open Scope N_scope.
Import Qzd0b Qz6b4 Qzd08.
Import Qz52 Qzff6 Qz1e.
Definition parser_alloc_site(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example parser_outside_arena_writers:
forallb(excluded_entry parser_alloc_site arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem depth_parser_order {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->
reached depth_prepare en allocate_and_save st ->scratch_order cap(globals st).
Proof.
intros Code Init To.
assert(Prior:before_depth_marks en cap 0).
{ intros u sh tail At _;exact(depth_reached_order en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached depth_prepare en p s ->
(directly_safe p /\scratch_order cap(globals s)) \/excludes_site parser_alloc_site arena_family p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(path_code _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(arena_child_class _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(depth_child_order en cap 0 Code Prior _ _ _ _ Path Safe Range H (N.le_0_l _))].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body parser_alloc_site arena_family parser_outside_arena_writers _ _ _ _ _ _ C Enter (arena_writer_allowed f In)).
+ right;exact(exclusion_step parser_alloc_site arena_family parser_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_ & Good)|Bad];[exact Good|].
pose proof(excluded_reach _ _ parser_outside_arena_writers _ st _ st (path_code _ _ Code _ _ To) Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.
End Qz1fd7.

Module Qz1fd8.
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
Import Qz156 Qz1c6 Qz2ef Qz159 Qz12a6 Qz2f2 Qz4f Qz197 Qz1 Qz3 Qz5 Qz81 Qz31e Qze1 Qz48 Qz4d Qz40 Qz51 Qz1e Qz67.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qz1bc8 Qz4a Qzcf8 Qz17a Qz3de Qzcfc Qz23 Qz173 Qz150a.
Local Opaque guestAst guest_table.


Import lemmas.
Import Qz1bd4 Qz12a7 Qz1bd5 Qz1bd1 Qz622 Qze3 Qz1010 Qz1218 Qz11fd Qz11fb Qz1262 Qz1263.

Import Qz1bd6 Qz1bd7 Qz1bd8 Qz1bd3 Qzab1 Qzcf9 Qz6ac Qzaa7 Qzaa9 Qz2ac Qz2c8 Qz450 Qzaae Qzab0 Qz18.

Import Qz1bd9 Qz1bdc Qz1bd2.

Import Qz1bdd Qz126e Qz101e Qz1230.
Definition code_h_tail:=match code_root with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition code_eq_tail:=match code_h_tail with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition code_slice_tail:=match code_eq_tail with Seq(If _(DecCall _ _ _ _ tail)_)_=>tail|_=>Skip end.
Definition code_account_tail:=match code_eq_tail with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition code_offset (k:varname)(i:N):exp 64:=Op asm.Add[Var Local k;Const(n2w i)].
Lemma code_offset_dst {F}(s:state 64 F) k i hp dst:has_word s k hp ->
eval s(code_offset k i)=Some(ValWord dst) ->dst=(hp+n2w i)%w.
Proof. intros H E;cbn[code_offset eval extra.OPT_MMAP]in E;rewrite H in E;cbn in E;
rewrite (proj1 WORD_ADD_0)in E;now injection E. Qed.

Theorem set_code_lexical_store input ctxt s0 k en u de dv dst v addr src n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start code_root en ->has_word en(strlit "code")src ->has_word en(strlit "code_len")n ->
scratchStart<=w2n addr ->lreach code_root en(Store de dv)u ->eval u de=Some(ValWord dst) ->
eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros D start Origin Src Len High L Dest Value.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(SrcU:has_word u(strlit "code")src)by(unfold has_word;rewrite(lreach_lkeep (strlit "code") code_root en _ u eq_refl L);exact Src).
assert(LenU:has_word u(strlit "code_len")n)by(unfold has_word;rewrite(lreach_lkeep (strlit "code_len") code_root en _ u eq_refl L);exact Len).
change(lreach(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]code_h_tail)en(Store de dv)u)in L.
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(b & ls & rt & h & z & Entry & Run & Sh & Got & L)];[discriminate Eq|].
destruct(shape_word h Sh)as[hp ->].
set(x:=set_var(strlit "h")(ValWord hp)(set_locals(locals en)z))in *.
assert(HU:has_word u(strlit "h")hp).
{ unfold has_word;rewrite(lreach_lkeep (strlit "h") code_h_tail x _ u eq_refl L);unfold x;cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
assert(To:reached Qz1e.entry_call start code_h_tail x)by
exact(reached_child _ _ _ _ _ _ Origin(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh Got)).
cbn[code_h_tail code_root function_body guestFn_set_code]in L;fold code_eq_tail in L.
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(y & Hash & L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ To(seq_right_run _ _ _ _ Hash))as Mid.
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(b1 & ls1 & rt1 & eq & z1 & E1 & R1 & Sh1 & Got1 & L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Mid(continuation_run _ _ _ _ _ _ _ _ _ _ _ E1 R1 Sh1 Got1))as ToEq.
set(x1:=set_var(strlit "eq")eq(set_locals(locals y)z1))in *.
cbn[code_eq_tail code_h_tail code_root function_body guestFn_set_code]in L;fold code_slice_tail code_account_tail in L.
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(y2 & Cond & L)]];[discriminate Eq| |].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_left_run _ _ _))as IfAt.
apply lreach_if_inv in L;destruct L as[[Eq _]|(w & Guard & L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ IfAt(branch_run _ _ _ _ _ Guard))as Alloc.
destruct(negb(bool_decide(w=n2w 0)))eqn:Choose in Alloc,L;[|sfree L].
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(bs & lsl & rts & sl & zs & Es & Rs & _ & _ & L)];[discriminate Eq|].
destruct(bounded_heap_room x1(n2w 16)addr(path_code _ _ C0 _ _ Alloc)
(initialized_allocation_room input ctxt s0 k _ _ _ _ _ D Alloc)High _ _ _ _ _ Es Rs)
as(base & -> & Bound & Apart).
assert(Sl:has_word u(strlit "sl")base).
{ unfold has_word;rewrite(lreach_lkeep (strlit "sl") code_slice_tail _ _ u eq_refl L);
cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
unfold code_slice_tail in L;apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(y3 & _ & L)]];[discriminate Eq| |].
+ destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & _).
change(FLOOKUP(locals u)(strlit "sl")=Some(ValWord dst))in Dest;rewrite Sl in Dest;injection Dest as <-.
change(FLOOKUP(locals u)(strlit "code")=Some v)in Value;rewrite SrcU in Value;injection Value as <-.
apply flatten_one;[eexists;reflexivity|change(w2n(n2w 16:word 64))with 16 in Apart;intro E;subst;lia].
+ apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(last & _ & L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & _).
pose proof(code_offset_dst u _ 8 base dst Sl Dest)as ->.
change(FLOOKUP(locals u)(strlit "code_len")=Some v)in Value;rewrite LenU in Value;injection Value as <-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;change(w2n(n2w 16:word 64))with 16 in Bound,Apart;
rewrite frame_slot_offset in Apart by lia;lia].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_right_run _ _ _ _ Cond))as Acc.
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(ba & la & ra & va & za & Ea & Ra & Sha & Gota & L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Acc(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ea Ra Sha Gota))as Tail.
unfold code_account_tail in L;apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(after & Copy & L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Cp.
destruct(initialized_copy_local_account input ctxt s0 k (strlit "a") _ after addr D Cp
(path_code _ _ C0 _ _ Cp) High Copy)as(base & A & Bound & _).
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(last & _ & L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
pose proof(code_offset_dst _ _ 48 base dst A Dest)as ->.
change(FLOOKUP(locals after)(strlit "h")=Some v)in Value;rewrite HU in Value;injection Value as <-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;rewrite frame_slot_offset in High by(change scratchStart with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Qz1fd8.

Module Qz1fd9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fc3 Qz1fbc Qz1882 Qz1881 Qz6f8 Qz1874 Qz89d Qz1ba3 Qz1ed0 Qz1ecd Qz1fc7 Qz1bd8 Qz1ecf Qz1fcf Qz1fd0 Qz60b Qz1fc6 Qz1fd1 Qz1fcd Qz1898 Qz1959 Qz1fcc Qz1f7 Qz1f0 Qz1f1 Qz1e Qz208 Qz19fb Qz19fe Qz1454 Qzcb8 Qz8ad Qz450 Qz23 Qz18 Qz3 Qz5 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst baselineSubmission with_budget.
Import Qz31e Qz36d Qz172e Qz172f Qzab0 Qz60e Qzd4 Qz1e Qz1fd3 Qz1bd8 Qz1fc6 Qzcf7 Qzd04 Qz18b1 Qz4e8 Qz60b Qz8b1 Qz4a Qz610 Qzde Qz68 Qz378 Qz17a Qz477 Qze3 Qze1 Qz81 Qz1 Qz2c2 Qz2e5.
Import finite_map.
Import Qz1fd5 Qz1fd4 Qz1fd6 Qz52 Qzff6 Qz16 Qz32a Qzcf5 Qzbce Qz2ac.
Import Qz1fd7 Qzd08 Qz60f Qzbcf Qz173 Qz150a.
Example slice_descriptor_marks:forallb slice_descriptor_store slice_stores=true.
Proof. reflexivity. Qed.
Import Qz1bd9 Qz1bd6 Qz1bdd Qz1bd2 Qz1fd8.
Import Qz1d4e Qz1d50 Qz1d62 Qz1d61 Qz1270 Qz1dac Qz1bcd.
Definition authorization_writer_site {F} site f b (en:state 64 F) addr:=
f<>strlit "decode_account_from_leaf" ->if bool_decide(f=strlit "increment_nonce") then journal_table_layouts (function_body guestFn_increment_nonce) en
else if bool_decide(f=strlit "set_code") then journal_table_layouts code_root en
else if bool_decide(f=strlit "htab_set") then sender_setter site=false ->recipient_setter site=false ->exists hp r,set_ready en hp r
else if bool_decide(f=strlit "recover_authority") then True else table_writes_separate b en addr.

Lemma cursor_order_for {F}(start en:state 64 F) rec cap:
panSem.code start=guest_table ->reached Qz1e.entry_call start depth_prepare en ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=cap ->
scratch_order cap(globals en).
Proof.
intros C Depth Cur Bound;destruct(reached_depth_record_order _ _ C Depth)as(_ & actual & Name & fp & sp & Fp & Sp & Range).
rewrite Cur in Name;injection Name as <-;exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.

Theorem decoder_at_depth_writes input ctxt s0 k en site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start depth_prepare en ->reached depth_prepare en site s ->
calls_here site(strlit "decode_account_from_leaf")args ->Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
scratchStart<=w2n addr ->scratch_order(w2n addr)(globals en) ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Within Here Enter Floor Order.
pose proof(reached_trans _ _ _ _ _ _ Depth Within)as At.
apply(decoder_from_rlp_stores input ctxt s0 k site s args b ls rt addr D At Here Enter Floor).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(decoder_parser_sites_sound (set_locals ls(dec_clock s)) addr (proj1 Ms));split.
- intros x Push;pose proof Enter as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) decoder_code L)as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Within Here Enter)as Inside.
destruct(depth_parser_order en x (w2n addr)(Qze1.path_code _ _ (proj1 M) _ _ Depth) Order
(reached_trans _ _ _ _ _ _ Inside Push))as(fp & sp & Fp & Sp & Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|split;[lia|right;lia]]].
- intros de dv u dst val Listed Visit Dest Value.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) decoder_code L)as ->.
exact(descriptor_store_misses_gap input ctxt s0 k decoder_body (set_locals ls(dec_clock s)) u de dv dst val addr D
(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter) Ms
eq_refl ((proj1(forallb_forall _ _))slice_descriptor_marks _ Listed) Visit Dest Value Floor).
Qed.
Example nonce_declaration:FLOOKUP guest_table(strlit "increment_nonce")=
Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem authorization_writer_sound input ctxt s0 k en entry site s f args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start depth_prepare en ->reached depth_prepare en deleg_body entry ->reached deleg_body entry site s ->
calls_here site f args ->Qz81.entry_call s f args b ls rt ->
scratchStart<=w2n addr ->scratch_order(w2n addr)(globals en) ->
authorization_writer_site site f b (set_locals ls(dec_clock s))addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Deleg Local Here Enter High Order Sites.
pose proof(reached_trans _ _ _ _ _ _ Deleg Local)as Within.
destruct(decide(f=strlit "decode_account_from_leaf"))as[->|Diff].
{ exact(decoder_at_depth_writes input ctxt s0 k en site s args b ls rt addr D Depth Within Here Enter High Order). }
specialize(Sites Diff);assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as Root.
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Eq in Sites.
2:{ destruct(bool_decide(f=strlit "set_code"))eqn:Sc in Sites.
2:{ destruct(bool_decide(f=strlit "htab_set"))eqn:S in Sites.
2:{ destruct(bool_decide(f=strlit "recover_authority"))eqn:Rec in Sites;[|exact Sites].
apply bool_decide_spec in Rec;subst f;pose proof(reached_trans _ _ _ _ _ _ Root Local)as At.
assert(Fn:FLOOKUP guest_table(strlit "recover_authority")=Some([(strlit "auth",One)],(ra_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (Qze1.path_code _ _ C _ _ At) Fn Look)as ->.
exact(initialized_recovery_writes input ctxt s0 k _ addr D (entry_reached _ _ _ _ _ _ _ _ _ At Here Enter) High). }
apply bool_decide_spec in S;subst f;apply(initialized_high_insertion input ctxt s0 k s args b ls rt addr D Enter
(entry_reached _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root Local) Here Enter) High).
destruct(sender_setter site)eqn:Mark;[exact(sender_setter_ready input ctxt s0 k entry site s args b ls rt D Root Local Mark Here Enter)|].
destruct(recipient_setter site)eqn:Rec;[exact(recipient_setter_ready input ctxt s0 k entry site s args b ls rt D Root Local Rec Here Enter)|exact(Sites eq_refl eq_refl)]. }
apply bool_decide_spec in Sc;subst f.
destruct(delegation_set_code_entry entry s site args b ls rt
(Qze1.path_code _ _ C _ _ Root) Local Here Enter)as(-> & src & n & Src & Len & Small).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(code_update_writes input ctxt s0 k entry _ n addr D Root Inside Len Small High).
{ split;[exact(initialized_journal_sites input ctxt s0 k code_root _ addr D (reached_trans _ _ _ _ _ _ Root Inside) High Sites)|intros de dv u dst v;exact(set_code_lexical_store input ctxt s0 k _ u de dv dst v addr src n
D (reached_trans _ _ _ _ _ _ Root Inside) Src Len High)]. }
intros q u xs body loc sh Visit Call E.
exact(decoder_at_depth_writes input ctxt s0 k en q u xs body loc sh addr D Depth
(reached_trans _ _ _ _ _ _ Deleg(reached_trans _ _ _ _ _ _ Inside Visit)) Call E High Order). }
apply bool_decide_spec in Eq;subst f.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _
(Qze1.path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Root Local)) nonce_declaration L)as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(initialized_nonce_writes input ctxt s0 k _ addr D (reached_trans _ _ _ _ _ _ Root Inside) High).
apply(nonce_journal_writers input ctxt s0 k entry _ addr D Root Inside High
(initialized_journal_sites input ctxt s0 k (function_body guestFn_increment_nonce) _ addr D
(reached_trans _ _ _ _ _ _ Root Inside) High Sites)).
intros q u xs body loc sh Visit Call E.
exact(decoder_at_depth_writes input ctxt s0 k en q u xs body loc sh addr D Depth
(reached_trans _ _ _ _ _ _ Deleg(reached_trans _ _ _ _ _ _ Inside Visit)) Call E High Order).
Qed.
End Qz1fd9.

Module Qz1fda.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qz1f54 Qz1f55 Qzaaf Qz17c Qz3e4 Qz8b1 Qz55 Qzde Qz4e8 Qz1ed6 Qz1d65 Qz1d62 Qz1fd9 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qze3 Qz81 Qz31e Qze1 Qz1e Qzd04 Qz150a Qz1bd2 Qz1bd6 Qz18 Qz5 Qz3 Qz1bd9 Qz2ac Qz450 Qz23 Qz89d Qz173 Qz36d Qzd4 Qzaae Qz1dac Qz1bcd.
Open Scope N_scope.
Local Opaque evaluate.

Theorem layout_writer_sites {F}(en:state 64 F):
code en=guest_table ->journal_table_layouts deleg_body en ->
forall site s f args b ls rt,reached deleg_body en site s ->calls_here site f args ->
delegation_unproved f=true ->f<>strlit "keccak256" ->Qz81.entry_call s f args b ls rt ->
forall addr,authorization_writer_site site f b(set_locals ls(dec_clock s))addr.
Proof.
intros C Layout site s f args b ls rt Visit Here Class Diff Enter addr.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Inside.
assert(Child:journal_table_layouts b(set_locals ls(dec_clock s))).
{ intros q u g xs body loc sh L H K E;exact(Layout _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Inside L)H K E). }
unfold delegation_unproved in Class;apply existsb_exists in Class as(g & InG & Eq);apply bool_decide_spec in Eq;subst g.
cbn[List.map]in InG;destruct InG as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- intros _ _ _;exact(Layout site s _ args b ls rt Visit Here eq_refl Enter).
- intros _;exact Logic.I.
- intros _;destruct(delegation_set_code_entry _ _ _ _ _ _ _ C Visit Here Enter)as(-> & _);exact Child.
- intros _;pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _
(path_code _ _ C _ _ Visit) nonce_declaration L)as ->;exact Child.
- intros FalseEq;contradiction.
- contradiction.
Qed.

Import Qzd0d Qzd0b Qz63 Qzbcc.
End Qz1fda.

Module Qz1fdb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz4a Qz896 Qz1f54 Qz1d30 Qzf0d Qz32b Qz1da Qz17c Qzdbc Qz5d5 Qz899 Qzdbd Qzd4 Qz2ea Qz81 Qze1 Qz1e Qz55 Qz18 Qz5 Qz3 Qz2ac Qz3b4 Qzef Qz159 Qz50 Qz4f Qz23 Qz1.
Import Qz450 Qz897 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem opened_recipient_words input ctxt s0 k o ls rt t child (depth:state 64 HostMemory.HostMemory) lower msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start root_open o ->
Qz81.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->memory_globals depth=memory_globals t ->has_word o(strlit "msg")msg ->
depth_recipient_words o msg ->
gas_cell depth child 112=Word msg /\depth_recipient_words depth msg.
Proof.
intros D start U P Ro Enter Run Time Same Arg (key & hp & H & Sized & Base & End & Slot).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
set(en:=set_locals ls(dec_clock o))in *.
assert(V:reached Qz1e.entry_call start frame_open_body en).
{ eapply reached_child;[exact Ro|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
pose proof(opening_uses_clock en t _ Run)as Step.
destruct(opening_entry_arenas start en (lower+1) Map (declaration_base _ _ _ D) U P V ltac:(lia))
as(h & fp & sp & (Ptr & _) & _ & Cap & _).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord h))in Ptr.
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(opened_root_heap_words input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Arg ltac:(lia))as(Field & Keep).
assert(C:code o=guest_table)by exact(path_code Qz1e.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Ro).
pose proof(run_keeps_key _ _ opening_heap_table (frame_open_body,set_locals ls(dec_clock o)) C opening_heap_check _ t Run)as Heap.
assert(M:memory depth=memory t)by exact(f_equal fst Same).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
split;[unfold gas_cell;rewrite M;exact Field|].
exists key,hp;split;[unfold heap_ptr_at;rewrite G,Heap;exact H|].
split;[exact Sized|split;[exact Base|split;[exact End|]]].
unfold gas_cell;rewrite M,Keep;[exact Slot|].
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz1fdb.

Module Qz1fdc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz896 Qz1f54 Qz1d30 Qzf0d Qz32b Qz1da Qz17c Qzdbc Qz5d5 Qz899 Qzdbd Qzd4 Qz2ea Qz81 Qze1 Qz1e Qz55 Qz18 Qz5 Qz3 Qz2ac Qz3b4 Qzef Qz159 Qz50 Qz4f Qz23 Qz1.
Import Qz19b4 Qz382 Qz450 Qz4a1 Qz4a Qz3b8 Qzf7 Qzd75 Qzdbf Qz4a2 Qzd76 Qzdc3 Qz3ba Qz63 Qz4a6 Qz3b7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem system_route_open_empty input ctxt s0 k sc e w (o:state 64 HostMemory.HostMemory) msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start system_route sc ->lower<=clock sc ->has_word sc(strlit "m")msg ->
reached Qz1e.entry_call start route_body e ->has_word e(strlit "msg")msg ->memory_globals e=memory_globals sc ->
follows_route to_ordinary route_body e (plain_route(strlit "process_message")) w ->memory o=memory w ->
exists te,empty_message o msg te.
Proof.
intros D start U P Rc Time Mc Re Me Same Route MemO.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(system_message_target start sc msg lower M (declaration_base _ _ _ D) Rc U P Time Mc)as(ptr & _ & Region & Field).
destruct(system_message_authorization input ctxt s0 k sc msg lower D Rc U P Time Mc)as(te & _ & TEnd & MEnd & E & Z).
assert(Gl:globals e=globals sc)by exact(f_equal snd Same).
assert(Mem:memory e=memory sc)by exact(f_equal fst Same).
pose proof(region_globals sc e msg Gl Region)as Reg.
assert(C:code e=guest_table)by exact(path_code _ _ (proj1 M) _ _ Re).
change(follows_route(out_path++[seq_first;conditional_no])route_body e (plain_route(strlit "process_message"))w)in Route.
destruct(follows_app _ _ _ _ _ _ Route)as(r & mid & Pre & Tail).
assert(Cell:gas_cell e msg 24=Word ptr)by(unfold gas_cell;rewrite Mem;exact Field).
destruct(output_prefix_target e mid r msg ptr C Me Reg Cell Pre)as(-> & _).
pose proof(route_tail_state _ _ _ Tail)as ->.
destruct Reg as(hp & fp & sp & Ptr & Ord & Ext).
destruct(output_prefix_heap e mid route_site hp fp sp C Ptr Ord Pre)as(_ & _ & _ & Keep).
exists te;split;[exact MEnd|split;[exact TEnd|]].
split;unfold gas_cell;rewrite MemO,Keep,Mem;[exact E|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|exact Z|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qz1fdc.

Module Qz1fdd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz896 Qz1f54 Qz1d30 Qzf0d Qz32b Qz1da Qz17c Qzdbc Qz5d5 Qz899 Qzdbd Qzd4 Qz2ea Qz81 Qze1 Qz1e Qz55 Qz18 Qz5 Qz3 Qz2ac Qz3b4 Qzef Qz159 Qz50 Qz4f Qz23 Qz1.
Import Qz19b4 Qz450 Qz4a1 Qz4a Qz3b8 Qzf7 Qzd75 Qzdbf Qz4a2 Qzd76 Qzdc3 Qz3ba Qz63 Qz4a6 Qz3b7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1fdc Qz19ba Qz89a Qz966 Qz31b.
Definition ordinary_open_origin {F}(start o:state 64 F)msg:=exists en w,
reached process_body en root_open o /\memory_globals o=memory_globals w /\
((reached Qz1e.entry_call start create_route w /\has_word w(strlit "msg")msg /\reached create_route w process_body en) \/
(exists sc e,reached Qz1e.entry_call start invoke_message sc /\has_word sc(strlit "m")msg /\
reached invoke_message sc route_body e /\has_word e(strlit "msg")msg /\memory_globals e=memory_globals sc /\
follows_route to_ordinary route_body e(plain_route(strlit "process_message"))w /\
reached(plain_route(strlit "process_message"))w process_body en)).
Theorem root_open_recipient_origin input ctxt s0 k o msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start root_open o ->lower<=clock o ->has_word o(strlit "msg")msg ->
(exists te,empty_message o msg te) \/ordinary_open_origin start o msg.
Proof.
intros D start U P Ro Time Omsg.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(reached_root_message_path start o msg C Ro Omsg)as(en & Ren & Men & Gen & Path).
destruct(recover_caller_path _ _ _ _ _ start en process_callers C Ren)as(site & w & m & I & Rw & Mw & Me & Gw & Pw).
unfold has_word in Me,Men;rewrite Men in Me;injection Me as <-.
assert(Data:memory_globals o=memory_globals w)by exact(eq_trans Gen Gw).
destruct I as[<-|[<-|[]]];[right;exists en,w;split;[exact Path|split;[exact Data|left;auto]]|].
destruct(recover_route _ _ _ _ start w ordinary_route_checked C Rw)as(e & Re & Route).
destruct(recover_caller_path _ _ _ _ _ start e route_callers C Re)as(c & sc & m & I & Rc & Mc & Msg & Gc & Pc).
pose proof(routed_local _ _ _ _ (strlit "msg") e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(path_code _ _ C _ _ Re)Route)as L.
unfold has_word in Mw,Msg;rewrite Mw,Msg in L;injection L as ->.
destruct I as[<-|[<-|[]]].
- left;apply(system_route_open_empty input ctxt s0 k sc e w o _ lower D U P Rc);[|exact Mc|exact Re|exact Msg|exact Gc|exact Route|exact(f_equal fst Data)].
pose proof(lexical_reached _ _ _ _ _ _ _ (reached_root _ _)Route)as Steps.
pose proof(path_clock_bound _ _ _ _ Pc);pose proof(path_clock_bound _ _ _ _ Steps);
pose proof(path_clock_bound _ _ _ _ Pw);pose proof(path_clock_bound _ _ _ _ Path);lia.
- right;exists en,w;split;[exact Path|split;[exact Data|right;exists sc,e;auto 8]].
Qed.
End Qz1fdd.

Module Qz1fde.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz4a Qz896 Qz1f54 Qz1d30 Qzf0d Qz32b Qz1da Qz17c Qzdbc Qz5d5 Qz899 Qzdbd Qzd4 Qz2ea Qz81 Qze1 Qz1e Qz55 Qz18 Qz5 Qz3 Qz2ac Qz3b4 Qzef Qz159 Qz50 Qz4f Qz23 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1fdb Qz8af Qz36d Qz31b Qz8b1 Qz3e4 Qzaaf Qze34.
Import Qz1fdd Qz897.
Definition ordinary_open_recipients {F}(start:state 64 F)lower:=forall o msg,
reached Qz1e.entry_call start root_open o ->lower<=clock o ->has_word o(strlit "msg")msg ->
ordinary_open_origin start o msg ->(exists te,empty_message o msg te) \/depth_recipient_words o msg.
End Qz1fde.

Module Qz1fdf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz1e Qz36d Qz6b4 Qz327 Qz32b Qz31f Qz8aa Qze1 Qz31e Qz32a Qz318 Qz2ea Qz1da Qz173 Qz896.
Import Qzd08 Qz55 Qz54 Qze3 Qz18.
Local Opaque evaluate guest_table guestAst.
Lemma returned_snapshot_data {F}(s t:state 64 F) v:evaluate(snapshot_body,s)=(Some(panSem.Return v),t) ->memory_globals t=memory_globals s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.
Theorem depth_preparation_origin {F}(start en:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start depth_prepare en ->
exists prep,reached Qz1e.entry_call start preparation prep /\reached preparation prep depth_prepare en /\
memory_globals en=memory_globals prep.
Proof.
intros C Site;destruct depth_origins as((D & P) & Only).
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start en depth_prepare C eq_refl eq_refl Site eq_refl)
as(p & s & Seen & Edge & [Bad|(f & xs & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
assert(Inv:invokes_depth p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name).
pose proof(reached_selected _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_ & _ & _ & _ & A & B & D1 & E & G).
destruct(recover_sole_parent _ _ _ _ _ A C Seen eq_refl)as(u5 & P5 & X5).
destruct(recover_sole_parent _ _ _ _ _ B C P5 eq_refl)as(u6 & P6 & X6).
destruct(recover_sole_parent _ _ _ _ _ D1 C P6 eq_refl)as(u7 & P7 & X7).
destruct(recover_sole_parent _ _ _ _ _ E C P7 eq_refl)as(u8 & P8 & X8).
exists u8;split;[exact P8|split].
- refine(reached_child _ _ _ _ _ _ _ Edge).
refine(reached_child _ _ _ _ _ _ _ X5).
refine(reached_child _ _ _ _ _ _ _ X6).
refine(reached_child _ _ _ _ _ _ _ X7).
exact(reached_child _ _ _ _ _ _ (reached_root _ _) X8).
- assert(G5:memory_globals s=memory_globals u5)by(unfold error_binding in X5;inversion X5;subst;reflexivity).
assert(G6:memory_globals u5=memory_globals u6)by(unfold reservoir_binding in X6;inversion X6;subst;reflexivity).
assert(G7:memory_globals u6=memory_globals u7).
{ pose proof(path_code _ _ C _ _ P7) as Cu.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One)))by(vm_compute;reflexivity).
unfold snapshot_arm in X7;inversion X7;subst;
match goal with En:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(returned_snapshot_data _ _ _ H)end. }
assert(G8:memory_globals u7=memory_globals u8)by(inversion X8;subst;reflexivity).
change(memory_globals s=memory_globals u8);now rewrite G5,G6,G7,G8.
Qed.
End Qz1fdf.

Module Qz1fe0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz4a Qz896 Qz1f54 Qz1d30 Qzf0d Qz32b Qz1da Qz17c Qzdbc Qz5d5 Qz899 Qzdbd Qzd4 Qz2ea Qz81 Qze1 Qz1e Qz55 Qz18 Qz5 Qz3 Qz2ac Qz3b4 Qzef Qz159 Qz50 Qz4f Qz23 Qz1.
Import Qz450 Qz897 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1fdf Qz8aa Qz3b6 Qz36d Qz19ae Qz1d2a.
Theorem preparation_returned_open {F}(start prep:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start preparation prep ->
exists o ls rt child t msg,
reached Qz1e.entry_call start root_open o /\
Qz81.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]frame_open_body ls rt /\
evaluate(frame_open_body,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\has_word o(strlit "msg")msg.
Proof.
intros C P.
destruct preparation_origins as(_ & Mid & Upper);destruct checked_child_restore_parents as(_ & _ & _ & _ & _ & _ & _ & _ & First).
destruct(recover_sole_parent _ _ _ _ _ First C P eq_refl)as(v & Pv & Ev).
unfold Qz32b.after_open_site in Ev;inversion Ev;subst.
destruct(recover_sole_parent _ _ _ _ _ Mid C Pv eq_refl)as(w & Pw & Ew).
unfold root_open_cont in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as <- end.
destruct(recover_sole_parent _ _ _ _ _ Upper C Pw eq_refl)as(o & Ro & Edge).
pose proof(path_code _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;
match goal with Ent:Qz81.entry_call o _ _ ?b ?ls ?rt |- _=>destruct(frame_open_entry o b ls rt Co Ent)as(Eb & msg & Msg) end.
- exfalso;assert(Mk:open_cont_mark root_open_cont=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One |- _=>destruct(shaped_one v Sh)as(child & ->) end.
match goal with E:evaluate(frame_open_body,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:Qz81.entry_call o _ _ _ ?ls ?rt |- _=>
exists o,ls,rt,child,z,msg end.
split;[exact Ro|split;[assumption|split;[assumption|auto]]].
Qed.
End Qz1fe0.

Module Qz1fe1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz4a Qz896 Qz1f54 Qz1d30 Qzf0d Qz32b Qz1da Qz17c Qzdbc Qz5d5 Qz899 Qzdbd Qzd4 Qz2ea Qz81 Qze1 Qz1e Qz55 Qz18 Qz5 Qz3 Qz2ac Qz3b4 Qzef Qz159 Qz50 Qz4f Qz23 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1fdb Qz8af Qz36d Qz31b Qz8b1 Qz3e4 Qzaaf Qze34.
Import Qz1fdd Qz897.
Import Qz1fde Qz1fe0.
Theorem prepared_positive_recipient input ctxt s0 k prep (depth:state 64 HostMemory.HostMemory) lower ev msg te count:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
ordinary_open_recipients start(lower+1) ->reached Qz1e.entry_call start preparation prep ->lower<=clock prep ->memory_globals depth=memory_globals prep ->
active_child depth ev ->gas_cell depth ev 112=Word msg ->gas_cell depth msg 8=Word te ->
gas_cell depth te 152=Word count ->count<>n2w 0 ->depth_recipient_words depth msg.
Proof.
intros D start U P Cases At Time Same Active Message Env Count Pos.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(preparation_returned_open start prep C At)as(o & ls & rt & child & t & m & Ro & Enter & Run & -> & Named).
change(lower<=clock t)in Time;rename Time into T.
change(memory_globals depth=memory_globals t)in Same.
destruct(opened_root_layout input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_ & _ & Ev & _).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
unfold active_child in Active;rewrite G,Ev in Active;injection Active as <-.
pose proof(opening_uses_clock _ _ _ Run)as Step.
change(clock t<clock o-1)in Step.
assert(To:lower+1<=clock o)by lia.
assert(Choice:(exists env,empty_message o m env) \/depth_recipient_words o m).
{ destruct(root_open_recipient_origin input ctxt s0 k o m (lower+1) D U P Ro To Named)as[Empty|Ordinary];[now left|exact(Cases o m Ro To Named Ordinary)]. }
destruct Choice as[(env & Empty)|Recipient].
- destruct(opened_system_environment input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T m env Named Empty)
as(Link & _ & _ & E & Z).
assert(M:memory depth=memory t)by exact(f_equal fst Same).
unfold gas_cell in Message,Env,Count;rewrite M in Message,Env,Count.
unfold gas_cell in Link,E,Z;rewrite Link in Message;injection Message as <-.
rewrite E in Env;injection Env as <-;rewrite Z in Count;injection Count as <-;contradiction.
- destruct(opened_recipient_words input ctxt s0 k o ls rt t child depth lower m
D U P Ro Enter Run T Same Named Recipient)as(Link & Words).
rewrite Link in Message;injection Message as <-;exact Words.
Qed.
End Qz1fe1.

Module Qz1fe2.
Import Base.
Import words.
Import panSem.
Import Qzd4 Qz673 Qzf0d.

Definition message_sender_region {F}(s:state 64 F)(bs tx msg fence first:word 64):Prop:=
exists from (regions:word 64->N->Prop),gas_cell s msg 16=Word from /\owned_query 20 regions from /\
runtime_tables_owning s bs tx msg fence first regions.

Import Qzddd Qz159 Qz15b0 Qz4a.
Open Scope N_scope.

Lemma message_sender_older {F}(s t:state 64 F)bs tx msg fence first h top:
message_sender_region s bs tx msg fence first ->table_heap_frame s t h top ->
w2n msg+176<=w2n h ->message_sender_region t bs tx msg fence first.
Proof.
intros(sender & regions & Cell & Query & Group) Frame Limit.
pose proof Group as(h0 & os & fs & ws & H0 & A & _).
pose proof(eq_trans(eq_sym H0)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as <-.
exists sender,regions;split.
- unfold gas_cell;rewrite(table_older_words _ _ _ _ Frame);[exact Cell|rewrite frame_slot_offset by(pose proof(w2n_lt h0);lia);lia].
- split;[exact Query|exact(reserved_tables_across_older_frame s t bs tx msg fence first h0 top regions Group H0
(table_heap_after _ _ _ _ Frame) (table_heap_aligned _ _ _ _ Frame) (table_heap_span _ _ _ _ Frame) (table_block_pointer _ _ _ _ Frame)
(table_transaction_pointer _ _ _ _ Frame)(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_older_words _ _ _ _ Frame))].
Qed.
End Qz1fe2.

Module Qz1fe3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz1e07 Qz15e4 Qz118e Qzddb Qzd64 Qz8b7 Qz118b Qz1393 Qz44f Qz159 Qz5fa Qz1e Qz81 Qzf7 Qz382 Qz175 Qze3 Qz63 Qz31b Qz5d5 Qz107e Qz1 Qz5 Qz3 Qz18 Qz23 Qze1 Qz2ac.
Open Scope N_scope.




Import Qz1051 Qz1e08.
Import Qz784 Qz19d1 Qz19d2 Qz1e06 Qzd4 Qz4f.
Definition environment_input_recipient {F}(e:state 64 F)(bs:word 64):=
exists tx key,has_word e(strlit "tx")tx /\gas_cell e tx 152=panSem.Word key /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n bs).

Lemma warmed_input_recipient {F}(e site:state 64 F) msg bs:
warmed_recipient site msg(environment_recipient_value e) ->
environment_input_recipient e bs ->
warmed_recipient site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key /\w2n key+20<=w2n bs).
Proof.
intros(key & Target & Dest & Safe & FromTx)(tx & actual & Named & Cell & Range).
specialize(FromTx tx Named);rewrite Cell in FromTx;injection FromTx as <-.
exists actual;split;[exact Target|split;[exact Dest|]];destruct Range as[Zero|Range];[now left|].
destruct Safe as[Zero|Low];[now left|right;lia].
Qed.

Import Qz1e5d Qz1620 Qzd66 Qzd65.
Import Qzdbd Qzd4.
Import Qz1fe2.
Definition warmed_catalog_range {F}(start site:state 64 F) bo arr pl rows n bs c protected:=
exists tx log buf directory floor fence e,
reached Qz1e.entry_call start environment_allocation e /\reached environment_allocation e invoke_message site /\heap_ptr_at e fence /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)builder_key=Some(ValWord buf) /\
w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
active_block_transaction_tables site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before site bs pl rows n bo arr tx log buf c directory floor(w2n fence) /\
wrapper_scan_seed site bs pl rows n bo arr tx log buf c directory floor fence /\
(forall msg first,warmed_message_tables site msg fence first ->message_tables_owning site bs tx msg fence first
(with_receipt_region(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr) /\cold_message_rows site bs tx fence /\storage_before site tx fence) /\
exists msg first,has_word site(strlit "m")msg /\warmed_message_tables site msg fence first /\(exists gas,gas_cell site msg 40=Word gas /\w2n gas<=16777216) /\message_sender_region site bs tx msg fence first /\(gas_cell site msg 24=Word(n2w 0) ->empty_message site msg fence) /\warmed_recipient site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key /\w2n key+20<=w2n bs).

Lemma warmed_catalog_regular_cap {F}(start site:state 64 F)bo arr pl rows n bs c protected msg:
warmed_catalog_range start site bo arr pl rows n bs c protected ->has_word site(strlit "m")msg ->
exists gas,gas_cell site msg 40=Word gas /\w2n gas<=16777216.
Proof.
intros (tx & log & buf & dir & floor & fence & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & m & first & Named & _ & Cap & _) Ptr.
unfold has_word in Named,Ptr;rewrite Ptr in Named;injection Named as <-;exact Cap.
Qed.
End Qz1fe3.

Module Qz1fe4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz896 Qz1f54 Qz1d30 Qzf0d Qz32b Qz1da Qz17c Qzdbc Qz5d5 Qz899 Qzdbd Qzd4 Qz2ea Qz81 Qze1 Qz1e Qz55 Qz18 Qz5 Qz3 Qz2ac Qz3b4 Qzef Qz159 Qz50 Qz4f Qz23 Qz1.
Import Qz19b4 Qz382 Qz450 Qz4a1 Qz4a Qz3b8 Qzf7 Qzd75 Qzdbf Qz4a2 Qzd76 Qzdc3 Qz3ba Qz63 Qz4a6 Qz3b7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qze3 Qz382 Qz31b Qz8ae Qz776 Qz1fe3 Qz19d1 Qzd66 Qz19d2.
Local Lemma positive_source_key (key:word 64):sourceBase<=w2n key ->key<>n2w 0.
Proof. intros Low ->;vm_compute in Low;intuition congruence. Qed.

Theorem invoke_open_recipient {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start invoke_message sc ->lower<=clock sc ->has_word sc(strlit "m")msg ->
warmed_catalog_range start sc bo arr pl rows n bs c protected ->
reached invoke_message sc route_body e ->memory_globals e=memory_globals sc ->
follows_route to_ordinary route_body e(plain_route(strlit "process_message"))w ->memory_globals o=memory_globals w ->
(exists te,empty_message o msg te) \/depth_recipient_words o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out.
destruct Cat as(tx & log & buf & dir & floor & fence & anchor & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Install &
mv & first & Named & Warm & _ & _ & Empty & key & Target & (Dest & _) & Safe).
unfold has_word in Named,Mc;rewrite Mc in Named;injection Named as <-.
destruct(Install msg first Warm)as((top & old & fresh & warm & H & A & Cap & Bs & Tx & Fence & Msg & Top & _) & _).
assert(Reg:allocated_region sc msg).
{ apply(local_transaction_region_at_call start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply (paired_earlier_constructors start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(region_globals sc e msg (f_equal snd G0) Reg)as(hp & fp & sp & Ptr & Ord & Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold heap_ptr_at in H;rewrite Ge,H in He;injection He as <-.
assert(C:code e=guest_table)by exact(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(out_path++[seq_first;conditional_no])route_body e(plain_route(strlit "process_message"))w)in Route.
destruct(follows_app _ _ _ _ _ _ Route)as(r & mid & Pre & Tail).
destruct(output_prefix_slot e mid r C Pre)as(_ & ->).
pose proof(route_tail_state _ _ _ Tail)as ->.
destruct(output_prefix_heap e mid route_site top fp sp C Ptr Ord Pre)as(New & _ & Grow & Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
destruct Safe as[Zero|(Low & High)].
- left;rewrite Zero in Target;destruct(Empty Target)as(Sized & Gap & Link & Z).
exists fence;split;[exact Sized|split;[exact Gap|]];split;unfold gas_cell;rewrite Mo,Keep,Me;
[exact Link|rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia|exact Z|rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia].
- assert(Ne:key<>n2w 0)by exact(positive_source_key key Low).
right;exists key,(heap_next top(n2w 96));split;[unfold heap_ptr_at;rewrite Go;exact(proj1 New)|].
split;[lia|split;[exact Low|split;[lia|]]];unfold gas_cell;rewrite Mo,Keep,Me;[exact(Dest Ne)|].
rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia.
Qed.
End Qz1fe4.

Module Qz1fe5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz896 Qz1f54 Qz1d30 Qzf0d Qz32b Qz1da Qz17c Qzdbc Qz5d5 Qz899 Qzdbd Qzd4 Qz2ea Qz81 Qze1 Qz1e Qz55 Qz18 Qz5 Qz3 Qz2ac Qz3b4 Qzef Qz159 Qz50 Qz4f Qz23 Qz1.
Import Qz19b4 Qz382 Qz450 Qz4a1 Qz4a Qz3b8 Qzf7 Qzd75 Qzdbf Qz4a2 Qzd76 Qzdc3 Qz3ba Qz63 Qz4a6 Qz3b7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qze3 Qz382 Qz31b Qz8ae Qz776 Qz1fe3 Qz19d1 Qzd66 Qz19d2.

Import Qz1fe4 Qz1fde Qz1fdd Qz771.
Definition invocation_warming_catalogs {F}(start:state 64 F)lower:=forall sc,
reached Qz1e.entry_call start invoke_message sc ->lower<=clock sc ->
exists bo arr pl rows n bs c protected,warmed_catalog_range start sc bo arr pl rows n bs c protected.
Definition creation_authorization_environment {F}(start:state 64 F)lower:=forall w msg,
reached Qz1e.entry_call start create_route w ->lower<=clock w ->has_word w(strlit "msg")msg ->
(exists te,empty_message w msg te) \/depth_recipient_words w msg.
Lemma recipient_words_same {F}(s t:state 64 F)msg:
memory_globals t=memory_globals s ->depth_recipient_words s msg ->depth_recipient_words t msg.
Proof.
intros D (key & hp & H & Msg & Low & High & Slot).
exists key,hp;split;[unfold heap_ptr_at;rewrite(f_equal snd D:globals t=globals s);exact H|].
split;[exact Msg|split;[exact Low|split;[exact High|unfold gas_cell;rewrite(f_equal fst D:memory t=memory s);exact Slot]]].
Qed.
Theorem catalog_open_recipients {F}(start:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
invocation_warming_catalogs start lower ->creation_authorization_environment start lower ->ordinary_open_recipients start lower.
Proof.
intros M B U P Catalog Create o msg Ro Time Name (en & w & Path & Same & [Creation|Call]).
pose proof(path_clock_bound _ _ _ _ Path)as ToOpen.
- destruct Creation as(Rw & Mw & Pw);pose proof(path_clock_bound _ _ _ _ Pw).
destruct(Create w msg Rw ltac:(lia) Mw)as[(te & Empty)|Words].
+ left;exists te;unfold empty_message,gas_cell;rewrite(f_equal fst Same:memory o=memory w);exact Empty.
+ right;exact(recipient_words_same w o msg Same Words).
- destruct Call as(sc & e & Rc & Mc & Entry & Me & G & Route & Pw).
pose proof(path_clock_bound _ _ _ _ Path);pose proof(path_clock_bound _ _ _ _ Pw);
pose proof(lexical_clock _ _ _ _ _ Route);pose proof(path_clock_bound _ _ _ _ Entry).
assert(T:lower<=clock sc)by lia.
destruct(Catalog sc Rc T)as(bo & arr & pl & rows & n & bs & c & prot & Cat).
exact(invoke_open_recipient start sc e w o msg lower bo arr pl rows n bs c prot M B U P Rc T Mc Cat Entry G Route Same).
Qed.
End Qz1fe5.

Module Qz1fe6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qz1f54 Qz1f55 Qzaaf Qz17c Qz3e4 Qz8b1 Qz55 Qzde Qz4e8 Qz1ed6 Qz1d65 Qz1d62 Qz1fd9 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qze3 Qz81 Qz31e Qze1 Qz1e Qzd04 Qz150a Qz1bd2 Qz1bd6 Qz18 Qz5 Qz3 Qz1bd9 Qz2ac Qz450 Qz23 Qz89d Qz173 Qz36d Qzd4 Qzaae Qz1dac Qz1bcd.
Open Scope N_scope.
Local Opaque evaluate.

Import Qzd0d Qz63 Qzbcc Qz1fda Qz17a Qz1bd8 Qz18b1 Qz1f54 Qz60f Qz4e8 Qzd04 Qzcf8 Qzcf9 Qz18b0.
Import Qz1da Qz2ea Qz5d5 Qz899 Qz1fe1 Qz1fde Qz1fe5.
Definition depth_authorizations {F}(en:state 64 F):=forall ev msg te count,
active_child en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->gas_cell en msg 8=panSem.Word te ->
gas_cell en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,
reached depth_prepare en deleg_body entry ->depth_recipient_words en msg /\authorization_source_rows entry.
End Qz1fe6.

Module Qz1fe7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz4a Qz1022 Qzc14 Qz1233 Qz1210 Qz3e4 Qz17c Qzde Qze7a Qze78 Qz81 Qze1 Qz5 Qz3 Qz1024 Qz1238 Qz1010 Qz17a Qze79 Qze7d Qz1232 Qz17b Qz31e.

Open Scope N_scope.

(* Check the entire width of each ev-relative store against the access handles
   and the operand-stack base, height and capacity. Local declarations determine aggregate widths. *)
Fixpoint ev_stores_avoid_handles_buf (se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_handles_buf se a && ev_stores_avoid_handles_buf se b
|While _ b=>ev_stores_avoid_handles_buf se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_buf((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_buf(srem key se)b
|Store dst value=>match ev_offset dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((48<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma ev_stores_avoid_handles_step_buf {F} p(s:state 64 F) q u se:
ev_stores_avoid_handles_buf se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_handles_buf se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_buf]in Check.
- exists((x,sh)::se);split;[exact Check|exact(sok_cons _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(run_keeps_shapes(p,s)None u H (or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(run_keeps_shapes(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(sok_rem se s _ key Shape);intros x Apart.
rewrite set_var_key by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(sok_cons se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma ev_stores_avoid_handles_at_buf {F} root(start s:state 64 F) se p:
ev_stores_avoid_handles_buf se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_handles_buf se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path [se' [Ok Exact]] Edge];[exists se;auto|].
exact(ev_stores_avoid_handles_step_buf a u b t se' Ok Exact Edge).
Qed.

Theorem lexical_ev_store_avoids_handles_buf {F} root(start s:state 64 F) se dst value offset v:
ev_stores_avoid_handles_buf se root=true ->sok se start ->
lreach root start (Store dst value) s ->
ev_offset dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(ev_stores_avoid_handles_at_buf root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid_handles_buf]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(vsize_sound se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test; tauto.
Qed.
Local Example precompile_handle_table_buf:
forallb(fun item=>negb(precompile_reachable(fst item)) ||
ev_stores_avoid_handles_buf(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [precompile_reachable].
Local Lemma entered_handle_check_buf {F}(s:state 64 F) f args body ls rt:
code s=guest_table ->precompile_reachable f=true ->
Qz81.entry_call s f args body ls rt ->ev_stores_avoid_handles_buf(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_buf _
(Qze79.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import Qz1239 Qzfc0.
Theorem precompile_handle_store_buf {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev off:
code caller=guest_table ->portable_precompile f=true ->
Qz81.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->(off=24 \/ off=32 \/ off=40) ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words (ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(portable_precompile_keeps_active caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(ev_offset_eval u e offset ev dst Offset At Address).
assert (Safe : w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(activation_split body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p & s & g & actual & b & als & art & Site & Here & Call & Within)].
- exact(lexical_ev_store_avoids_handles_buf body(set_locals ls(dec_clock caller))u(params f)e value offset v
(entered_handle_check_buf caller f args body ls rt Code(portable_precompile_reachable f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=guest_table).
{ exact(path_code body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(portable_precompile_callees caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(lexical_ev_store_avoids_handles_buf b(set_locals als(dec_clock s))u(params g)e value offset v
(entered_handle_check_buf s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof (proj1 (proj2 Record)) as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply outside_misses; rewrite !frame_slot_offset by
(change (dimword 64) with 18446744073709551616; lia).
- change (dimword 64) with 18446744073709551616; lia.
- lia.
Qed.
End Qz1fe7.

Module Qz1fe8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1231 Qz1233 Qz1210 Qz3e4 Qz17c Qzde Qze7a Qze78 Qz81 Qze1 Qz5 Qz3 Qz1024 Qz1238 Qz1010 Qz17a Qze79 Qze7d Qz1232 Qz17b Qz31e.

Open Scope N_scope.

Import Qz123a Qz1239 Qz4a.
(* An observed word may be an access handle or an operand-stack field, or it
   may lie outside the active frame as in the original precompile summaries. *)
Import Qz1240 Qz1fe7.

(* The observed cells widened by the frame's memory buffer fields ev+24, ev+32 and ev+40. *)
Definition precompile_observed_cell_bf (ev a:word 64) :=
precompile_observed_cell ev a \/(exists off, (off=24 \/ off=32 \/ off=40) /\ a=(ev+n2w off)%w).

Theorem precompile_observed_store_bf {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz81.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->precompile_observed_cell_bf ev a ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr [Old|(i & Off & ->)] Offset Address Value.
- exact (precompile_observed_store caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Old Offset Address Value).
- exact (precompile_handle_store_buf caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem portable_precompile_observed_cell_bf {F}
summary (caller:state 64 F) f args body ls rt ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz81.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry (Store dst value) s ->
ev_offset dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry (StoreByte dst value) s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->calls_here site g actual ->summary g=true ->
Qz81.entry_call s g actual pc ls0 sh0 ->invocation_cell_post a s pc ls0) ->
invocation_cell_post a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(activation_keeps_cell summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(portable_precompile_handlers caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(ev_offset e)as[offset|]eqn:Place.
* exact(precompile_observed_store_bf caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active (act_reached _ _ _ _ _ _ _ At) Record Outside Place Address Value).
* apply misses_below.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.

Import Qz1232 Qz123b Qz1211 Qz123c Qz123d Qz123e Qze89 Qz2ec Qzde Qz17b Qz17a Qzfcf SiteEm Qz81 Qz5 Qz3.

Import Qz123f.
Local Example buffer_read_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem standard_helper_observed_cell_bf {F}(s:state 64 F) f args body ls rt ev a rs:
code s=guest_table ->standard_precompile_helper f=true ->
Qz81.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as [Old|(off & Handle & ->)].
{ exact (standard_helper_observed_cell s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
set (a := (ev+n2w off)%w) in *.
unfold standard_precompile_helper in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(heap_helper_keeps_cell s t f args body ls rt r Code Heap Entry Run a).
- apply(invocation_cell_from_stores s f args body ls rt a Code Entry).
exact(checked_scalar_writer_stores s f args body ls rt scratchStart rs
(memb_in _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply memb_in in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memzero_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memcpy_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(checked_buffer_read_effect s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ intros r t Run Flow.
refine(charge_gas_keeps_cell s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !frame_address in Eq
by (destruct Record as(_ & Room & _);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1fe8.

Module Qz1fe9.
Import Qz1240.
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
Import Qz1212 Qz122d Qz1960 Qz1211 Qz1024 Qz1220 Qz1249 Qz1210 Qz120d Qz1239 Qz123f Qz1241 Qz1232 Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qz18.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1963 Qz1fe8.
Local Example batch1_call_check_bf:
forallb(fun r=>checked_activation_calls isW1
(Qz1212.bodyof r)(rootS r)standard_precompile_helper)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check_bf:
checked_activation_calls isW3
(Qz1212.bodyof b2R)b2S standard_precompile_helper=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable_bf r:In r closed ->portable_precompile r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [b2S rootS].

Theorem initialized_batch1_whole_frame_observed_bf input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
invocation_cell_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable_bf r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_bf isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ [] scratchStart (Qz1212.bodyof r)en [] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(closed_chk r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(closed_fall r Batch)).
- exact(closed_byte r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz1212.bodyof r)en
(rootS r)standard_precompile_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check_bf r Batch)At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed_wcall r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell_bf s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.




Theorem initialized_batch4_whole_frame_observed_bf input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site b2R args ->
Qz81.entry_call caller b2R args(Qz1212.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
invocation_cell_post a caller(Qz1212.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:portable_precompile b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller b2R args
(Qz1212.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_bf isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qz1212.bodyof b2R)en
[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en (proj1 Map)Room)(okH4 _ _)(sok4 _)b4_fall).
- exact(closed4_byte scratchStart en (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW3 (Qz1212.bodyof b2R)en
b2S standard_precompile_helper b be p s f actual (proj1 Map)
batch4_call_check_bf At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed4_wcall scratchStart en (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell_bf s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Qz1fe9.

Module Qz1fea.
Import Qz1240.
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
Import Qz122c Qz1212 Qz1211 Qz1024 Qz1249 Qz1210 Qz120d Qz1239 Qz123f Qz1241 Qz1232 Qzde Qz1964 Qz1238 Qz1218 Qz318 Qze3 Qze89 Qz123e Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qz18 Qz378 Qze7a Qz17a Qzfcf SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1965 Qz1fe8 Qz1fe9.
Local Definition division_callers_bf f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store_bf (p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_bf:
forallb(excluded_entry byte_store_bf division_callers_bf)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper_bf f:=standard_precompile_helper f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_bf:
forallb(fun r=>checked_activation_calls isW1 (Qz1212.bodyof r)(rootS r)
signature_helper_bf)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable_bf r:In r closed2 ->portable_precompile r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rootS].
Local Opaque guest_table.

Theorem initialized_batch2_whole_frame_observed_bf input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed2 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
invocation_cell_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable_bf r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_bf isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ statT scratchStart (Qz1212.bodyof r)en [] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch (proj1 Map)Room)(okH2 _ _)(sok2 _)(c2_fall r Batch)).
- exact(closed2_byte r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz1212.bodyof r)en (rootS r)
signature_helper_bf b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold signature_helper_bf in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed2_wcall r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell_bf s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ apply bool_decide_spec in Div;subst f.
apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(ev_offset de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qz1212.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(precompile_observed_store_bf caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply misses_below.
pose proof(closed2_divmnu_stores r scratchStart en Batch (proj1 Map)scratch_word_bf
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store_bf division_callers_bf bd=true).
{ exact(excluded_body _ _ division_without_bytes_bf _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(excluded_reach _ _ division_without_bytes_bf bd(set_locals als(dec_clock s))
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
End Qz1fea.

Module Qz1feb.
Import Qz1240.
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
Import Qz122d Qz1212 Qz1211 Qz1024 Qz1249 Qz1210 Qz120d ShaEffect RmdEffect Qzaf9 Qzafc Qz1244 Qze89 Qz123e Qz1239 Qz1233 Qz123f Qz1241 Qz1232 Qzde Qze7a Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qz18 Qz4f Qz159 Qzfcf SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1962 Qz1fe8 Qz1fe9 Qz1fea.
Local Definition omitted3_bf := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_bf:
forallb(fun f=>standard_precompile_helper f || memb f omitted3_bf)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits_bf:
forallb(fun r=>forallb(fun f=>checked_activation_arguments isW3
(Qz1212.bodyof r)(rootS3 r) f (fun _=>false))omitted3_bf)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [rootS3].
Local Opaque guest_table.

Local Lemma batch3_helper_cases_bf f:isW3 f=true ->
standard_precompile_helper f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3_bf.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply memb_in in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_bf f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply memb_in;exact Other.
- apply memb_in in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable_bf r:In r closed3 ->portable_precompile r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_batch3_whole_frame_observed_bf input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed3 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
invocation_cell_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable_bf r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_bf isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(act_store isW3 wreq3 spT3 _ statT scratchStart (Qz1212.bodyof r)en [] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch (proj1 Map)Room)(okH3 _ _)(sok3 _)
(c3_fall r Batch)b be de dv s dst v At Raw Address Value).
- exact(closed3_byte r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
destruct(batch3_helper_cases_bf f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(closed3_wcall r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell_bf s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "sha256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(closed3_sha256_effect r scratchStart en Batch (proj1 Map)scratch_word_bf
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "ripemd160") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(closed3_ripemd160_effect r scratchStart en Batch (proj1 Map)scratch_word_bf
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_bf r Batch)as Check.
exact(Bool.diff_false_true(activation_arguments_sound isW3 (Qz1212.bodyof r)en
(rootS3 r) f (fun _=>false)b be p s actual (proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qz1feb.

Module Qz1fec.
Import Qz1240.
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
Import Qz1961 Qz1212 Qz122d Qz1211 Qz1024 Qz1221 Qz1969 Qz1210 Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qze3 Qz18 Qzfcf SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz196a Qz1fe8 Qz1fe9 Qz1fea Qz1feb.
Local Definition pairing_helper_bf f:=standard_precompile_helper f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_bf:
forallb(fun r=>checked_activation_calls isWB
(Qz1212.bodyof r)nSB pairing_helper_bf)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable_bf r:In r closed5 ->portable_precompile r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [nSB].
Local Opaque guest_table.

Local Lemma entered_equivalent_operands_bf {F}(s:state 64 F) f args body ls rt rewrite_arg:
Qz81.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
Qz81.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs & Args & Lookup & Tick) Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in *.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as <-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition inverse_summary_bf {F}(s:state 64 F) args body ls rt a:Prop:=
code s=guest_table -> Qz81.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.

Theorem initialized_batch5_whole_frame_observed_bf input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed5 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qz1212.bodyof r)en p s ->
calls_here p(strlit "fq12_inv")actual ->inverse_summary_bf s actual body als art a) ->
invocation_cell_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable_bf r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_batch5_layout input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Room:forall p s,reached(Qz1212.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(portable_precompile_observed_cell_bf isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts (fun g=>memb g nSB) statB scratchStart
(Qz1212.bodyof r)en [] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap
(b5_root r Batch)Room(okH5 _ _)(sok5 _)(b5_fall)).
- exact(closed5_byte r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWB _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWB (Qz1212.bodyof r)en nSB
pairing_helper_bf b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold pairing_helper_bf in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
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
exact(standard_helper_observed_cell_bf s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands_bf s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(initialized_bn_warm_call input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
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
End Qz1fec.

Module Qz1fed.
Import Qz1240.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1230 Qz122e Qz1212 Qz122d Qz1024 Qz1225 LinRel Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qzde Qz123b Qz123e Qze89 Qz4f2 Qz1249 Qz623 Qzbcd Qz81 Qz31e Qze1 Qz5 Qz3 Qz1e Qz18 Qzfcf SiteEm Qz1210 Qz1 Qz120d.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz124a Qz1fe8 Qz1fe9 Qz1fea Qz1feb Qz1fec.
Local Definition modular_helpers_bf f:=heap_helper f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_bf:
checked_activation_calls isWR (Qz1212.bodyof mR)rS modular_helpers_bf=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable_bf:portable_precompile mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word_bf:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl_bf:
FLOOKUP guest_table(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_bf:
FLOOKUP guest_table(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_bf:
FLOOKUP guest_table(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_bf:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_bf:
FLOOKUP guest_table(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(function_body guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rS].
Local Opaque guest_table.

Local Lemma evaluated_nth_bf {A B}(f:A->option B) xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as <-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as <-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room_bf {F}(s:state 64 F) args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
prel_holds scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth_bf _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth_bf _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(pvt_cons vs j 1%Z [] len AtL),pvt_nil in PV.
cbn[option_map]in PV;injection PV as <-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length_bf {A B}(f:A->option B) xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as <-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length_bf {F}(s:state 64 F) f params (vs:list(panSem.v 64)) body ls rt rt0:
code s=guest_table ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program & Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shape);apply bool_decide_spec in Shape.
symmetry;exact(rel_len _ _ Shape).
Qed.

Local Lemma entered_arguments_length_bf {F}(s:state 64 F) f args body ls rt params rt0:
code s=guest_table ->Qz81.entry_call s f args body ls rt ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick) Decl.
rewrite(mapped_argument_length_bf _ _ _ Args).
exact(entered_values_length_bf s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame_bf {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_bf s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_bf))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_bf eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] _ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_bf eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_room_bf s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
assert(Length:has_word (set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(memcpy_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word_bf;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame_bf {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_bf s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_bf))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_bf eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] _ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_bf eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_room_bf s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
refine(memzero_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_bf;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame_bf {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_bf s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_bf))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_bf eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_bf eq_refl eq_refl)
as(n & _ & EvalL & Size).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_bf eq_refl eq_refl)
as(total & _ & _ & Length).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_bf eq_refl eq_refl)
as(off & _ & _ & Offset).
pose proof(relative_argument_room_bf s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") _ _ ls rt r
Code buffer_quiet_bf Enter Run Flow)as(ret & ->).
pose proof scratch_word_bf as Narrow.
destruct(buffer_read_range (set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_ & Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition modexp_division_room_bf (vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition modular_division_memory_frame_bf {F}(a:word 64):Prop:=
forall(s:state 64 F) args vs body ls rt,
code s=guest_table ->
Qz81.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
modexp_division_room_bf vs scratchStart ->
invocation_cell_post a s body ls.

Theorem initialized_modexp_batch7_frame_observed_bf input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site mR args ->
Qz81.entry_call caller mR args(Qz1212.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
@modular_division_memory_frame_bf HostMemory.HostMemory a ->
invocation_cell_post a caller(Qz1212.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable_bf Here Entry)as(Map & Statics & _ & _ & Alloc).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_bf;lia).
refine(portable_precompile_observed_cell_bf isWR caller mR args _ ls rt ev a Code modular_portable_bf Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts (fun g=>memb g rS) statT retsR prelR prrR rrelR scratchStart
(Qz1212.bodyof mR)en [] [] ([],[]) Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(b7_fall)
retsR_sound rrelR_sound).
- exact(closed7_byte scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWR _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ en Code _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWR (Qz1212.bodyof mR)en rS
modular_helpers_bf b be p s f actual Code modular_helpers_checked_bf At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(closed7_wcall scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold modular_helpers_bf in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(heap_helper_keeps_cell s out f actual bd als art r Cs Heap Enter Run a).
+ apply memb_in in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(portable_precompile_keeps_active caller mR args _ ls rt ev Code modular_portable_bf Entry Active
_ _ AtSite)as Current.
exact(standard_helper_observed_cell_bf s (strlit "charge_gas") actual bd als art ev a [] Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
* exact(modular_buffer_frame_bf s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_copy_frame_bf s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_zero_frame_bf s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length_bf s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_bf))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(closed7_divmnu scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End Qz1fed.

Module Qz1fee.
Import Qz1240.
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
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz3e4 Qz17c Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qze3 Qz1024 Qz1218 Qz378 Qz473 Qzfcf SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1971 Qz1fe8 Qz1fe9 Qz1fea Qz1feb Qz1fec Qz1fed.
Local Definition dispatch_cases_bf:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_bf:
forallb(fun f=>memb f dispatch_cases_bf)portable_precompile_names=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases_bf f:portable_precompile f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold portable_precompile;rewrite existsb_exists;intros(g & In & Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(memb_in _ _ (proj1(forallb_forall _ _)portable_cases_checked_bf f In))as Cases.
unfold dispatch_cases_bf in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev_bf:leaves_active(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code_bf input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=guest_table.
Proof. intro D;change(code initial=guest_table);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque guest_table.

Theorem initialized_dispatch_keeps_observed_cell_bf input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz81.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame_bf HostMemory.HostMemory a ->
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code_bf input ctxt initial k Decls)as C0.
pose proof(path_code _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached Qz1e.entry_call(set_clock k initial)precompile_dispatch en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Code Entry dispatch_keeps_ev_bf)
as Preserve.
pose proof(dispatch_keeps_assertion en t r (word_points_to a(memory caller a)) Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached Qz1e.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) precompile_dispatch en
p s Code Preserve At));exact Active. }
pose proof(path_code precompile_dispatch en Code p s At)as Cs.
pose proof(Qz1218.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases_bf f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(initialized_batch1_whole_frame_observed_bf input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(initialized_batch2_whole_frame_observed_bf input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(initialized_batch3_whole_frame_observed_bf input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(initialized_batch4_whole_frame_observed_bf input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(initialized_batch5_whole_frame_observed_bf input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached Qz1e.entry_call (set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(initialized_inverse_invocation_frame input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(initialized_modexp_batch7_frame_observed_bf input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.




Import Qz197a Qz4a.
(* run_precompile keeps the frame's memory buffer fields ev+24, ev+32 and ev+40. *)
End Qz1fee.

Module Qz1fef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz173 Qz60c Qz479 Qz55 Qz3dc Qz4ac Qz1e Qz81 Qze1 Qz5 Qz3 Qz31e Qze3 Qz473 Qz477 Qz616 Qz1971 Qz197a Qzde Qz17c Qz3e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition dispatch_cell_callee f:=index_allow f ||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:invariant_check(read_only index_allow)dispatch_cell_callee prologue_dispatch=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz1240 Qz1fe8 Qz1fee.
Theorem initialized_prologue_dispatch_observed_bf input ctxt initial k mid ev a r last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial) prologue_dispatch mid ->
FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
scratchStart<=w2n a ->precompile_observed_cell_bf ev a ->
evaluate(prologue_dispatch,mid)=(r,last) ->launch_flow r ->
memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=guest_table)by(change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(path_code _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,memory_globals t=memory_globals s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:preserves_phrase prologue_dispatch mid P prologue_dispatch).
{ refine(invariant_check_sound _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(read_only_sound _ index_allow_sound p Q s t rr (path_code _ _ C _ _ At) E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=path_code _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+ destruct Enter as(vs & _ & L & _);rewrite Cs in L;apply(Same s t);[|exact H].
exact(index_allow_sound _ Read _ _ _ _ L (set_locals ls(dec_clock s)) t rr Cs Body).
+ apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP guest_table(strlit "run_precompile")=Some([(strlit "idx",One)],(precompile_dispatch,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:Qz81.entry_call s(strlit "run_precompile")args precompile_dispatch ls rt)by(exists vs;auto).
split.
* pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Cs Enter (eq_refl:leaves_active(strlit "run_precompile")=true))as B.
rewrite(run_keeps_key _ _ (proj1 active_writer_table) (_,set_locals ls(dec_clock s)) Cs B rr t Body);exact(proj1 H).
* rewrite(initialized_dispatch_keeps_observed_cell_bf input ctxt initial k p s args ls rt ev a rr t D
(reached_trans _ _ _ _ _ _ Site At) Here Enter (proj1 H) Record Floor Outside (modexp_division_frame a Floor) Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last (reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End Qz1fef.

Module Qz1ff0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz60c Qz479 Qz55 Qz3dc Qz4ac Qz1e Qz81 Qze1 Qz5 Qz3 Qz31e Qze3 Qz473 Qz477 Qz616 Qz1971 Qz197a Qzde Qz17c Qz3e4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8c Qze5f Qzd4 Qz1be9.
Local Opaque guestAst.
Import Qz1240 Qz1fe8 Qz1fef.
Theorem initialized_quiet_prologue_observed_bf input ctxt initial k en ev msg a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial) prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
scratchStart<=w2n a ->precompile_observed_cell_bf ev a ->
gas_cell en ev 112=panSem.Word msg ->quiet_transfer en msg ->
evaluate(prologue,en)=(r,t) ->finish_or_error r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=guest_table)by(change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(path_code _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(quiet_prologue_dispatch en t ev msg r C Active Ptr Quiet Good Run)as[(_ & Same)|(mid & last & Prefix & Msg & Same & Dispatch & End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(prologue_domains en t ev msg r Active Ptr Run Good)as(Domain & _).
pose proof(prologue_loads_message en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en (Seq prologue_prefix prologue_dispatch)(prologue_entry en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached Qz1e.entry_call(set_clock k initial)prologue_dispatch mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(initialized_prologue_dispatch_observed_bf input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow || contradiction.
Qed.
End Qz1ff0.

Module Qz1ff1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Qz1b72 Qz1aea Qz1b73 Qz1bb4 Qz1b9 Qz1bd Qz8c Qz1b3 Qz1b0 Qz1a9 Qz1b4 Qz2c Qz1ba8 Qz189e Qz1 Qz3 Qz5.
Open Scope N_scope.
Definition residual_byte_test x:=negb(x=?86) && negb(x=?87) &&
negb(existsb(N.eqb x)buffer_or_arithmetic_bytes) && negb(x=?81).
Definition funded_residual_bytes:=List.filter residual_byte_test remaining_bank_bytes.
Example funded_residual_bytes_checked:funded_residual_bytes=
[32;49;55;57;59;60;62;63;71;82;83;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold funded_residual_bytes;rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.

Definition residual_byte_fetch {F}(s:state 64 F):=exists pc (b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
List.In(w2n b)funded_residual_bytes.

Local Lemma residual_member (test bank:N->bool) x:
x<256 ->bank x=false ->test x=true ->
List.In x (List.filter test (List.map N.of_nat
(List.filter(fun i=>negb(bank(N.of_nat i)))opcode_bytes))).
Proof.
intros Range Bad Keep;apply filter_In;split;[|exact Keep].
apply in_map_iff;exists(N.to_nat x);split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;lia|now rewrite N2Nat.id,Bad].
Qed.

Lemma residual_fetched_byte {F}(s t:state 64 F) j:after_mload_cases s t j ->
cleanup_step s t j \/residual_byte_fetch s.
Proof.
intros([Clean|([Clean|(pc & b & Pc & Fetch & Bad & J & Ji)] & NoAr)] & [Clean0|NoLoad]);
try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
refine(residual_member residual_byte_test extended_bank_byte (w2n b) _ Bad _).
- exact(w2n_lt b).
- assert(A:existsb(N.eqb(w2n b))buffer_or_arithmetic_bytes=false).
{ destruct(existsb _ _)eqn:E;[|reflexivity];exfalso;apply NoAr.
apply existsb_exists in E as(v & Iv & Eq);apply N.eqb_eq in Eq;subst v;exists pc,b;auto. }
assert(L:w2n b<>81).
{ intro E;apply NoLoad;exists pc;split;[exact Pc|].
change(eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch.
now rewrite E in Fetch. }
apply N.eqb_neq in J,Ji,L;unfold residual_byte_test;now rewrite J,Ji,A,L.
Qed.
End Qz1ff1.

Module Qz1ff2.
Import Qzd4.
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
Import Qze5c Qz1870 Qz2e5 Qz3de Qz450 Qz326 Qz1da Qz1b4 Qz1b3.
Import Qz1881 Qz1874 Qzf Qzf46 Qz740.
Import Qz1898 Qz18a2 Qz171a Qz18a4 Qz1597 Qze93 Qz5f7 Qz63 Qz1880 Qz6b4 Qz189a Qz771 Qz36e Qz328 Qze6f Qz3d2 Qze34 Qz32b Qz51.
Import Qz18a5 Qzc Qz10 Qz8b4 Qze63 Qz3df Qz55 Qzd78 Qz8f Qz49f.
Import Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31b Qz479 Qz165f.
Import Qz1f53.
Import Qz1.
Import Qz1b61 Qz2c5 Qze86 Qz50 Qz4a Qz473 Qz2c2 Qz8b1 Qz1010 Qz186f Qze3 Qz718 Qze76 Qzf2.
Import Qz1b62 Qz1971 Qz1240 Qz616 Qz17c Qz3e4 Qz17a Qz1218.
Import Qz18ac Qz329 Qz173 Qz1b60 Qz1ec8.
Import Qz3c9.
Import Qzf56.
Import Qzd4 Qz3 Qz2ec Qzde Qz8c Qz197a Qz5d5 Qz3dc Qz1b5f Qz1ecd Qze1 Qz81 Qz54 Qz321 Qz3e2 Qz5 Qz1e Qz1732 Qz1872 Qz60e Qz1ece.
Import Qz18b1 Qz18b0 Qz60b Qz618 Qz36d Qz4e8 Qz172e Qz172f Qzd0e Qz18b3 Qzf1b Qz621 Qz18 Qz23 Qz2ac Qz31e Qz1ba3.
Import Qz8b3 Qze5f Qz1bea.
Import Qz18bd Qz60f.
Import Base.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Import extra.
Import Qz14f9 Qz12a1 Qze50.
Import Qz1ecd Qz18b3 Qz1ba3.
Import Qz1bd8 Qz1ecf Qzd04 Qzcf9 Qzcf8 Qz150a Qz17a Qzab0 Qzaaf Qzcf7 Qzaae Qz68 Qz450.

Import Qz1ed0.
Import Qz1fe6 Qz1872 Qz1871.
Import Qz123e Qz1b5e Qz18c0 Qz18bc Qz124a Qz2ec Qz60e Qz1232 Qze89 Qzfcf Qze78 Qz318 Qz1732 Qz18bf Qz5d5 Qz6f8 Qz321 Qz3e2 Qz60f Qz60b.
Import Qz54 Qz186f.
Import Qz172e Qz1010.
Import Qz195d Qz1b60 Qz1b5b Qz60d Qz172f Qz4a Qz18bd Qz8b1 Qz18.
Import Qz18ac Qz3c9 Qz2c2 Qzc14 Qz50 Qz8b8 Qzc.
Import Qz60c Qz479 Qz55 Qz3dc Qz4ac Qz1e Qz81 Qze1 Qz5 Qz3 Qz31e Qze3 Qz473 Qz477 Qz616 Qz1971 Qz197a Qzde Qz17c Qz3e4.
Import Qz8c Qze5f Qzd4 Qz1be9.
Import Qz1fe8 Qz1fef.
Import Qz1240.
Import list.
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz3e4 Qz17c Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qze3 Qz1024 Qz1218 Qz378 Qz473 Qzfcf SiteEm.
Import Qz1971 Qz1fe8 Qz1fe9 Qz1fea Qz1feb Qz1fec Qz1fed.
Import Qz197a Qz4a.
Import Qz1b5f Qz1b61 Qz1ff0 Qz1fee Qz18bd Qz1ed0 Qz1732 Qz172f Qz1f3e.

Import Qz18a5 Qz18ad.

Open Scope N_scope.

(* root_placement_from_fields with the start-call time bound at lower+1. *)
Theorem root_placement_from_fields1 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
(forall s t ev,reached Qz1e.entry_call start preparation s ->active_child s ev ->lower<=clock t ->
evaluate(preparation,s)=(None,t) ->operand_fields_preserved s t ev) ->
(forall s t ev,reached Qz1e.entry_call start process_launch_tail s ->active_child s ev ->lower+1<=clock t ->
evaluate(Qz321.start_call,s)=(None,t) ->operand_fields_preserved s t ev) ->
forall head,reached Qz1e.entry_call start driver head ->lower+1<=clock head ->root_operand_placement head.
Proof.
intros D start U P Prep Begin head At Time ev rec E Cur.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(timed_driver_startup_cutoff _ _ (proj1 M) At)as(x & y & Cl & Cy & Xt & Call & End).
destruct(timed_snapshot start x (proj1 M) Xt)as(post & z & T & Ready & Store & Eq & w & Snap).
destruct(timed_preparation_origin start post (proj1 M) Ready)as(open & s & op & fin & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Run).
assert(Site:reached Qz1e.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(initialized_preparation_operand_bank input ctxt s0 k lower s D U P Site ltac:(lia))
as(child & r & Fr & Lo & Gap & (Ev & R & Empty & Stack) & Bank).
pose proof(normal_preparation_keys s post(path_code _ _ (proj1 M) _ _ Site)Run)as Keys.
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
assert(Head:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals head)key=FLOOKUP(globals x)key).
{ intros key [->| ->];rewrite(f_equal snd End:globals head=globals y).
- exact(run_keeps_key _ _ (proj1 active_writer_table)(Qz321.start_call,x)(path_code _ _ (proj1 M) _ _ Xt) eq_refl _ _ Call).
- exact(run_keeps_key _ _ (proj2 active_writer_table)(Qz321.start_call,x)(path_code _ _ (proj1 M) _ _ Xt) eq_refl _ _ Call). }
unfold active_child in E,Ev;rewrite Head,KeysX,Ev in E by auto;injection E as <-.
rewrite Head,KeysX,R in Cur by auto;injection Cur as <-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval z _ r 24 Cz) (Snap:eval z (Var Local(strlit "snapshot"))=_) Store)as(_ & _ & Keep).
assert(Fields:operand_fields_preserved s head child).
{ intros a A;rewrite(f_equal fst End:memory head=memory y).
rewrite(Begin x y child Xt ltac:(unfold active_child;rewrite KeysX by auto;exact Ev) ltac:(lia) Call a A).
rewrite Keep;[rewrite(f_equal fst Eq:memory z=memory post);exact(Prep s post child Site Ev ltac:(lia) Run a A)|].
pose proof(proj2(operand_stack_field_offset child r a Fr Gap A))as Above.
intro Bad;subst a;rewrite frame_slot_offset in Above by(pose proof(w2n_lt child);lia);lia. }
destruct(driver_initial_cursor start head (proj1 M) At)as(r0 & R0 & fp & top & Fp & Top & Order).
rewrite Head,KeysX,R in R0 by auto;injection R0 as <-.
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head _ (prefix_entry head)))as Loop.
destruct(consumer_arenas start _ frame_loop (lower+1) M (declaration_base _ _ _ D) U P eq_refl Loop Time)
as(h & f & sp & (_ & Fp' & _) & _ & _ & Floor & _);change(FLOOKUP(globals head)(strlit "frame_mem_ptr")=Some(ValWord f))in Fp'.
rewrite Fp in Fp';injection Fp' as <-.
split.
- apply(placed_stack_from_fields s head child Stack Fields);exists fp,top;intuition lia.
- destruct Bank as(b & cap & top0 & B & C & _ & _ & Side).
exists b,cap,top;assert(W:forall i,List.In i [8;16;232] ->gas_cell head child i=gas_cell s child i)
by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia.
Qed.

(* Root operand placement from whole prologue runs instead of busy_operand_writers. *)



Import Qz18ae Qz18b3 Qz127b Qz3e3 Qz195d Qz12c1 Qze5c Qz12d3 Qz3c9.

(* Driver buffer placement from whole prologue runs instead of busy_buffer_writers. *)
End Qz1ff2.

Module Qz1ff3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fc3 Qz1fbc Qz1882 Qz1881 Qz6f8 Qz1874 Qz89d Qz1ba3 Qz1ed0 Qz1ecd Qz1fc7 Qz1bd8 Qz1ecf Qz1fcf Qz1fd0 Qz60b Qz1fc6 Qz1fd1 Qz1fcd Qz1898 Qz1959 Qz1fcc Qz1f7 Qz1f0 Qz1f1 Qz1e Qz208 Qz19fb Qz19fe Qz1454 Qzcb8 Qz8ad Qz450 Qz23 Qz18 Qz3 Qz5 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst baselineSubmission with_budget.
Import Relations.Relation_Operators.
Import Qzfb4 Qz1b13 Qzf46 Qz1fc6 Qz5d5 Qz6f8 Qz31b Qz189a Qzf47 Qz1b4 Qz1b3 Qz1 Qz8b1 Qz4a Qz6f5 Qz2e2 Qz1bd Qz3b9 Qze3 Qz2ac Qz1fce Qzd4 Qzf Qz2e5 Qz3de Qz1fc7 Qz3cf Qz2eb Qz1da.
Definition continuing_capacity_step {F}(x y:state 64 F):=
enters_loop frame_guard x=true /\ evaluate(frame_iteration,dec_clock x)=(None,y).
Definition capacity_crossing {F}(start target:state 64 F):=
exists head before after,reached Qz1e.entry_call start driver head /\Qzf46.driver_prefix head before /\
continuing_capacity_step before after /\enters_loop frame_guard after=true /\
31<=active_capacity before /\active_capacity after<31 /\
clos_refl_trans _ continuing_capacity_step after target.








Definition crossing_saturated_returns {F} root(start:state 64 F) credit:=forall s t b price n,
let e:=opcode_returned b price in
reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->event_step(dec_clock s)t e ->
unpriced_spill_case e ->gas_potential s n ->2^64<=n<=credit ->aligned_store_event s t ->
(exists ev,active_child s ev /\w2n(load_table(memory s)ev 64)=18446744073709551615) ->
store_extends_current_memory s b ->capacity_crossing start s ->exists m,gas_potential t m /\m<n.
End Qz1ff3.

Module Qz1ff4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1d68 Qzf0d Qz1542 Qz12ab Qz873 Qz874 Qz18b3 Qzf1b Qz81 Qz31e Qze1 Qz1e Qz621 Qzd65 Qz6aa Qz8c5 Qz6a5 Qz1 Qz184 Qzd4.
Open Scope N_scope.

Definition preparation_setter_rows {F}(start:state 64 F):=forall en site s xs b ls rt,
reached Qz1e.entry_call start dispatch_body en ->reached dispatch_body en site s ->
calls_here site(strlit "htab_set")xs ->Qz81.entry_call s(strlit "htab_set")xs b ls rt ->
let call:=set_locals ls(dec_clock s) in exists bs tx msg fence first owns,
runtime_tables_owning call bs tx msg fence first owns /\
(forall ev tab key,field_table_entry call warm_addresses ev tab key ->leaf_table_slot call msg 152 tab).

Theorem preparation_rows_supply_setters {F}(start:state 64 F):
preparation_setter_rows start ->reached_dispatch_setter_tables start.
Proof.
intros Rows en site s xs b ls rt Root Visit H E field h tab key At;right.
destruct(Rows en site s xs b ls rt Root Visit H E)as(bs & tx & msg & fence & first & owns & Tables & Address).
set(call:=set_locals ls(dec_clock s)) in *.
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
assert(Slot:runtime_catalog_slot call bs tx msg tab).
{ destruct field.
- destruct At as(G & Dom & Slot & _);rewrite B in G;injection G as <-.
exists bs,(block_rows++[account_index_table]),account_index_table;split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- destruct At as(G & Dom & Slot & _);rewrite T in G;injection G as <-.
exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- destruct At as(G & Dom & Slot & _);rewrite T in G;injection G as <-.
exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Address h tab key At)]]. }
destruct(catalog_slot_row call bs tx msg fence first owns tab Tables Slot)as(top & r & Ptr & Fit & Id & Ready & _).
exists top,r;auto.
Qed.
End Qz1ff4.

Module Qz1ff5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8af Qz18b1 Qz18ae Qzd04 Qz18b3 Qzde Qz1fc6 Qz1e Qz18 Qz3 Qz5 Qz81 Qz450 Qz23 Qz1 Qzd4 Qze3 Qz54 Qz3dc Qz618 Qz621 Qzaae Qzcf7 Qzab1 Qzab0 Qzaac Qz1bd7 Qz1bd3 Qzaa5 Qz870 Qzaa4 Qz31e Qzaa6 Qz610 Qz18ad Qz1bb4 Qz1ba3 Qz1bb7 Qz5d5 Qz1da Qz36d Qz17a Qz55 Qze1 Qzaaf Qzcf8 Qzcf9 Qz17c Qz3e4 Qz1bb3 Qz1b73.
Import Qz2ac Qz4a Qz150a Qz1fd9 Qz1bd8.
Open Scope N_scope.
Import Qz1fc7 Qz1fd9.
Import Qz61d Qz76 Qze34 Qz8b1 Qz897 Qz896 Qz8af Qzd0d Qz63 Qz8f2 Qzde Qz1f55 Qzd0e Qz2c2 Qz4e8 Qz1732 Qz899.
Example opening_arena_check:arena_check(add_arena_routine opening_routines(strlit "frame_new"))frame_open_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem preparation_depth_arenas {F}(start prep en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation prep ->lower<=clock prep ->memory_globals en=memory_globals prep ->guest_arenas en.
Proof.
intros M B U P Site Time Same.
destruct(preparation_open_field_path start prep (proj1 M)Site)as(op & z & msg & ret & Open & _ & _ & _ & Run & End & Clock).
pose proof(opening_uses_clock op z ret Run)as Tick.
pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Initial.
pose proof(arena_check_sound _ (extend_arena_env opening_routines (strlit "frame_new") opening_routines_arenas)
frame_open_body opening_arena_check op z _ (path_mapped _ _ _ _ M Open) Initial Run Logic.I)as Finish.
destruct Finish as(hp & fp & sp & Pointers & Place);exists hp,fp,sp;split;[|exact Place].
unfold arena_pointers;rewrite(f_equal snd Same:globals en=globals prep).
change(arena_pointers(state_frame prep)hp fp sp);rewrite End;exact Pointers.
Qed.
End Qz1ff5.

Module Qz1ff6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8af Qz18b1 Qz18ae Qzd04 Qz18b3 Qzde Qz1fc6 Qz1e Qz18 Qz3 Qz5 Qz81 Qz450 Qz23 Qz1 Qzd4 Qze3 Qz54 Qz3dc Qz618 Qz621 Qzaae Qzcf7 Qzab1 Qzab0 Qzaac Qz1bd7 Qz1bd3 Qzaa5 Qz870 Qzaa4 Qz31e Qzaa6 Qz610 Qz18ad Qz1bb4 Qz1ba3 Qz1bb7 Qz5d5 Qz1da Qz36d Qz17a Qz55 Qze1 Qzaaf Qzcf8 Qzcf9 Qz17c Qz3e4 Qz1bb3 Qz1b73.
Import Qz2ac Qz4a Qz150a Qz1fd9 Qz1bd8.
Open Scope N_scope.
Import Qz1fc7 Qz1fd9.
Import Qz61d Qz76 Qze34 Qz8b1 Qz897 Qz896 Qz8af Qzd0d Qz63 Qz8f2 Qzde Qz1f55 Qzd0e Qz2c2 Qz4e8 Qz1732 Qz899.
Example opening_arena_check:arena_check(add_arena_routine opening_routines(strlit "frame_new"))frame_open_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem preparation_depth_arenas {F}(start prep en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation prep ->lower<=clock prep ->memory_globals en=memory_globals prep ->guest_arenas en.
Proof.
intros M B U P Site Time Same.
destruct(preparation_open_field_path start prep (proj1 M)Site)as(op & z & msg & ret & Open & _ & _ & _ & Run & End & Clock).
pose proof(opening_uses_clock op z ret Run)as Tick.
pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Initial.
pose proof(arena_check_sound _ (extend_arena_env opening_routines (strlit "frame_new") opening_routines_arenas)
frame_open_body opening_arena_check op z _ (path_mapped _ _ _ _ M Open) Initial Run Logic.I)as Finish.
destruct Finish as(hp & fp & sp & Pointers & Place);exists hp,fp,sp;split;[|exact Place].
unfold arena_pointers;rewrite(f_equal snd Same:globals en=globals prep).
change(arena_pointers(state_frame prep)hp fp sp);rewrite End;exact Pointers.
Qed.

Import Qz1fe6.
End Qz1ff6.

Module Qz1ff7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz31e Qze1 Qz319 Qz458 Qz456 Qzd09 Qz61c Qz36d Qz2df ProtectedGlobal Qz31c Qz60f Qz1 Qz4e Qz8f Qz2ef Qz45c Qz45f Qz3e3 Qz318.
Import Qz17b Qze3 Qz31b Qzd0a Qz332 Qz459 Qze78 Qze81.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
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
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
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
Import Qz5d8 Qz5f6 Qz460.
Import SourceSemantics.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz18.
Import Qz63 Qz4f.
Import Qz2e1.
Import extra.
Import finite_map alist.
Import Qz81 Qze1.
Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz13d1 Qz1e Qzcc1 Qzcb8 Qz876.
Import Qz13d2.
Import Qz36d Qz1da.
Import Qz13d3 Qz327.
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51 Qz150.
Import Qzc Qz10 Qz17d Qz4d Qz184 Qzd4 Qz68 Qz185 Qz190 Qz191 Qz1a7 Qz18f Qz149.
Import Qz1a8 Qz2c Qz167 Qz18d Qz11.

Import Qze82 Qz5f7 Qz12f2 Qz142d Qz1a9 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* Sites that reset the frame pointer. *)
Definition fp_unsafe(p:prog 64):bool:=match p with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _ =>bool_decide(f=strlit "mem_init" \/ f=strlit "frame_mem_release")
|_=>false end.
(* Functions that may be entered below the opcode dispatch. *)
Definition fp_family:=outside_names(map strlit ["finish_child";"run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++Qz13d3.above_system).
Example fp_family_table:forallb(excluded_entry fp_unsafe fp_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fp_dispatch_root:excludes_site fp_unsafe fp_family frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

(* Allocator call sites see the guest arenas (paired source arena with the allocator observer). *)
Definition alloc_site(p:prog 64):bool:=match p with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _ =>bool_decide(f=strlit "frame_mem_alloc")
|_=>false end.
Example alloc_site_checks:
forallb(excluded_entry alloc_site arena_family)(functions guestAst)=true /\
forallb(excluded_entry alloc_site init_only)(functions guestAst)=true /\
excludes_site alloc_site init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem alloc_arenas {F}(s u:state 64 F) p lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call s lower ->saved_pair_words Qz1e.entry_call s lower ->
alloc_site p=true ->reached Qz1e.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
destruct alloc_site_checks as(A & B & C).
apply(paired_source_arena alloc_site s u p lower A B).
- reflexivity.
- reflexivity.
- exact C.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.

Definition fp_floor(floor:N)(gs:fmap mlstring(panSem.v 64)):=exists fp,FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\floor<=w2n fp.
Lemma fp_floor_same floor g h:FLOOKUP h(strlit "frame_mem_ptr")=FLOOKUP g(strlit "frame_mem_ptr") ->fp_floor floor g ->fp_floor floor h.
Proof. intros E(fp & Fp & L);exists fp;rewrite E;auto. Qed.
Lemma fp_floor_agrees floor g h:(forall k,List.In k arena_fields ->FLOOKUP h k=FLOOKUP g k) ->fp_floor floor g ->fp_floor floor h.
Proof. intros Eq;apply fp_floor_same,Eq;right;left;reflexivity. Qed.

Section FrameFloor.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=guest_table.
Hypothesis RootExcl:excludes_site fp_unsafe fp_family root=true.
Hypothesis RootSafe:directly_safe root.
Variable floor lower:N.
Hypothesis Arenas:forall p s args,reached root en p s ->calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s.
Lemma fp_no_reset(s:state 64 F) p f args:reached root en p s ->calls_here p f args ->f=strlit "mem_init" \/f=strlit "frame_mem_release" ->False.
Proof.
intros At Here Bad;pose proof(excluded_reach fp_unsafe fp_family fp_family_table root en p s Code RootExcl At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[fp_unsafe]in Good;
rewrite(proj2(bool_decide_spec _)Bad)in Good;discriminate Good.
Qed.
Lemma fp_writer_order p s q u:reached root en p s ->enters_arena_writer p s q u ->global_post(fp_floor floor)lower q u.
Proof.
intros Site(f & args & ls & sh & In & Here & Enter & ->)r t Run Ok Low Ord.
pose proof(path_code _ _ Code _ _ Site)as Cs;pose proof Enter as(vs & Args & Look & Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP guest_table f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold all_writer_exits in Ex;rewrite D in Ex;pose proof(writer_exit_sound _ false Ex _ _ _ Run)as Exit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock t<=clock s-1)in Tk.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(fp_floor_same floor(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold exception_fields in All;rewrite D in All;rewrite forallb_forall in All.
assert(A:List.In(strlit "frame_mem_ptr")arena_fields)by(right;left;reflexivity).
exact(before_exception_sound 8 _ _(All _ A)(set_locals ls(dec_clock s))t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(fp_no_reset s p _ args Site Here(or_introl eq_refl)).
- apply(fp_floor_same floor(globals s));[|exact Ord].
refine(routine_keeps_global_sound _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- apply(fp_floor_same floor(globals s));[|exact Ord].
refine(routine_keeps_global_sound _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized Look)as(n & _ & N & ->).
destruct(scratch_sized_return n(set_locals ls(dec_clock s))t v Cs N Run)as(old & low & S & Fp & Above & Room & _ & _ & G).
apply(fp_floor_same floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- destruct(unary_entry_value _ _ _ _ _ _ _ _ Qz8f.release_lookup Look)as(w & -> & W & ->).
destruct(release_result _ _ _ s t w v Look Run)as(G & _).
apply(fp_floor_same floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- assert(Dl:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dl Look)as(n & _ & Arg & ->).
destruct(Arenas p s args Site Here ltac:(lia))as(hp & fp & sp & (Hp & Fp & Sp) & (O1 & O2 & O3 & O4 & O5 & _)).
destruct(frame_allocation_end(set_locals ls(dec_clock s))t fp sp n v Cs Fp Sp O4 O5 Arg Run)as(_ & _ & G & Le & _).
destruct Ord as(fp0 & F0 & L0);change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0))in F0;rewrite Fp in F0;injection F0 as <-.
exists(heap_next fp n);rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[split;[reflexivity|lia]|exfalso;exact(Ne eq_refl)].
- exfalso;exact(fp_no_reset s p _ args Site Here(or_intror eq_refl)).
Qed.
Lemma fp_post x:reached root en(fst x)(snd x) ->directly_safe(fst x) ->global_post(fp_floor floor)lower(fst x)(snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(global_step_post arena_fields(fp_floor floor) _ lower p s(path_code _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply fp_floor_agrees;intros k In;apply Eq;exact In.
- intros q u Edge;destruct(arena_child_class p s q u Edge(path_code _ _ Code _ _ Site)Safe)as[Child|Writer].
+ exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+ exact(fp_writer_order _ _ _ _ Site Writer).
Qed.
Theorem fp_mono_run r t:evaluate(root,en)=(r,t) ->heap_resumes r ->lower<=clock t ->fp_floor floor(globals en) ->fp_floor floor(globals t).
Proof. intros Run Ok Low Init;exact(fp_post(root,en)(reached_root _ _)RootSafe r t Run Ok Low Init). Qed.
End FrameFloor.

Example dispatch_directly_safe:directly_safe frame_dispatch_call.
Proof. intros k In;vm_compute;reflexivity. Qed.

(* The opcode dispatch never lowers the frame pointer. *)
Theorem dispatch_fp_mono {F}(en t:state 64 F) floor lower r:
code en=guest_table ->
(forall p s args,reached frame_dispatch_call en p s ->calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s) ->
evaluate(frame_dispatch_call,en)=(r,t) ->heap_resumes r ->lower<=clock t ->fp_floor floor(globals en) ->fp_floor floor(globals t).
Proof.
intros C Ar;exact(fp_mono_run frame_dispatch_call en C fp_dispatch_root dispatch_directly_safe floor lower Ar r t).
Qed.
End Qz1ff7.

Module Qz1ff8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.
Import Qz1957 Qz1958 Qz60b Qz1874 Qz1882 Qz71b Qz86b Qz3d1.
Import panSem.
Import Qz6ed Qz6f5 Qz86b Qz71b Qz1374 Qz63 Qz6b4 Qz60f Qze6f Qz1597 Qzde Qz4a Qzd4 Qz3b9 Qz50 Qz54.
Import Qz1890 Qze93.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.


Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f.
Import Qz325.

Import Qz487 Qz1310 Qze6f Qz1303 Qz12fe Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qz46c Qz1b9.
Import Qz2b4 Qz46d Qzf0 Qze68 Qz477 Qz150 Qz1305 Qz478.
Import Qz1314.
Import Qz713 Qz492 Qz494 Qz48c Qz1316 Qz2dd.
Import Qz496 Qz17b Qz2b2 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz133b.
Import Qz133e Qz1347 Qz1348 Qze67 Qz133f.

Import Qz48a.

Import Qz4bf Qz4c4 Qz7.
Import Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz23 Qz2c4 Qz49e Qze4a.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.

Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qzfa2.

Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz12d4 Qz12d2 Qze70 Qz8c.
Import Qz12d5 Qz12d7.
Import Qz12d9 Qz4f.
Import Qz12da.
Import Qz189a Qz5d5 Qz31e Qz63 Qz2e5.
Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qz1b4 Qz60b Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582.
Import Qz1bb0 Qz1b73 Qz1b07 Qz127b.
Import Qz1bb3 Qzf47 Qz31b.
Import Qz1f4d Qz1bb4 Qzf46.
Import Qz189e.
Import Qz1959 Qz1957 Qz188f.
Import finite_map alist.
Import extra.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz2ac.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz63 Qz218 Qz278 Qz281 Qz285 Qz283.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz80 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Import Qz2ea Qz3c2 Qz3cf Qz3cb.
Import Qz3d1 Qzcb Qz107 Qz147 Qzb5.
Import Qz60a Qz469 Qz3e0.

Import Qz18b3 Qz18ae Qz1898 Qz1959 Qz1b72 Qz18ad Qz1ba3 Qz1374 Qz60b Qz23 Qz450 Qz1893 Qz1b73 Qz186f Qz1874.
Import Qz1bb1 Qz1bb2.
Import Qz1bb3.
Import Qz31e Qze1 Qz319 Qz458 Qz456 Qzd09 Qz61c Qz36d Qz2df ProtectedGlobal Qz31c Qz60f Qz45c Qz45f Qz3e3 Qz318.
Import Qz17b Qze3 Qz31b Qzd0a Qz332 Qz459 Qze78 Qze81.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import alist.
Import panProps.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qz455 Qz456 Qz458 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qz1b4.
Import Qz5d7 Qz32d Qz330.
Import Qz5d8 Qz5f6 Qz460.
Import Qzdd Qzef Qzd0 Qzed.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qzd1 Qzf4 Qz5c Qzf5.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.

Import Qz4f.
Import Qz2e1.
Import Qze1.
Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz13d1 Qz1e Qzcc1 Qzcb8 Qz876.
Import Qz13d2.
Import Qz36d Qz1da.
Import Qz13d3 Qz327.
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51.
Import Qzc Qz10 Qz17d Qz4d Qz184 Qzd4 Qz68 Qz185 Qz190 Qz191 Qz1a7 Qz18f Qz149.
Import Qz1a8 Qz2c Qz167 Qz18d Qz11.
Import Qze82 Qz12f2 Qz142d Qz459.
Import Qz1a9 Qz1ae Qzf0.
Import Qz1af Qz54.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz469.
Import Qz81 Qze3 Qz64 Qz150.
Import Qz470.
Import Qz5d5 Qz8b8 Qz63.

Import Qz1f4e Qz1ff7 Qz472 Qz5f7 Qz189a Qz46f.

Open Scope N_scope.
Local Opaque evaluate.

Lemma bb_tick {F}(start s:state 64 F):banked_buffer_head start s ->banked_buffer_head start(dec_clock s).
Proof.
intros(ev & rec & tail & root & stack & Live & Nest & Spill & L & Banks & Buf & Ch).
destruct(preserve_driver_chains start s(dec_clock s)root stack ev rec tail Nest Spill L
ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(Sp & La).
exists ev,rec,tail,root,stack;split;[exact Live|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Banks|split;[exact Buf|exact Ch]]]]]].
Qed.

(* A live driver iteration on the dispatch arm keeps banked_buffer_head; the finish arm, the placed buffer at y
   and the unplaced iterations are local callbacks. P2 (frame pointer monotonicity) is discharged here. *)




Import Qz12d5.
(* The dispatch arm with P1 discharged for checked, PUSH and SWAP opcodes; other opcodes keep the buffer by a local callback. *)
End Qz1ff8.

Module Qz1ff9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.
Import Qz1957 Qz1958 Qz60b Qz1874 Qz1882 Qz71b Qz86b Qz3d1.
Import panSem.
Import Qz6ed Qz6f5 Qz86b Qz71b Qz1374 Qz63 Qz6b4 Qz60f Qze6f Qz1597 Qzde Qz4a Qzd4 Qz3b9 Qz50 Qz54.
Import Qz1890 Qze93.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.


Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f.
Import Qz325.

Import Qz487 Qz1310 Qze6f Qz1303 Qz12fe Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qz46c Qz1b9.
Import Qz2b4 Qz46d Qzf0 Qze68 Qz477 Qz150 Qz1305 Qz478.
Import Qz1314.
Import Qz713 Qz492 Qz494 Qz48c Qz1316 Qz2dd.
Import Qz496 Qz17b Qz2b2 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz133b.
Import Qz133e Qz1347 Qz1348 Qze67 Qz133f.

Import Qz48a.

Import Qz4bf Qz4c4 Qz7.
Import Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz23 Qz2c4 Qz49e Qze4a.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.

Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qzfa2.

Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz12d4 Qz12d2 Qze70 Qz8c.
Import Qz12d5 Qz12d7.
Import Qz12d9 Qz4f.
Import Qz12da.
Import Qz189a Qz5d5 Qz31e Qz63 Qz2e5.
Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qz1b4 Qz60b Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582.
Import Qz1bb0 Qz1b73 Qz1b07 Qz127b.
Import Qz1bb3 Qzf47 Qz31b.
Import Qz1f4d Qz1bb4 Qzf46.
Import Qz189e.
Import Qz1959 Qz1957 Qz188f.
Import finite_map alist.
Import extra.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz2ac.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz63 Qz218 Qz278 Qz281 Qz285 Qz283.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz80 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Import Qz2ea Qz3c2 Qz3cf Qz3cb.
Import Qz3d1 Qzcb Qz107 Qz147 Qzb5.
Import Qz60a Qz469 Qz3e0.

Import Qz18b3 Qz18ae Qz1898 Qz1959 Qz1b72 Qz18ad Qz1ba3 Qz1374 Qz60b Qz23 Qz450 Qz1893 Qz1b73 Qz186f Qz1874.
Import Qz1bb1 Qz1bb2.
Import Qz1bb3.
Import Qz31e Qze1 Qz319 Qz458 Qz456 Qzd09 Qz61c Qz36d Qz2df ProtectedGlobal Qz31c Qz60f Qz45c Qz45f Qz3e3 Qz318.
Import Qz17b Qze3 Qz31b Qzd0a Qz332 Qz459 Qze78 Qze81.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import alist.
Import panProps.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qz455 Qz456 Qz458 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qz1b4.
Import Qz5d7 Qz32d Qz330.
Import Qz5d8 Qz5f6 Qz460.
Import Qzdd Qzef Qzd0 Qzed.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qzd1 Qzf4 Qz5c Qzf5.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.

Import Qz4f.
Import Qz2e1.
Import Qze1.
Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz13d1 Qz1e Qzcc1 Qzcb8 Qz876.
Import Qz13d2.
Import Qz36d Qz1da.
Import Qz13d3 Qz327.
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51.
Import Qzc Qz10 Qz17d Qz4d Qz184 Qzd4 Qz68 Qz185 Qz190 Qz191 Qz1a7 Qz18f Qz149.
Import Qz1a8 Qz2c Qz167 Qz18d Qz11.
Import Qze82 Qz12f2 Qz142d Qz459.
Import Qz1a9 Qz1ae Qzf0.
Import Qz1af Qz54.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz469.
Import Qz81 Qze3 Qz64 Qz150.
Import Qz470.
Import Qz5d5 Qz8b8 Qz63.
Import Qz1f4e Qz1ff7 Qz472 Qz5f7 Qz189a Qz46f.
Import Qz12d5.
Import Qz1959 Qz1ae9 Qz1582 Qz189e.
Import Qz1b70 Qz1afc Qz1aea Qz1af5 Qz1af8 Qz1afa.
Import Qz1b72 Qz1b0f Qz1b07 Qz127b.
Import Qz1b73 Qz1bb4 Qz1bb6 Qz1b1b Qz1b16.
Import Qz1b13 Qzfb0 Qz6f5 Qzd7b.
Import Base.
Import Qz1959 Qz18b3 Qz18ad Qz1e Qz5d5 Qz1ba3 Qz23 Qz450 Qz18 Qz3 Qz5.
Import Qz8b1 Qz55 Qz1fc5 Qz15aa Qz15ac Qz8c Qz1b3 Qz1b0 Qz1bd Qz1a9 Qz1b9 Qz1893 Qz188a Qz1da Qzc Qz10 Qzde Qz2ec Qz63 Qz2c.
Import Qz189b Qz1594 Qz1591 Qz1582 Qz491 Qz48e Qz1593 Qzf2e.

Import Qz1ff8 Qz1aea Qz1b72 Qz1b73 Qz1bb4 Qz1bb7 Qz1fc6 Qz1bb3 Qz189e.
Open Scope N_scope.
Local Opaque evaluate.

(* Shared transport: observed iterations keep banked_buffer_head at the same witnesses. *)
Lemma bb_observed_step {F}(start s t:state 64 F):
banked_buffer_head start s ->evaluate(frame_iteration,s)=(None,t) ->
(forall ev rec,executing_stack_state s ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->bank_words s t ev rec) ->
(forall ev,active_child t ev ->placed_frame_buffer t ev) ->
(forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
banked_buffer_head start t.
Proof.
intros(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks & Buf & fp & Fp & Chk)Run Obs BufT Mono.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Obs ev rec Live Fr Gap)as(Next & Keep).
destruct(preserve_driver_chains start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp & La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(parked_banks_observed s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt;pose proof Bt as(fp' & Fp' & _).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(parked_buffers_observed s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.

Lemma cleanup_short {F}(s t:state 64 F)j:cleanup_step s t j ->after_short_cases s t j.
Proof. intro C;unfold after_short_cases,after_store_cases,after_byte_store_cases,Qz1bb4.after_mload_cases,after_arithmetic_cases;repeat split;left;exact C. Qed.

(* The unplaced opcode families (jump, arithmetic, MLOAD, byte/wide store, short operands) on one live iteration;
   what remains is after_short_cases. *)
Theorem bb_families input ctxt s0 k x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_iteration(dec_clock x) ->mapped(dec_clock x) ->
banked_buffer_head start(dec_clock x) ->guest_arenas(dec_clock x) ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
(forall ev,active_child y ev ->placed_frame_buffer y ev) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
unplaced_iteration(dec_clock x)y j ->
(after_short_cases(dec_clock x)y j ->banked_buffer_head start y) ->
banked_buffer_head start y.
Proof.
intros D start Iter M Bh Arena Run W P1 P2 Un Res.
set(s:=dec_clock x)in *.
assert(T:(forall ev rec,executing_stack_state s ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->bank_words s y ev rec) ->banked_buffer_head start y)
by(intros O;exact(bb_observed_step start s y Bh Run O P1 P2)).
destruct(classic(after_jump_bank_cases s y j))as[AJ|NJ].
2:{ apply T;intros ev rec L Fr Gap;destruct(jump_step_observations s y ev rec j M Fr Gap L Run W Un)as[A|B];[contradiction|exact B]. }
destruct(classic(cleanup_step s y j))as[Cl|NC];[exact(Res(cleanup_short s y j Cl))|].
destruct(classic(arithmetic_fetch s))as[Af|NAf].
{ apply T;intros ev rec L Fr Gap;destruct(arithmetic_step_observations input ctxt s0 k s y ev rec j D Iter M Fr Gap L Run W Af)as[C|B];[contradiction|exact B]. }
assert(A1:after_arithmetic_cases s y j)by(right;exact(conj AJ NAf)).
destruct(classic(prepared_mload s))as[PM|NPM].
{ apply T;intros ev rec L Fr Gap;exact(mload_step_observations s y ev rec j M Fr Gap L Run W NC Arena PM). }
assert(NMF:~mload_fetch s).
{ intro MF;apply NPM;apply(mload_ready_from_buffer s);[|exact MF].
exact(active_buffer_transfer(dec_clock s)s eq_refl(proj2(bb_live_of_head start s Bh))). }
destruct(classic(prepared_byte_store s))as[PB|NPB].
{ apply T;intros ev rec L Fr Gap;exact(store_step_observations false s y ev rec j M Fr Gap L Run W NC Arena PB). }
destruct(classic(prepared_store_for true s))as[PW|NPW].
{ apply T;intros ev rec L Fr Gap;exact(store_step_observations true s y ev rec j M Fr Gap L Run W NC Arena PW). }
destruct(classic(short_operand_fetch s))as[SF|NSF].
{ apply T;intros ev rec L Fr Gap;exact(short_step_observations s y ev rec j M Fr Gap L Run W NC Arena SF). }
apply Res;split;[split;[split;[split;[exact A1|right;exact NMF]|right;exact NPB]|right;exact NPW]|right;exact NSF].
Qed.

(* A live dispatch iteration: placed path, P1, P2 and the unplaced families discharged; residuals are the finish arm,
   the buffer for the remaining opcodes, and after_short_cases. *)



Import Qz1af9.
(* The live step with the Short split first: cleanup and every residual go to Short; on the dispatch arm the buffer
   callback is stated at the exact pc,u,Site,Body,Fetch. *)
End Qz1ff9.

Module BBPc.
Import Qzd4.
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
Import Qze5c Qz1870 Qz2e5 Qz3de Qz450 Qz326 Qz1da Qz1b4 Qz1b3.
Import Qz1881 Qz1874 Qzf Qzf46 Qz740.
Import Qz1898 Qz18a2 Qz171a Qz18a4 Qz1597 Qze93 Qz5f7 Qz63 Qz1880 Qz6b4 Qz189a Qz771 Qz36e Qz328 Qze6f Qz3d2 Qze34 Qz32b Qz51.
Import Qz18a5 Qzc Qz10 Qz8b4 Qze63 Qz3df Qz55 Qzd78 Qz8f Qz49f.
Import Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31b Qz479 Qz165f.
Import Qz1f53.
Import Qz1.
Import Qz1b61 Qz2c5 Qze86 Qz50 Qz4a Qz473 Qz2c2 Qz8b1 Qz1010 Qz186f Qze3 Qz718 Qze76 Qzf2.
Import Qz1b62 Qz1971 Qz1240 Qz616 Qz17c Qz3e4 Qz17a Qz1218.
Import Qz18ac Qz329 Qz173 Qz1b60 Qz1ec8.
Import Qz3c9.
Import Qzf56.
Import Qzd4 Qz3 Qz2ec Qzde Qz8c Qz197a Qz5d5 Qz3dc Qz1b5f Qz1ecd Qze1 Qz81 Qz54 Qz321 Qz3e2 Qz5 Qz1e Qz1732 Qz1872 Qz60e Qz1ece.
Import Qz18b1 Qz18b0 Qz60b Qz618 Qz36d Qz4e8 Qz172e Qz172f Qzd0e Qz18b3 Qzf1b Qz621 Qz18 Qz23 Qz2ac Qz31e Qz1ba3.
Import Qz8b3 Qze5f Qz1bea.
Import Qz18bd Qz60f.
Import Base.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Import extra.
Import Qz14f9 Qz12a1 Qze50.
Import Qz1ecd Qz18b3 Qz1ba3.
Import Qz1bd8 Qz1ecf Qzd04 Qzcf9 Qzcf8 Qz150a Qz17a Qzab0 Qzaaf Qzcf7 Qzaae Qz68 Qz450.

Import Qz1ed0.
Import Qz1fe6 Qz1872 Qz1871.
Import Qz123e Qz1b5e Qz18c0 Qz18bc Qz124a Qz2ec Qz60e Qz1232 Qze89 Qzfcf Qze78 Qz318 Qz1732 Qz18bf Qz5d5 Qz6f8 Qz321 Qz3e2 Qz60f Qz60b.
Import Qz54 Qz186f.
Import Qz172e Qz1010.
Import Qz195d Qz1b60 Qz1b5b Qz60d Qz172f Qz4a Qz18bd Qz8b1 Qz18.
Import Qz18ac Qz3c9 Qz2c2 Qzc14 Qz50 Qz8b8 Qzc.
Import Qz60c Qz479 Qz55 Qz3dc Qz4ac Qz1e Qz81 Qze1 Qz5 Qz3 Qz31e Qze3 Qz473 Qz477 Qz616 Qz1971 Qz197a Qzde Qz17c Qz3e4.
Import Qz8c Qze5f Qzd4 Qz1be9.
Import Qz1fe8 Qz1fef.
Import Qz1240.
Import list.
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz1024 Qz1218 Qzfcf SiteEm.
Import Qz1971 Qz1fe8 Qz1fe9 Qz1fea Qz1feb Qz1fec Qz1fed.
Import Qz197a.
Import Qz1b5f Qz1b61 Qz1ff0 Qz1fee Qz18bd Qz1ed0 Qz1732 Qz172f.
Import Qz18a5.
Import Qz3e3 Qz195d Qz12c1 Qze5c Qz12d3.

Import Qz8af Qz8b2 Qz321 Qz895 Qz703 Qz1c6 Qz8f.

Import Qz472 Qz46f Qz40 Qzf03.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf42 Qzf2e Qze97.
Import Qzf45.
Import Qz12d4 Qz12d2 Qze70.
Import Qz12d5 Qz12d7.
Import Qz12d9.
Import Qz12da.

Import Qz18ae Qz186f Qz1874.
Import Qz1bb1 Qz1bb2.
Import Qz1bb7.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz8b1 Qz8b5 Qz1da Qz1b3 Qz81 Qz54.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63.
Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qz1b4 Qz60b Qz1959 Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz1957 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582 Qz189e.
Import Qz1bb0 Qz1b07 Qz127b.
Import Qzf47 Qz31b.
Import Qz1fc4 Qz15aa Qz1ff1 Qz1fce Qz1bb4.
Import Qz15a3.
Import Qz1ff2.
Import Qz1ff3 Qz1fd9 Qz1fda Qz1f3e Qz1ff4.
Import Qz18b3 Qz5d5 Qz18ad Qz1bb3 Qz1b73.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fc3 Qz1fbc Qz1882 Qz1881 Qz6f8 Qz1874 Qz89d Qz1ed0 Qz1ecd Qz1ecf Qz1fcf Qz1fd0 Qz60b Qz1fd1 Qz1fcd Qz1898 Qz1959 Qz1fcc Qz1f7 Qz1f0 Qz1f1 Qz208 Qz19fb Qz19fe Qz1454 Qzcb8 Qz8ad.
Import Qz1ff5.
Import Qz1fe6 Qz1ff6 Qz1fe5.

Import Qz1bd8 Qz8af Qz18b1 Qz18ae Qzd04 Qz150a Qz18b3 Qz1e Qz18 Qz3 Qz5 Qz81 Qz4a Qz450 Qz23 Qz1 Qzd4 Qze3 Qz54 Qz3dc Qz618 Qz621 Qzaae Qzcf7 Qzab1 Qzab0 Qzaac Qz1bd7 Qz1bd3 Qzaa5 Qz870 Qzaa4 Qz31e Qzaa6 Qz610 Qz18ad Qz1bb4 Qz1ba3 Qz1bb7 Qz5d5 Qz36d Qz17a Qze1 Qzaaf Qzcf8 Qzcf9 Qz17c Qz3e4 Qz1bb3 Qz1b73.
Import Qz8b1 Qz55 Qz1fc5 Qz15aa Qz15ac Qz8c Qz1b3 Qz1b0 Qz1bd Qz1a9 Qz1b9 Qz189e Qz1893 Qz188a Qz1da Qzc Qz10 Qzde Qz2ec Qz63 Qz2c.
Import Qz1fc7 Qz1fc6 Qz1f3e.

Import Relations.
Import Qzfb4 Qz1b13 Qzf46 Qz1fc6 Qz5d5 Qz6f8 Qz31b Qz189a Qzf47 Qz1b4 Qz1b3 Qz1 Qz8b1 Qz4a Qz6f5 Qz2e2 Qz1bd Qz3b9 Qze3 Qz2ac Qz1fce Qzd4 Qzf Qz2e5 Qz3de Qz1fc7 Qz3cf Qz2eb Qz1da.
Import Qz1ff3.
Import Qz1957 Qz1958 Qz60b Qz1874 Qz1882 Qz71b Qz86b Qz3d1.
Import panSem.
Import Qz6ed Qz6f5 Qz86b Qz71b Qz1374 Qz63 Qz6b4 Qz60f Qze6f Qz1597 Qzde Qz4a Qzd4 Qz3b9 Qz50 Qz54.
Import Qz1890 Qze93.
Import lemmas.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.


Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f.
Import Qz325.

Import Qz487 Qz1310 Qze6f Qz1303 Qz12fe Qz8b1 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314.
Import Qz713 Qz492 Qz494 Qz48c Qz1316 Qz2dd.
Import Qz496 Qz17b Qz2b2 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz133b.
Import Qz133e Qz1347 Qz1348 Qze67 Qz133f.

Import Qz48a.
Import Qz12d2 Qz5d5.
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qzfa2.
Import Qz1958 Qz127b.
Import Qz1f4d Qz1bb4 Qzf46.
Import Qz189e.
Import Qz1959 Qz1957 Qz188f.
Import finite_map alist.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz2ac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qz208 Qz1e Qz63 Qz218 Qz278 Qz281 Qz285 Qz283.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz80 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Import Qz2ea Qz3c2 Qz3cf Qz3cb.
Import Qz3d1 Qzcb Qz107 Qz147 Qzb5.
Import Qz60a Qz469 Qz3e0.
Import Qz60b Qz1893.
Import Qz1bb3.
Import Qz1f4e.
Import Qz31e Qze1 Qz319 Qz458 Qz456 Qzd09 Qz61c Qz36d Qz2df ProtectedGlobal Qz31c Qz60f Qz45c Qz45f Qz3e3 Qz318.
Import Qz17b Qze3 Qz31b Qzd0a Qz332 Qz459 Qze78 Qze81.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import alist.
Import panProps.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qz455 Qz456 Qz458 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qz1b4.
Import Qz5d7 Qz32d Qz330.
Import Qz5d8 Qz5f6 Qz460.
Import Qzdd Qzef Qzd0 Qzed.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qzd1 Qzf4 Qz5c Qzf5.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.

Import Qz4f.
Import Qz2e1.
Import Qze1.
Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz13d1 Qz1e Qzcc1 Qzcb8 Qz876.
Import Qz13d2.
Import Qz36d Qz1da.
Import Qz13d3 Qz327.
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51.
Import Qzc Qz10 Qz17d Qz4d Qz184 Qzd4 Qz68 Qz185 Qz190 Qz191 Qz1a7 Qz18f Qz149.
Import Qz1a8 Qz2c Qz167 Qz18d Qz11.
Import Qze82 Qz12f2 Qz142d Qz459.
Import Qz1a9 Qz1ae Qzf0.
Import Qz1af Qz54.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz469.
Import Qz81 Qze3 Qz64 Qz150.
Import Qz470.
Import Qz5d5 Qz8b8 Qz63.
Import Qz1f4e Qz1ff7 Qz5f7 Qz189a Qz46f.
Import Qz12d5.
Import Qz1959 Qz1ae9.
Import Qz1b70 Qz1afc Qz1af5 Qz1af8 Qz1afa.
Import Qz1b0f Qz1b07 Qz127b.
Import Qz1bb6 Qz1b1b Qz1b16.
Import Qz1b13 Qzfb0 Qz6f5 Qzd7b.
Import Qz189b Qz1594 Qz1591 Qz1582 Qz491 Qz48e Qz1593 Qzf2e.
Import Qz1ff8 Qz1aea Qz1b72 Qz1b73 Qz1bb4 Qz1bb7 Qz1fc6 Qz1bb3 Qz189e.


Import Qz1ff9 Qz472 Qz1af9.
Open Scope N_scope.
Local Opaque evaluate.

(* iteration_launch_results exporting the pc read on the dispatch arm. *)
Theorem iteration_launch_results_pc {F} root (start s t:state 64 F):
panSem.code s=guest_table ->reached root start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
(exists mid fin,reached root start frame_finish_select mid /\evaluate(frame_step_select,before_selection s)=(None,mid) /\
has_word mid(strlit "done")(n2w 1) /\state_frame mid=state_frame s /\evaluate(frame_finish_select,mid)=(None,fin) /\t=leave_local s fin(strlit "done")) \/
(exists pc u,let call:=frame_call_state(before_selection s)pc in eval s(gas_load(strlit "ev")0)=Some pc /\reached root start frame_dispatch_call call /\
evaluate(frame_dispatch_call,call)=(None,u) /\t=leave_dispatch s u pc).
Proof.
intros C At E;destruct(step_decl_path _ _ _ _ _ _ _ _ At E) as(x & fin & [= <-] & Sq & B & ->).
destruct(seq_done _ _ _ _ B) as(mid & Left & Right).
assert(Visit:reached root start frame_step_select(before_selection s)) by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(selector_launch_path _ _ _ _ Visit Left) as [(D & Data)|(pc & u & Pc & Path & Call & ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(source_work_total statement_steps frame_dispatch_call(frame_call_state(before_selection s)pc)) as(n & N).
assert(D:has_word u(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done (frame_call_state(before_selection s)pc) u n C Call N);
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st) in * end.
assert(Dl:has_word last(strlit "done")(n2w 0)).
{ unfold last,leave_local,has_word;cbn [set_locals set_var locals res_var];repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(source_work_total statement_steps frame_finish_select last) as(j & J);destruct(finish_skipped _ _ _ Dl Right J) as (-> & _).
exists pc,u;split;[exact Pc|auto].
Qed.

Theorem bb_dispatch_step5 input ctxt s0 k lower head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
(forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~after_short_cases(dec_clock x)y j ->
~(buffer_opcode_case a op \/ 95<=w2n op<=127 \/ 144<=w2n op<=159) ->active_buffered_frame a ->active_buffered_frame u) ->
(after_short_cases(dec_clock x)y j ->banked_buffer_head start y) ->
banked_buffer_head start y.
Proof.
intros D start U P At Past On Run Cut Bx W OtherB ShortRes.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qz23.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(Qze3.reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(Qz2e5.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(after_short_cases(dec_clock x)y j))as[AS|NAS];[exact(ShortRes AS)|].
assert(NC:~cleanup_step(dec_clock x)y j)by(intro C;exact(NAS(cleanup_short _ _ _ C))).
destruct(iteration_launch_results_pc _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc & u & Pc & Site & Body & Ey)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P1:forall ev,active_child y ev ->placed_frame_buffer y ev).
{ assert(Live:active_buffered_frame(dec_clock x))by exact(proj2(bb_live_of_head start x Bx)).
assert(Cu0:lower<=clock u)by(subst y;exact Cut).
assert(By:active_buffered_frame y).
{ subst y;set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof(active_buffer_transfer(dec_clock x)a eq_refl Live)as La.
destruct(frame_fetch_byte a u Body)as(op & Fetch);apply(active_buffer_transfer u);[reflexivity|].
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(classic(buffer_opcode_case a op))as[C|Bad];[exact(checked_buffer_step a u op C Fetch Ma La Body)|].
destruct(classic(95<=w2n op<=127 \/ 144<=w2n op<=159))as[Rg|OtherByte];[|exact(OtherB pc u op Pc Site Body eq_refl Fetch NAS ltac:(tauto)La)].
destruct La as(ev & rec & Fr & Gap & Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(buffered_handler_frame_call a u ev rec(w2w op)Fetch Ma Fr Gap Stack);[|exact Body].
intros z r Call Flow;destruct Rg as[Pu|Sw].
- destruct Arena as(hp & fp & sp & (Hp & _) & _ & Hi & _).
exact(immediate_dispatch_buffered(w2n op)(dispatch_entry a(w2w op))z ev rec hp r Pu eq_refl Ma Fr Hp Hi(buffered_frame_transfer a _ ev rec eq_refl Stack)Call Flow).
- exact(swap_dispatch_buffer(w2n op)(dispatch_entry a(w2w op))z ev rec r Sw eq_refl Ma Fr(buffered_frame_transfer a _ ev rec eq_refl Stack)Call Flow). }
intros ev Ev;destruct By as(ev' & rec' & _ & _ & (Sy & Bf)).
unfold active_child in Ev;pose proof(proj1 Sy)as Ev';unfold active_child in Ev';rewrite Ev in Ev';injection Ev' as <-;exact Bf. }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:fp_floor(w2n fp)(globals(frame_call_state(before_selection(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached frame_dispatch_call(frame_call_state(before_selection(dec_clock x))pc)p s ->
calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start s p lower M(declaration_base _ _ _ D)U P Al(Qze3.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(dispatch_fp_mono _ u(w2n fp)lower None(path_code _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
exact(bb_same_step start(dec_clock x)y j Mi(bb_tick start x Bx)Arena Run W P1 P2
(fun Un=>bb_families input ctxt s0 k x y j D Inside Mi(bb_tick start x Bx)Arena Run W P1 P2 Un(fun AS=>False_rect _(NAS AS)))).
Qed.

(* Group 4 after the Short split: the buffer at the exact dispatch for the family opcodes, and the after_short_cases step. *)
Definition bb_residuals3 {F}(start:state 64 F) lower:=
(forall head x y j pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~after_short_cases(dec_clock x)y j ->
~(buffer_opcode_case a op \/ 95<=w2n op<=127 \/ 144<=w2n op<=159) ->active_buffered_frame a ->active_buffered_frame u) /\
(forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
after_short_cases(dec_clock x)y j ->banked_buffer_head start y).

Theorem bb_steps_of_residuals3 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_residuals3 start lower ->bb_steps start lower.
Proof.
intros D start U P(OtherB & Short)head x y j At Past On Run Next Cut Bx W.
exact(bb_dispatch_step5 input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W
(fun pc u op=>OtherB head x y j pc u op At Past On Run Next Cut Bx W)(Short head x y j At Past On Run Next Cut Bx W)).
Qed.
End BBPc.

Module Qz1ffb.
Import Qzd4.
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
Import Qze5c Qz1870 Qz2e5 Qz3de Qz450 Qz326 Qz1da Qz1b4 Qz1b3.
Import Qz1881 Qz1874 Qzf Qzf46 Qz740.
Import Qz1898 Qz18a2 Qz171a Qz18a4 Qz1597 Qze93 Qz5f7 Qz63 Qz1880 Qz6b4 Qz189a Qz771 Qz36e Qz328 Qze6f Qz3d2 Qze34 Qz32b Qz51.
Import Qz18a5 Qzc Qz10 Qz8b4 Qze63 Qz3df Qz55 Qzd78 Qz8f Qz49f.
Import Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31b Qz479 Qz165f.
Import Qz1f53.
Import Qz1.
Import Qz1b61 Qz2c5 Qze86 Qz50 Qz4a Qz473 Qz2c2 Qz8b1 Qz1010 Qz186f Qze3 Qz718 Qze76 Qzf2.
Import Qz1b62 Qz1971 Qz1240 Qz616 Qz17c Qz3e4 Qz17a Qz1218.
Import Qz18ac Qz329 Qz173 Qz1b60 Qz1ec8.
Import Qz3c9.
Import Qzf56.
Import Qzd4 Qz3 Qz2ec Qzde Qz8c Qz197a Qz5d5 Qz3dc Qz1b5f Qz1ecd Qze1 Qz81 Qz54 Qz321 Qz3e2 Qz5 Qz1e Qz1732 Qz1872 Qz60e Qz1ece.
Import Qz18b1 Qz18b0 Qz60b Qz618 Qz36d Qz4e8 Qz172e Qz172f Qzd0e Qz18b3 Qzf1b Qz621 Qz18 Qz23 Qz2ac Qz31e Qz1ba3.
Import Qz8b3 Qze5f Qz1bea.
Import Qz18bd Qz60f.
Import Base.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Import extra.
Import Qz14f9 Qz12a1 Qze50.
Import Qz1ecd Qz18b3 Qz1ba3.
Import Qz1bd8 Qz1ecf Qzd04 Qzcf9 Qzcf8 Qz150a Qz17a Qzab0 Qzaaf Qzcf7 Qzaae Qz68 Qz450.

Import Qz1ed0.
Import Qz1fe6 Qz1872 Qz1871.
Import Qz123e Qz1b5e Qz18c0 Qz18bc Qz124a Qz2ec Qz60e Qz1232 Qze89 Qzfcf Qze78 Qz318 Qz1732 Qz18bf Qz5d5 Qz6f8 Qz321 Qz3e2 Qz60f Qz60b.
Import Qz54 Qz186f.
Import Qz172e Qz1010.
Import Qz195d Qz1b60 Qz1b5b Qz60d Qz172f Qz4a Qz18bd Qz8b1 Qz18.
Import Qz18ac Qz3c9 Qz2c2 Qzc14 Qz50 Qz8b8 Qzc.
Import Qz60c Qz479 Qz55 Qz3dc Qz4ac Qz1e Qz81 Qze1 Qz5 Qz3 Qz31e Qze3 Qz473 Qz477 Qz616 Qz1971 Qz197a Qzde Qz17c Qz3e4.
Import Qz8c Qze5f Qzd4 Qz1be9.
Import Qz1fe8 Qz1fef.
Import Qz1240.
Import list.
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz1024 Qz1218 Qzfcf SiteEm.
Import Qz1971 Qz1fe8 Qz1fe9 Qz1fea Qz1feb Qz1fec Qz1fed.
Import Qz197a.
Import Qz1b5f Qz1b61 Qz1ff0 Qz1fee Qz18bd Qz1ed0 Qz1732 Qz172f.
Import Qz18a5.
Import Qz3e3 Qz195d Qz12c1 Qze5c Qz12d3.

Import Qz8af Qz8b2 Qz321 Qz895 Qz703 Qz1c6 Qz8f.

Import Qz472 Qz46f Qz40 Qzf03.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf42 Qzf2e Qze97.
Import Qzf45.
Import Qz12d4 Qz12d2 Qze70.
Import Qz12d5 Qz12d7.
Import Qz12d9.
Import Qz12da.

Import Qz18ae Qz186f Qz1874.
Import Qz1bb1 Qz1bb2.
Import Qz1bb7.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz8b1 Qz8b5 Qz1da Qz1b3 Qz81 Qz54.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63.
Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qz1b4 Qz60b Qz1959 Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz1957 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582 Qz189e.
Import Qz1bb0 Qz1b07 Qz127b.
Import Qzf47 Qz31b.
Import Qz1fc4 Qz15aa Qz1ff1 Qz1fce Qz1bb4.
Import Qz15a3.
Import Qz1ff2.
Import Qz1ff3 Qz1fd9 Qz1fda Qz1f3e Qz1ff4.
Import Qz18b3 Qz5d5 Qz18ad Qz1bb3 Qz1b73.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fc3 Qz1fbc Qz1882 Qz1881 Qz6f8 Qz1874 Qz89d Qz1ed0 Qz1ecd Qz1ecf Qz1fcf Qz1fd0 Qz60b Qz1fd1 Qz1fcd Qz1898 Qz1959 Qz1fcc Qz1f7 Qz1f0 Qz1f1 Qz208 Qz19fb Qz19fe Qz1454 Qzcb8 Qz8ad.
Import Qz1ff5.
Import Qz1fe6 Qz1ff6 Qz1fe5.

Import Qz1bd8 Qz8af Qz18b1 Qz18ae Qzd04 Qz150a Qz18b3 Qz1e Qz18 Qz3 Qz5 Qz81 Qz4a Qz450 Qz23 Qz1 Qzd4 Qze3 Qz54 Qz3dc Qz618 Qz621 Qzaae Qzcf7 Qzab1 Qzab0 Qzaac Qz1bd7 Qz1bd3 Qzaa5 Qz870 Qzaa4 Qz31e Qzaa6 Qz610 Qz18ad Qz1bb4 Qz1ba3 Qz1bb7 Qz5d5 Qz36d Qz17a Qze1 Qzaaf Qzcf8 Qzcf9 Qz17c Qz3e4 Qz1bb3 Qz1b73.
Import Qz8b1 Qz55 Qz1fc5 Qz15aa Qz15ac Qz8c Qz1b3 Qz1b0 Qz1bd Qz1a9 Qz1b9 Qz189e Qz1893 Qz188a Qz1da Qzc Qz10 Qzde Qz2ec Qz63 Qz2c.
Import Qz1fc7 Qz1fc6 Qz1f3e.

Import Relations.
Import Qzfb4 Qz1b13 Qzf46 Qz1fc6 Qz5d5 Qz6f8 Qz31b Qz189a Qzf47 Qz1b4 Qz1b3 Qz1 Qz8b1 Qz4a Qz6f5 Qz2e2 Qz1bd Qz3b9 Qze3 Qz2ac Qz1fce Qzd4 Qzf Qz2e5 Qz3de Qz1fc7 Qz3cf Qz2eb Qz1da.
Import Qz1ff3.
Import Qz1957 Qz1958 Qz60b Qz1874 Qz1882 Qz71b Qz86b Qz3d1.
Import panSem.
Import Qz6ed Qz6f5 Qz86b Qz71b Qz1374 Qz63 Qz6b4 Qz60f Qze6f Qz1597 Qzde Qz4a Qzd4 Qz3b9 Qz50 Qz54.
Import Qz1890 Qze93.
Import lemmas.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.


Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f.
Import Qz325.

Import Qz487 Qz1310 Qze6f Qz1303 Qz12fe Qz8b1 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314.
Import Qz713 Qz492 Qz494 Qz48c Qz1316 Qz2dd.
Import Qz496 Qz17b Qz2b2 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz133b.
Import Qz133e Qz1347 Qz1348 Qze67 Qz133f.

Import Qz48a.
Import Qz12d2 Qz5d5.
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qzfa2.
Import Qz1958 Qz127b.
Import Qz1f4d Qz1bb4 Qzf46.
Import Qz189e.
Import Qz1959 Qz1957 Qz188f.
Import finite_map alist.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz2ac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qz208 Qz1e Qz63 Qz218 Qz278 Qz281 Qz285 Qz283.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz80 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Import Qz2ea Qz3c2 Qz3cf Qz3cb.
Import Qz3d1 Qzcb Qz107 Qz147 Qzb5.
Import Qz60a Qz469 Qz3e0.
Import Qz60b Qz1893.
Import Qz1bb3.
Import Qz1f4e.
Import Qz31e Qze1 Qz319 Qz458 Qz456 Qzd09 Qz61c Qz36d Qz2df ProtectedGlobal Qz31c Qz60f Qz45c Qz45f Qz3e3 Qz318.
Import Qz17b Qze3 Qz31b Qzd0a Qz332 Qz459 Qze78 Qze81.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import alist.
Import panProps.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qz455 Qz456 Qz458 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qz1b4.
Import Qz5d7 Qz32d Qz330.
Import Qz5d8 Qz5f6 Qz460.
Import Qzdd Qzef Qzd0.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qzd1 Qzf4 Qz5c Qzf5.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.


Import Qz2e1.
Import Qze1.
Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz13d1 Qz1e Qzcc1 Qzcb8 Qz876.
Import Qz13d2.
Import Qz36d Qz1da.
Import Qz13d3 Qz327.
Import Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz50 Qz51.
Import Qzc Qz10 Qz17d Qz4d Qz184 Qzd4 Qz185 Qz190 Qz191 Qz1a7 Qz18f Qz149.
Import Qz1a8 Qz2c Qz167 Qz18d Qz11.
Import Qze82 Qz12f2 Qz142d Qz459.
Import Qz1ae Qzf0.
Import Qz1af Qz54.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz469.
Import Qz81 Qze3 Qz64 Qz150.
Import Qz470.
Import Qz5d5 Qz8b8 Qz63.
Import Qz1f4e Qz1ff7 Qz5f7 Qz189a Qz46f.
Import Qz12d5.
Import Qz1959 Qz1ae9.
Import Qz1b70 Qz1afc Qz1af5 Qz1af8 Qz1afa.
Import Qz1b0f Qz1b07 Qz127b.
Import Qz1bb6 Qz1b1b Qz1b16.
Import Qz1b13 Qzfb0 Qz6f5 Qzd7b.
Import Qz189b Qz1591 Qz491 Qz48e Qz1593.
Import Qz1ff8 Qz1aea Qz1b72 Qz1b73 Qz1bb4 Qz1bb7 Qz1fc6 Qz1bb3.

Import Qz1ff9 Qz472 Qz1af9.
Import Qze93 Qz1578 Qz157b Qz4f Qz159 Qze68.
Import Qz1580 Qz1582 Qz1585.
Import Qze70 Qz8c Qz157d Qz1595 Qz159f Qz15a0.
Import Qz15ac.
Import Qzf0d Qz15af Qz1981 Qz15b0 Qzddd Qz1576 Qz1a9.
Import Qz189e Qz1594 Qzf2e Qz1afd Qz1982 Qz189f Qz188b Qz188f Qz1893 Qz1376 Qz1375 Qz1374 Qz188c Qz1899 Qz188a Qz1377.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz7 Qzed Qz74d Qz74e Qz757.
Import Qzf08 Qzf09 Qzf0a.


Import BBPc Qz1afe Qzf0a Qzf2e Qz189e.
Open Scope N_scope.
Local Opaque evaluate.

(* Extended bank bytes outside the static stack effects, PUSH and SWAP are exactly 231 and 232. *)
Lemma extended_split(op:word 8):extended_bank_byte(w2n op)=true ->
~(opcode_effect_check stack_effect 3(w2w op)=true \/ 95<=w2n op<=127 \/ 144<=w2n op<=159) ->w2n op=231 \/w2n op=232.
Proof.
intros C Not;unfold extended_bank_byte in C;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;[left|right];exact A.
- exfalso;apply Not;unfold swap_byte_check in Old;apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up;right;right;lia.
+ unfold placed_byte_check in Placed;apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B;right;left;lia.
* left;exact Static.
Qed.

(* At the exact dispatch of a non-Short iteration, an opcode outside the buffered classes is one of the family cases. *)
Lemma otherb_cases {F}(s y:state 64 F)j pc(op:word 8):
eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w op)) ->~after_short_cases s y j ->
~(buffer_opcode_case(frame_call_state(before_selection s)pc)op \/ 95<=w2n op<=127 \/ 144<=w2n op<=159) ->
(w2n op=231 \/w2n op=232) \/(w2n op=86 \/w2n op=87) \/arithmetic_fetch s \/mload_fetch s \/
prepared_byte_store s \/prepared_store_for true s \/short_operand_fetch s.
Proof.
intros Pc Fetch NAS NB.
destruct(classic(arithmetic_fetch s))as[A|NA];[right;right;left;exact A|].
destruct(classic(mload_fetch s))as[Mf|NMf];[right;right;right;left;exact Mf|].
destruct(classic(prepared_byte_store s))as[Pb|NPb];[right;right;right;right;left;exact Pb|].
destruct(classic(prepared_store_for true s))as[Pw|NPw];[right;right;right;right;right;left;exact Pw|].
destruct(classic(short_operand_fetch s))as[Sf|NSf];[right;right;right;right;right;right;exact Sf|].
assert(NAJ:~after_jump_bank_cases s y j).
{ intro AJ;apply NAS;split;[split;[split;[split;[right;exact(conj AJ NA)|right;exact NMf]|right;exact NPb]|right;exact NPw]|right;exact NSf]. }
destruct(extended_bank_byte(w2n op))eqn:E.
- left;apply(extended_split op E);intros[S|R];apply NB;[left;left;exact S|right;exact R].
- right;left;destruct(N.eq_dec(w2n op)86)as[->|N86];[left;reflexivity|].
destruct(N.eq_dec(w2n op)87)as[->|N87];[right;reflexivity|].
exfalso;apply NAJ;right;exists pc,op;auto.
Qed.

Import Qz1bb2 Qz1b73 Qz5f7 Qz189a.

(* The buffer premise at the exact dispatch for one opcode family C. *)
Definition fam_buffer {F}(start:state 64 F) lower(C:state 64 F->word 8->Prop):=
forall head x y j pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~after_short_cases(dec_clock x)y j ->
C(dec_clock x)op ->active_buffered_frame a ->active_buffered_frame u.

Definition bb_residuals5 {F}(start:state 64 F) lower:=
fam_buffer start lower(fun _ op=>w2n op=231 \/w2n op=232) /\fam_buffer start lower(fun _ op=>w2n op=86 \/w2n op=87) /\
fam_buffer start lower(fun s _=>arithmetic_fetch s) /\fam_buffer start lower(fun s _=>prepared_byte_store s) /\
fam_buffer start lower(fun s _=>prepared_store_for true s) /\fam_buffer start lower(fun s _=>short_operand_fetch s) /\
(forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
after_short_cases(dec_clock x)y j ->banked_buffer_head start y).

(* The buffer residual from the six family premises; MLOAD is discharged by mload_keeps_buffer. *)
Theorem residuals3_of_families input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_residuals5 start lower ->bb_residuals3 start lower.
Proof.
intros D start U P(Ext & Jmp & Ari & Byt & Wid & Sho & Short);split;[|exact Short].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS NB La.
destruct(otherb_cases(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- exact(Ext head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS E La).
- exact(Jmp head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La).
- exact(Ari head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz23.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Mf as(pc' & Pc' & F81);rewrite Pc in Pc';injection Pc' as <-.
pose proof(Qze3.reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
exact(mload_keeps_buffer a u(path_mapped _ _ _ _ M Site)Arena F81 Body La).
- exact(Byt head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(Wid head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- exact(Sho head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La).
Qed.

(* Certificate inputs with group 4 as six family buffer premises and Short. *)
End Qz1ffb.

Module Qz1ffc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze71.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf26 Qzf21 Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz60c Qz620 Qz4f9 Qz318 Qz61f Qz2c8.
Import Qzf33 Qz157d Qz157f Qz1577 Qz1576.
Import Qz189e Qzf31 Qz4f5 Qz6f8.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.
Import Qz157c Qz157e.
Import Qz189b Qz1594 Qz1591 Qz491 Qz48e Qz1593 Qzf2e.
Import Qz189e Qz1582 Qzf33.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf64 Qzf26.
Import Qz1596 Qz1597 Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1881 Qz1882 Qz1885.
Import Qz3ca Qz3be Qz4b6 Qz3b9 Qz2ec Qz3d2.
Import Qz4bd Qz188b Qz1889 Qzf24 Qze6e Qzf23 Qze6d Qz4c4.
Import Qz188c Qz1894 Qz188e Qz1376 Qz136f Qz1377 Qz1867 Qz136c Qz1374 Qz1577 Qz1576 Qzdde Qze6c Qz1369 Qz1372.
Import Qz1ae8 Qz1ae9 Qz1895.
Local Opaque guest_table guestAst evaluate dispatcher.
Open Scope N_scope.


Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz8b1 Qz8b5 Qz1bd Qz1da Qz1b3 Qz81 Qz54.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qzf02 Qz4f6.
Import Qz127b Qze93.
Import Qz1aff Qz12d2 Qz12c1 Qz12d4 Qz12d5 Qz1582 Qz1bb2.

(* Every stack writer keeps the buffered stack (the writer half of buffered_phrase). *)
Lemma buffered_writer {F} stmt (s:state 64 F) ev rec:mapped s ->frame_record ev ->
forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation stmt s (fun x=>buffered_stack x ev rec) site f args.
Proof.
intros M Fr;set(P:=fun x:state 64 F=>buffered_stack x ev rec).
intros site f args Check Here x body ls rt o z Visit ((Ex & Cur & Empty & Sx) & Gx) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key handler_global_keys ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f (effect_member f Check))as K.
exact(preserves_key_sound key 7 f K vs body ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
assert(Global:active_child z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\empty_word z).
{ split;[unfold active_child;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w & Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:placed_stack z ev ->placed_frame_buffer z ev ->P z)by(intros St Buf;split;[unfold startup_stack;tauto|exact Buf]).
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ apply Finish;[exact(slot_helper_placed x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(slot_buffer x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
apply Finish;[exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Sx Body Good)|exact(pop_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Body Good (buffer_data_transfer x _ ev eq_refl Gx))].
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args body ls rt (proj1 Mx) Enter)as(-> & Width).
apply Finish;[exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Sx Width Body Good)|].
exact(push_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Sx Width Body Good (buffer_data_transfer x _ ev eq_refl Gx)).
Qed.

(* The jump body keeps the buffered stack: its only own store is the pc word at ev+0. *)
Theorem jump_body_buffered {F} conditional(s t:state 64 F)ev rec r:
mapped s ->frame_record ev ->buffered_stack s ev rec ->evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->buffered_stack t ev rec.
Proof.
intros M Fr Live Run Flow.
set(P:=fun x:state 64 F=>buffered_stack x ev rec).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(buffered_same_data x y ev rec Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:preserves_phrase(jump_body conditional)s P(jump_body conditional)).
{ refine(framed_invariant_check(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as((Ev & Cur & Empty & St) & Buf).
assert(A:eval x(gas_addr(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(gas_address_eval x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(bounded_store_effect _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros v0 Read;destruct(Width v0 Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
assert(Fields:forall i,8<=i<=232 ->gas_cell y ev i=gas_cell x ev i)by(intros i Hi;apply Keep;right;rewrite !Off by lia;lia).
split.
* split;[unfold active_child in *;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word in *;rewrite Gl;exact Empty|]]].
destruct St as(base & sp & cap & fp & top & B8 & B16 & B232 & Rest);exists base,sp,cap,fp,top.
rewrite(Fields 8)by lia;rewrite(Fields 16)by lia;rewrite(Fields 232)by lia;rewrite Gl;tauto.
* apply(buffer_fields_transfer x y ev);[rewrite Gl;reflexivity|intros i I;apply Fields;unfold buffer_offset in I;lia|exact Buf].
+ intros x res y At L E Good;exact(buffered_phrase q x y ev rec 2 res Old(path_mapped _ _ _ _ M At)Fr L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(buffered_same_data x z ev rec Eq L).
+ exact(checked_function_invocation(jump_body conditional)s P T stack_effect(buffered_writer(jump_body conditional)s ev rec M Fr)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

(* JUMP/JUMPI keep the active buffered frame across the dispatch (normal or caught). *)
Theorem jump_keeps_buffer {F} conditional(s t:state 64 F):
mapped s ->eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_buffered_frame s ->active_buffered_frame t.
Proof.
intros M Fetch Call (ev & rec & Fr & Gap & L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(buffered_handler_frame_call s t ev rec(n2w(jump_byte conditional))Fetch M Fr Gap L);[|exact Call].
set(en:=dispatch_entry s(n2w(jump_byte conditional)));intros z r Run Good.
destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>buffered_stack x ev rec)r Route Look eq_refl M(fun x y=>buffered_same_data x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(jump_body_buffered conditional(set_locals FEMPTY(dec_clock en))y ev rec o M Fr L Body);
destruct o as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Qz1ffc.

Module BBJump.
Import Qzd4.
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
Import Qze5c Qz1870 Qz2e5 Qz3de Qz450 Qz326 Qz1da Qz1b4 Qz1b3.
Import Qz1881 Qz1874 Qzf Qzf46 Qz740.
Import Qz1898 Qz18a2 Qz171a Qz18a4 Qz1597 Qze93 Qz5f7 Qz63 Qz1880 Qz6b4 Qz189a Qz771 Qz36e Qz328 Qze6f Qz3d2 Qze34 Qz32b Qz51.
Import Qz18a5 Qzc Qz10 Qz8b4 Qze63 Qz3df Qz55 Qzd78 Qz8f Qz49f.
Import Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31b Qz479 Qz165f.
Import Qz1f53.
Import Qz1.
Import Qz1b61 Qz2c5 Qze86 Qz50 Qz4a Qz473 Qz2c2 Qz8b1 Qz1010 Qz186f Qze3 Qz718 Qze76 Qzf2.
Import Qz1b62 Qz1971 Qz1240 Qz616 Qz17c Qz3e4 Qz17a Qz1218.
Import Qz18ac Qz329 Qz173 Qz1b60 Qz1ec8.
Import Qz3c9.
Import Qzf56.
Import Qzd4 Qz3 Qz2ec Qzde Qz8c Qz197a Qz5d5 Qz3dc Qz1b5f Qz1ecd Qze1 Qz81 Qz54 Qz321 Qz3e2 Qz5 Qz1e Qz1732 Qz1872 Qz60e Qz1ece.
Import Qz18b1 Qz18b0 Qz60b Qz618 Qz36d Qz4e8 Qz172e Qz172f Qzd0e Qz18b3 Qzf1b Qz621 Qz18 Qz23 Qz2ac Qz31e Qz1ba3.
Import Qz8b3 Qze5f Qz1bea.
Import Qz18bd Qz60f.
Import Base.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Import extra.
Import Qz14f9 Qz12a1 Qze50.
Import Qz1ecd Qz18b3 Qz1ba3.
Import Qz1bd8 Qz1ecf Qzd04 Qzcf9 Qzcf8 Qz150a Qz17a Qzab0 Qzaaf Qzcf7 Qzaae Qz68 Qz450.

Import Qz1ed0.
Import Qz1fe6 Qz1872 Qz1871.
Import Qz123e Qz1b5e Qz18c0 Qz18bc Qz124a Qz2ec Qz60e Qz1232 Qze89 Qzfcf Qze78 Qz318 Qz1732 Qz18bf Qz5d5 Qz6f8 Qz321 Qz3e2 Qz60f Qz60b.
Import Qz54 Qz186f.
Import Qz172e Qz1010.
Import Qz195d Qz1b60 Qz1b5b Qz60d Qz172f Qz4a Qz18bd Qz8b1 Qz18.
Import Qz18ac Qz3c9 Qz2c2 Qzc14 Qz50 Qz8b8 Qzc.
Import Qz60c Qz479 Qz55 Qz3dc Qz4ac Qz1e Qz81 Qze1 Qz5 Qz3 Qz31e Qze3 Qz473 Qz477 Qz616 Qz1971 Qz197a Qzde Qz17c Qz3e4.
Import Qz8c Qze5f Qzd4 Qz1be9.
Import Qz1fe8 Qz1fef.
Import Qz1240.
Import list.
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz1024 Qz1218 Qzfcf SiteEm.
Import Qz1971 Qz1fe8 Qz1fe9 Qz1fea Qz1feb Qz1fec Qz1fed.
Import Qz197a.
Import Qz1b5f Qz1b61 Qz1ff0 Qz1fee Qz18bd Qz1ed0 Qz1732 Qz172f.
Import Qz18a5.
Import Qz3e3 Qz195d Qz12c1 Qze5c Qz12d3.

Import Qz8af Qz8b2 Qz321 Qz895 Qz703 Qz1c6 Qz8f.

Import Qz472 Qz46f Qz40 Qzf03.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf42 Qzf2e Qze97.
Import Qzf45.
Import Qz12d4 Qz12d2 Qze70.
Import Qz12d5 Qz12d7.
Import Qz12d9.
Import Qz12da.

Import Qz18ae Qz186f Qz1874.
Import Qz1bb1 Qz1bb2.
Import Qz1bb7.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz8b1 Qz8b5 Qz1da Qz1b3 Qz81 Qz54.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63.
Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qz1b4 Qz60b Qz1959 Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz1957 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582 Qz189e.
Import Qz1bb0 Qz1b07 Qz127b.
Import Qzf47 Qz31b.
Import Qz1fc4 Qz15aa Qz1ff1 Qz1fce Qz1bb4.
Import Qz15a3.
Import Qz1ff2.
Import Qz1ff3 Qz1fd9 Qz1fda Qz1f3e Qz1ff4.
Import Qz18b3 Qz5d5 Qz18ad Qz1bb3 Qz1b73.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fc3 Qz1fbc Qz1882 Qz1881 Qz6f8 Qz1874 Qz89d Qz1ed0 Qz1ecd Qz1ecf Qz1fcf Qz1fd0 Qz60b Qz1fd1 Qz1fcd Qz1898 Qz1959 Qz1fcc Qz1f7 Qz1f0 Qz1f1 Qz208 Qz19fb Qz19fe Qz1454 Qzcb8 Qz8ad.
Import Qz1ff5.
Import Qz1fe6 Qz1ff6 Qz1fe5.

Import Qz1bd8 Qz8af Qz18b1 Qz18ae Qzd04 Qz150a Qz18b3 Qz1e Qz18 Qz3 Qz5 Qz81 Qz4a Qz450 Qz23 Qz1 Qzd4 Qze3 Qz54 Qz3dc Qz618 Qz621 Qzaae Qzcf7 Qzab1 Qzab0 Qzaac Qz1bd7 Qz1bd3 Qzaa5 Qz870 Qzaa4 Qz31e Qzaa6 Qz610 Qz18ad Qz1bb4 Qz1ba3 Qz1bb7 Qz5d5 Qz36d Qz17a Qze1 Qzaaf Qzcf8 Qzcf9 Qz17c Qz3e4 Qz1bb3 Qz1b73.
Import Qz8b1 Qz55 Qz1fc5 Qz15aa Qz15ac Qz8c Qz1b3 Qz1b0 Qz1bd Qz1a9 Qz1b9 Qz189e Qz1893 Qz188a Qz1da Qzc Qz10 Qzde Qz2ec Qz63 Qz2c.
Import Qz1fc7 Qz1fc6 Qz1f3e.

Import Relations.
Import Qzfb4 Qz1b13 Qzf46 Qz1fc6 Qz5d5 Qz6f8 Qz31b Qz189a Qzf47 Qz1b4 Qz1b3 Qz1 Qz8b1 Qz4a Qz6f5 Qz2e2 Qz1bd Qz3b9 Qze3 Qz2ac Qz1fce Qzd4 Qzf Qz2e5 Qz3de Qz1fc7 Qz3cf Qz2eb Qz1da.
Import Qz1ff3.
Import Qz1957 Qz1958 Qz60b Qz1874 Qz1882 Qz71b Qz86b Qz3d1.
Import panSem.
Import Qz6ed Qz6f5 Qz86b Qz71b Qz1374 Qz63 Qz6b4 Qz60f Qze6f Qz1597 Qzde Qz4a Qzd4 Qz3b9 Qz50 Qz54.
Import Qz1890 Qze93.
Import lemmas.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.


Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f.
Import Qz325.

Import Qz487 Qz1310 Qze6f Qz1303 Qz12fe Qz8b1 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314.
Import Qz713 Qz492 Qz494 Qz48c Qz1316 Qz2dd.
Import Qz496 Qz17b Qz2b2 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz133b.
Import Qz133e Qz1347 Qz1348 Qze67 Qz133f.

Import Qz48a.
Import Qz12d2 Qz5d5.
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qzfa2.
Import Qz1958 Qz127b.
Import Qz1f4d Qz1bb4 Qzf46.
Import Qz189e.
Import Qz1959 Qz1957 Qz188f.
Import finite_map alist.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz2ac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qz208 Qz1e Qz63 Qz218 Qz278 Qz281 Qz285 Qz283.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz80 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Import Qz2ea Qz3c2 Qz3cf Qz3cb.
Import Qz3d1 Qzcb Qz107 Qz147 Qzb5.
Import Qz60a Qz469 Qz3e0.
Import Qz60b Qz1893.
Import Qz1bb3.
Import Qz1f4e.
Import Qz31e Qze1 Qz319 Qz458 Qz456 Qzd09 Qz61c Qz36d Qz2df ProtectedGlobal Qz31c Qz60f Qz45c Qz45f Qz3e3 Qz318.
Import Qz17b Qze3 Qz31b Qzd0a Qz332 Qz459 Qze78 Qze81.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import alist.
Import panProps.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qz455 Qz456 Qz458 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qz1b4.
Import Qz5d7 Qz32d Qz330.
Import Qz5d8 Qz5f6 Qz460.
Import Qzdd Qzef Qzd0.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qzd1 Qzf4 Qz5c Qzf5.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.


Import Qz2e1.
Import Qze1.
Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz13d1 Qz1e Qzcc1 Qzcb8 Qz876.
Import Qz13d2.
Import Qz36d Qz1da.
Import Qz13d3 Qz327.
Import Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz50 Qz51.
Import Qzc Qz10 Qz17d Qz4d Qz184 Qzd4 Qz185 Qz190 Qz191 Qz1a7 Qz18f Qz149.
Import Qz1a8 Qz2c Qz167 Qz18d Qz11.
Import Qze82 Qz12f2 Qz142d Qz459.
Import Qz1ae Qzf0.
Import Qz1af Qz54.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz469.
Import Qz81 Qze3 Qz64 Qz150.
Import Qz470.
Import Qz5d5 Qz8b8 Qz63.
Import Qz1f4e Qz1ff7 Qz5f7 Qz189a Qz46f.
Import Qz12d5.
Import Qz1959 Qz1ae9.
Import Qz1b70 Qz1afc Qz1af5 Qz1af8 Qz1afa.
Import Qz1b0f Qz1b07 Qz127b.
Import Qz1bb6 Qz1b1b Qz1b16.
Import Qz1b13 Qzfb0 Qz6f5 Qzd7b.
Import Qz189b Qz1591 Qz491 Qz48e Qz1593.
Import Qz1ff8 Qz1aea Qz1b72 Qz1b73 Qz1bb4 Qz1bb7 Qz1fc6 Qz1bb3.

Import Qz1ff9 Qz472 Qz1af9.
Import Qze93 Qz1578 Qz157b Qz4f Qz159 Qze68.
Import Qz1580 Qz1582 Qz1585.
Import Qze70 Qz8c Qz157d Qz1595 Qz159f Qz15a0.
Import Qz15ac.
Import Qzf0d Qz15af Qz1981 Qz15b0 Qzddd Qz1576 Qz1a9.
Import Qz189e Qz1594 Qzf2e Qz1afd Qz1982 Qz189f Qz188b Qz188f Qz1893 Qz1376 Qz1375 Qz1374 Qz188c Qz1899 Qz188a Qz1377.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz7 Qzed Qz74d Qz74e Qz757.
Import Qzf08 Qzf09 Qzf0a.

Import BBPc Qz1afe Qzf0a Qzf2e Qz189e.
Import Qz1bb2 Qz1b73 Qz5f7 Qz189a.


Import Qz1ffb Qz1ffc Qz1582.
Open Scope N_scope.
Local Opaque evaluate.

(* Group 4 with the JUMP/JUMPI buffer premise discharged by jump_keeps_buffer. *)
Definition bb_residuals6 {F}(start:state 64 F) lower:=
fam_buffer start lower(fun _ op=>w2n op=231 \/w2n op=232) /\
fam_buffer start lower(fun s _=>arithmetic_fetch s) /\fam_buffer start lower(fun s _=>prepared_byte_store s) /\
fam_buffer start lower(fun s _=>prepared_store_for true s) /\fam_buffer start lower(fun s _=>short_operand_fetch s) /\
(forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
after_short_cases(dec_clock x)y j ->banked_buffer_head start y).

Theorem residuals5_of_6 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_residuals6 start lower ->bb_residuals5 start lower.
Proof.
intros D start U P(Ext & Ari & Byt & Wid & Sho & Short).
split;[exact Ext|split;[|exact(conj Ari(conj Byt(conj Wid(conj Sho Short))))]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz23.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Jm as[E|E];rewrite E in Fetch.
- exact(jump_keeps_buffer false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(jump_keeps_buffer true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.

(* Certificate inputs with group 4 as five family buffer premises and Short. *)
End BBJump.

Module Qz1ffe.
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
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.

Import Qz157c Qz157e.
Import Qz189b Qz1594 Qz1591 Qz1582 Qz491 Qz48e Qz1593 Qzf2e.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.

Import Qz491 Qz48e Qz7.
Import Qzf2b Qz12d6 Qzf09 Qz12d5.
Import Qz8ce Qz4d Qz150.
Import Qzf29 Qzf26.
Import Qz12d4 Qz12d2.
Import Qz12c1 Qz127b.
Import Qze72 Qze6f Qze93 Qz54 Qz55 Qz18 Qz1e Qz4f5 Qze1 Qz3 Qz5 Qzde Qz4a Qzd4 Qz2c2 Qz8b1 Qz4b7 Qz477 Qz473 Qze6a Qze68 Qze6b Qz1b0 Qz1 Qz173 Qz81 Qzec Qz1587 Qz158a Qz1589 Qz1590 Qz158c Qz158f Qz158e Qz158d Qz158b Qz1588 Qze4 Qz4f0 Qz2c Qz2ea Qz1a9 Qzf07 Qzf06 Qz197 Qz8c Qze71 Qz40 Qz149 Qz31e Qz2ed.
Import Qzef Qz157a Qz3d2.
Import extra.
Import Qz18 Qz1e Qz473 Qz55.
Import Qz1581 Qzf33 Qz157d Qz1580 Qze93 Qz1576 Qzed.
Import Qz1591.

Import Qz189e Qz12d6 Qz12d7 Qz12d2 Qz12c1 Qz12d4 Qz12d5 Qz189d Qz1594 Qz1582 Qz1587.

(* stack_swap_positions keeps the buffered stack (any in-bounds positions). *)
Lemma buffered_positioned_call {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r:
mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
buffered_stack s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
buffered_stack t ev rec.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(buffered_frame_transfer u(set_locals(locals s)u)ev rec eq_refl).
exact(stack_swap_buffered_return en u ev rec i j sp v M Fr eq_refl eq_refl Height FitsI FitsJ(buffered_frame_transfer s en ev rec eq_refl Live)Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

(* SWAPN/EXCHANGE (231/232) keep the active buffered frame across the dispatch (normal or caught). *)
Theorem extended_swap_keeps_buffer {F} exchange(s t:state 64 F):
mapped s ->eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_buffered_frame s ->active_buffered_frame t.
Proof.
intros M Fetch Call (ev & rec & Fr & Gap & L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(buffered_handler_frame_call s t ev rec(n2w(extended_swap_byte exchange))Fetch M Fr Gap L);[|exact Call].
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange)));intros z r Run Good.
destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>buffered_stack x ev rec)r Route Look eq_refl M(fun x y=>buffered_same_data x y ev rec));[|exact Run|exact Good].
intros y o Body Flow.
assert(Pos:forall(x u:state 64 F)a b i j sp r0,mapped x ->frame_record ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->gas_cell x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->buffered_stack x ev rec ->evaluate(positioned_swap_call a b,x)=(r0,u) ->launch_flow r0 ->buffered_stack u ev rec)
by(intros x u a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl;exact(buffered_positioned_call x u ev rec a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl)).
assert(Ck:forall stmt(x u:state 64 F)fuel r0,checked_effects(effect_function stack_effect fuel)stmt=true ->mapped x ->frame_record ev ->
buffered_stack x ev rec ->evaluate(stmt,x)=(r0,u) ->launch_flow r0 ->buffered_stack u ev rec)
by(intros stmt x u fuel r0 C Mx Fx Lx E Fw;exact(buffered_phrase stmt x u ev rec fuel r0 C Mx Fx Lx E Fw)).
assert(St:forall x:state 64 F,buffered_stack x ev rec ->startup_stack x ev rec)by(intros x Bx;exact(proj1 Bx)).
assert(Dt:forall x u:state 64 F,memory_globals u=memory_globals x ->memaddrs u=memaddrs x ->buffered_stack x ev rec ->buffered_stack u ev rec)
by(intros x u E _;exact(buffered_same_data x u ev rec E)).
assert(Le:buffered_stack(set_locals FEMPTY(dec_clock en))ev rec)by exact(buffered_frame_transfer s _ ev rec eq_refl L).
destruct exchange.
- exact(op_exchange_preserves_mem ev rec(fun x=>buffered_stack x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
- exact(op_swapn_preserves_mem ev rec(fun x=>buffered_stack x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
Qed.
End Qz1ffe.

Module BBSwap.
Import Qzd4.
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
Import Qze5c Qz1870 Qz2e5 Qz3de Qz450 Qz326 Qz1da Qz1b4 Qz1b3.
Import Qz1881 Qz1874 Qzf Qzf46 Qz740.
Import Qz1898 Qz18a2 Qz171a Qz18a4 Qz1597 Qze93 Qz5f7 Qz63 Qz1880 Qz6b4 Qz189a Qz771 Qz36e Qz328 Qze6f Qz3d2 Qze34 Qz32b Qz51.
Import Qz18a5 Qzc Qz10 Qz8b4 Qze63 Qz3df Qz55 Qzd78 Qz8f Qz49f.
Import Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31b Qz479 Qz165f.
Import Qz1f53.
Import Qz1.
Import Qz1b61 Qz2c5 Qze86 Qz50 Qz4a Qz473 Qz2c2 Qz8b1 Qz1010 Qz186f Qze3 Qz718 Qze76 Qzf2.
Import Qz1b62 Qz1971 Qz1240 Qz616 Qz17c Qz3e4 Qz17a Qz1218.
Import Qz18ac Qz329 Qz173 Qz1b60 Qz1ec8.
Import Qz3c9.
Import Qzf56.
Import Qzd4 Qz3 Qz2ec Qzde Qz8c Qz197a Qz5d5 Qz3dc Qz1b5f Qz1ecd Qze1 Qz81 Qz54 Qz321 Qz3e2 Qz5 Qz1e Qz1732 Qz1872 Qz60e Qz1ece.
Import Qz18b1 Qz18b0 Qz60b Qz618 Qz36d Qz4e8 Qz172e Qz172f Qzd0e Qz18b3 Qzf1b Qz621 Qz18 Qz23 Qz2ac Qz31e Qz1ba3.
Import Qz8b3 Qze5f Qz1bea.
Import Qz18bd Qz60f.
Import Base.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Import extra.
Import Qz14f9 Qz12a1 Qze50.
Import Qz1ecd Qz18b3 Qz1ba3.
Import Qz1bd8 Qz1ecf Qzd04 Qzcf9 Qzcf8 Qz150a Qz17a Qzab0 Qzaaf Qzcf7 Qzaae Qz68 Qz450.

Import Qz1ed0.
Import Qz1fe6 Qz1872 Qz1871.
Import Qz123e Qz1b5e Qz18c0 Qz18bc Qz124a Qz2ec Qz60e Qz1232 Qze89 Qzfcf Qze78 Qz318 Qz1732 Qz18bf Qz5d5 Qz6f8 Qz321 Qz3e2 Qz60f Qz60b.
Import Qz54 Qz186f.
Import Qz172e Qz1010.
Import Qz195d Qz1b60 Qz1b5b Qz60d Qz172f Qz4a Qz18bd Qz8b1 Qz18.
Import Qz18ac Qz3c9 Qz2c2 Qzc14 Qz50 Qz8b8 Qzc.
Import Qz60c Qz479 Qz55 Qz3dc Qz4ac Qz1e Qz81 Qze1 Qz5 Qz3 Qz31e Qze3 Qz473 Qz477 Qz616 Qz1971 Qz197a Qzde Qz17c Qz3e4.
Import Qz8c Qze5f Qzd4 Qz1be9.
Import Qz1fe8 Qz1fef.
Import Qz1240.
Import list.
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz1024 Qz1218 Qzfcf SiteEm.
Import Qz1971 Qz1fe8 Qz1fe9 Qz1fea Qz1feb Qz1fec Qz1fed.
Import Qz197a.
Import Qz1b5f Qz1b61 Qz1ff0 Qz1fee Qz18bd Qz1ed0 Qz1732 Qz172f.
Import Qz18a5.
Import Qz3e3 Qz195d Qz12c1 Qze5c Qz12d3.

Import Qz8af Qz8b2 Qz321 Qz895 Qz703 Qz1c6 Qz8f.

Import Qz472 Qz46f Qz40 Qzf03.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf42 Qzf2e Qze97.
Import Qzf45.
Import Qz12d4 Qz12d2 Qze70.
Import Qz12d5 Qz12d7.
Import Qz12d9.
Import Qz12da.

Import Qz18ae Qz186f Qz1874.
Import Qz1bb1 Qz1bb2.
Import Qz1bb7.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz8b1 Qz8b5 Qz1da Qz1b3 Qz81 Qz54.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63.
Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qz1b4 Qz60b Qz1959 Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz1957 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582 Qz189e.
Import Qz1bb0 Qz1b07 Qz127b.
Import Qzf47 Qz31b.
Import Qz1fc4 Qz15aa Qz1ff1 Qz1fce Qz1bb4.
Import Qz15a3.
Import Qz1ff2.
Import Qz1ff3 Qz1fd9 Qz1fda Qz1f3e Qz1ff4.
Import Qz18b3 Qz5d5 Qz18ad Qz1bb3 Qz1b73.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fc3 Qz1fbc Qz1882 Qz1881 Qz6f8 Qz1874 Qz89d Qz1ed0 Qz1ecd Qz1ecf Qz1fcf Qz1fd0 Qz60b Qz1fd1 Qz1fcd Qz1898 Qz1959 Qz1fcc Qz1f7 Qz1f0 Qz1f1 Qz208 Qz19fb Qz19fe Qz1454 Qzcb8 Qz8ad.
Import Qz1ff5.
Import Qz1fe6 Qz1ff6 Qz1fe5.

Import Qz1bd8 Qz8af Qz18b1 Qz18ae Qzd04 Qz150a Qz18b3 Qz1e Qz18 Qz3 Qz5 Qz81 Qz4a Qz450 Qz23 Qz1 Qzd4 Qze3 Qz54 Qz3dc Qz618 Qz621 Qzaae Qzcf7 Qzab1 Qzab0 Qzaac Qz1bd7 Qz1bd3 Qzaa5 Qz870 Qzaa4 Qz31e Qzaa6 Qz610 Qz18ad Qz1bb4 Qz1ba3 Qz1bb7 Qz5d5 Qz36d Qz17a Qze1 Qzaaf Qzcf8 Qzcf9 Qz17c Qz3e4 Qz1bb3 Qz1b73.
Import Qz8b1 Qz55 Qz1fc5 Qz15aa Qz15ac Qz8c Qz1b3 Qz1b0 Qz1bd Qz1a9 Qz1b9 Qz189e Qz1893 Qz188a Qz1da Qzc Qz10 Qzde Qz2ec Qz63 Qz2c.
Import Qz1fc7 Qz1fc6 Qz1f3e.

Import Relations.
Import Qzfb4 Qz1b13 Qzf46 Qz1fc6 Qz5d5 Qz6f8 Qz31b Qz189a Qzf47 Qz1b4 Qz1b3 Qz1 Qz8b1 Qz4a Qz6f5 Qz2e2 Qz1bd Qz3b9 Qze3 Qz2ac Qz1fce Qzd4 Qzf Qz2e5 Qz3de Qz1fc7 Qz3cf Qz2eb Qz1da.
Import Qz1ff3.
Import Qz1957 Qz1958 Qz60b Qz1874 Qz1882 Qz71b Qz86b Qz3d1.
Import panSem.
Import Qz6ed Qz6f5 Qz86b Qz71b Qz1374 Qz63 Qz6b4 Qz60f Qze6f Qz1597 Qzde Qz4a Qzd4 Qz3b9 Qz50 Qz54.
Import Qz1890 Qze93.
Import lemmas.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.


Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f.
Import Qz325.

Import Qz487 Qz1310 Qze6f Qz1303 Qz12fe Qz8b1 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314.
Import Qz713 Qz492 Qz494 Qz48c Qz1316 Qz2dd.
Import Qz496 Qz17b Qz2b2 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz133b.
Import Qz133e Qz1347 Qz1348 Qze67 Qz133f.

Import Qz48a.
Import Qz12d2 Qz5d5.
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qzfa2.
Import Qz1958 Qz127b.
Import Qz1f4d Qz1bb4 Qzf46.
Import Qz189e.
Import Qz1959 Qz1957 Qz188f.
Import finite_map alist.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz2ac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qz208 Qz1e Qz63 Qz218 Qz278 Qz281 Qz285 Qz283.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz80 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Import Qz2ea Qz3c2 Qz3cf Qz3cb.
Import Qz3d1 Qzcb Qz107 Qz147 Qzb5.
Import Qz60a Qz469 Qz3e0.
Import Qz60b Qz1893.
Import Qz1bb3.
Import Qz1f4e.
Import Qz31e Qze1 Qz319 Qz458 Qz456 Qzd09 Qz61c Qz36d Qz2df ProtectedGlobal Qz31c Qz60f Qz45c Qz45f Qz3e3 Qz318.
Import Qz17b Qze3 Qz31b Qzd0a Qz332 Qz459 Qze78 Qze81.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import alist.
Import panProps.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qz455 Qz456 Qz458 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qz1b4.
Import Qz5d7 Qz32d Qz330.
Import Qz5d8 Qz5f6 Qz460.
Import Qzdd Qzef Qzd0.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qzd1 Qzf4 Qz5c Qzf5.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.


Import Qz2e1.
Import Qze1.
Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz13d1 Qz1e Qzcc1 Qzcb8 Qz876.
Import Qz13d2.
Import Qz36d Qz1da.
Import Qz13d3 Qz327.
Import Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz50 Qz51.
Import Qzc Qz10 Qz17d Qz4d Qz184 Qzd4 Qz185 Qz190 Qz191 Qz1a7 Qz18f Qz149.
Import Qz1a8 Qz2c Qz167 Qz18d Qz11.
Import Qze82 Qz12f2 Qz142d Qz459.
Import Qz1ae Qzf0.
Import Qz1af Qz54.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz469.
Import Qz81 Qze3 Qz64 Qz150.
Import Qz470.
Import Qz5d5 Qz8b8 Qz63.
Import Qz1f4e Qz1ff7 Qz5f7 Qz189a Qz46f.
Import Qz12d5.
Import Qz1959 Qz1ae9.
Import Qz1b70 Qz1afc Qz1af5 Qz1af8 Qz1afa.
Import Qz1b0f Qz1b07 Qz127b.
Import Qz1bb6 Qz1b1b Qz1b16.
Import Qz1b13 Qzfb0 Qz6f5 Qzd7b.
Import Qz189b Qz1591 Qz491 Qz48e Qz1593.
Import Qz1ff8 Qz1aea Qz1b72 Qz1b73 Qz1bb4 Qz1bb7 Qz1fc6 Qz1bb3.

Import Qz1ff9 Qz472 Qz1af9.
Import Qze93 Qz1578 Qz157b Qz4f Qz159 Qze68.
Import Qz1580 Qz1582 Qz1585.
Import Qze70 Qz8c Qz157d Qz1595 Qz159f Qz15a0.
Import Qz15ac.
Import Qzf0d Qz15af Qz1981 Qz15b0 Qzddd Qz1576 Qz1a9.
Import Qz189e Qz1594 Qzf2e Qz1afd Qz1982 Qz189f Qz188b Qz188f Qz1893 Qz1376 Qz1375 Qz1374 Qz188c Qz1899 Qz188a Qz1377.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz7 Qzed Qz74d Qz74e Qz757.
Import Qzf08 Qzf09 Qzf0a.

Import BBPc Qz1afe Qzf0a Qzf2e Qz189e.
Import Qz1bb2 Qz1b73 Qz5f7 Qz189a.

Import Qz1ffb Qz1ffc Qz1582.

Import BBJump Qz1ffe Qz1594.
Open Scope N_scope.
Local Opaque evaluate.

(* Group 4 with the 231/232 buffer premise discharged by extended_swap_keeps_buffer. *)
Definition bb_residuals7 {F}(start:state 64 F) lower:=
fam_buffer start lower(fun s _=>arithmetic_fetch s) /\fam_buffer start lower(fun s _=>prepared_byte_store s) /\
fam_buffer start lower(fun s _=>prepared_store_for true s) /\fam_buffer start lower(fun s _=>short_operand_fetch s) /\
(forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
after_short_cases(dec_clock x)y j ->banked_buffer_head start y).

Theorem residuals6_of_7 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_residuals7 start lower ->bb_residuals6 start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ex La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz23.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
- exact(extended_swap_keeps_buffer false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(extended_swap_keeps_buffer true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.

(* Certificate inputs with group 4 as four family buffer premises and Short. *)
End BBSwap.
