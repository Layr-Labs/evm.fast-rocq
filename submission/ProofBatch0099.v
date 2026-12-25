From Candidate Require Import ProofBatch0053 ProofBatch0075 ProofBatch0093 ProofBatch0096 ProofBatch0000 ProofBatch0069 ProofBatch0034 ProofBatch0038 ProofBatch0007 ProofBatch0004 ProofBatch0091 ProofBatch0056 ProofBatch0039 ProofBatch0083 ProofBatch0089 ProofBatch0001 ProofBatch0021 ProofBatch0064 ProofBatch0040 ProofBatch0066 ProofBatch0010 ProofBatch0094 ProofBatch0097 ProofBatch0095 ProofBatch0098 ProofBatch0044 ProofBatch0006 ProofBatch0002 ProofBatch0054 ProofBatch0084 ProofBatch0036 ProofBatch0057 ProofBatch0076 ProofBatch0003 ProofBatch0022 ProofBatch0063 ProofBatch0081 ProofBatch0055 ProofBatch0011 ProofBatch0014 ProofBatch0045 ProofBatch0048 ProofBatch0023 ProofBatch0050 ProofBatch0051 ProofBatch0029 ProofBatch0088 ProofBatch0013 ProofBatch0027 ProofBatch0071 ProofBatch0024 ProofBatch0052 ProofBatch0035 ProofBatch0032 ProofBatch0025 ProofBatch0074 ProofBatch0092 ProofBatch0080 ProofBatch0065 ProofBatch0012 ProofBatch0082 ProofBatch0030 ProofBatch0058 ProofBatch0078 ProofBatch0062 ProofBatch0087 ProofBatch0043 ProofBatch0031 ProofBatch0073 ProofBatch0059 ProofBatch0067 ProofBatch0072 ProofBatch0068 ProofBatch0009 ProofBatch0041 ProofBatch0070 ProofBatch0008 ProofBatch0042 ProofBatch0028 ProofBatch0061 ProofBatch0005 ProofBatch0060 ProofBatch0049 ProofBatch0016 ProofBatch0026 ProofBatch0037 ProofBatch0085 ProofBatch0077 ProofBatch0090 ProofBatch0086.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz2400.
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
Import Qzd65 Qz184c Qz2125 Qz22f6 Qz3 Qz1 Qz1850 Qz156b Qz1569 Qz44f Qz5d5 Qze1 Qz81 Qz203d Qze97 Qz5 Qz670 Qz1e Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Theorem resident_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
frozen (layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L) bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)
as(Post & Own & Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & _ & Lim & _).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(stop & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
End Qz2400.

Module Qz2401.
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
Import Qzd65 Qz185b Qz1f10 Qz22f3 Qz3 Qz1 Qz44f Qz23 Qz1c50 Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qz203d Qze3 Qze97 Qz12ad Qz5 Qz1e Qz6a5 Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
query_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=query_effect bs pl rows n bo arr tx log builder msg fence first).
pose proof(@query_trans HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (Q s) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run (query_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(query_frame bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Be & _).
refine(query_from_words bs pl rows n bo arr tx log builder msg fence first x y R T Dom Be _ _).
+ intro a;exact(owning_transaction_read_mark_owned x y bs tx msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first)(Build_record_table 8 20 24 32)"addr" addr R
(or_introl eq_refl)Mx A Mark tx 72 a (or_introl(or_intror(conj eq_refl eq_refl)))).
+ intros hp;exact(tx_mark_mutable x y bs tx msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) hp (Build_record_table 8 20 24 32)"addr" addr R
(or_introl eq_refl)Mx A Mark (or_introl eq_refl)).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(query_block_mark bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(query_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End Qz2401.

Module Qz2402.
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
Import Qz2125 Qz2126 Qz184f Qz2400 Qz2401 Qz3 Qz1 Qz1850 Qz1386 Qz44f Qz184e Qzd52 Qz5d5 Qze1 Qz81 Qz203d Qz5 Qz670 Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
heap_ptr_at s hp ->mutable_cells s t tx hp ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
destruct(resident_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L
D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop & old' & fresh' & warm' & New) & Et & Keep).
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_ & _ & Lim & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof New as(Pt & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & Ptr & Grow & _).
pose proof(heap_fold t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(optional_journal_globals s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists log,journal_bytes;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
Theorem resident_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(resident_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_ & _ & _ & _ & Keep).
destruct RM as(hp & _ & _ & _ & H & _).
exact(resident_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp
D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H (Keep hp H)).
Qed.
End Qz2402.

Module Qz2403.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz21bf Qz21ab Qz237b Qz21c2 Qz2243 Qz182f Qz23fb Qz23fc Qz23fd Qz23ff Qz22f6 Qz2402 Qz2235 Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz4a Qzde Qz23 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qz203d Qze3 Qz5 Qz1cf9 Qz1e Qz12c1 Qz159.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem resident_getter input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
C en ->evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->
preserves_reservations en z bs tx msg fence first /\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Kp Kb
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(resident_read_post input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Visit U P Time Sponge Order Ix Addr Kp Kb Fr Linked Sp ltac:(lia) Run)as(Iz & aa' & ak' & Lz).
pose proof(resident_reservations input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)as Own.
assert(R:preserves_regions en z bs tx msg fence first).
{ intros owns Rx;exists owns;split;[|auto].
exact(Own owns Rx). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(resident_high input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia) ltac:(lia) U P Run T). }
destruct(proj2(resident_paid_effect input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W & Rest).
split;[exact Own|split;[exact High|]].
pose proof(paid_opt_frame_keys en z _ (proj1 M)Run)as Keys.
pose proof(paid_opt_returns_scratch en z sp ret M Sp Run)as Sz.
split.
- split.
+ split;[exact(regions_compose o en z _ _ _ _ _ Reg R)|].
refine(read_cell_high en z ev rec a _ Fr Fit (proj1(proj2(proj2 Clear))) Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+ split.
2:{ refine(conj(conj Iz Rest)(target_trans o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa',ak';exact Lz];split.
* intros L I;exact(resident_rows input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L
D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
* intros ws item key I.
destruct Layout as(w & row & L & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(resident_paid_cache input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+ refine(buffer_fields_transfer en z ev (Keys _ (or_intror(or_intror(or_intror eq_refl)))) _ Bf).
intros i Off;unfold gas_cell;apply High;pose proof Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold buffer_offset in Off.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Ga as(hp & fp & top & (H & Fp & St) & Base & Hi & L & Le & Up & _ & Af & As).
rewrite Sp in St;injection St as <-.
destruct(proj1(proj1 Iz))as(stop & _ & _ & _ & Hz & Al & Lim & _).
destruct(paid_opt_heap_grows en z (w2n hp) ret (proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)
as(next & Ptr & Grow & _).
unfold heap_ptr_at in Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists stop,fp,sp;split.
* split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
* exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End Qz2403.

Module Qz2404.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz4f5 Qz21bf Qz2299 Qz2243 Qz2362 Qz2403 Qz1f39 Qz8b7 Qz3 Qz1 Qz44f Qzde Qz23 Qzd52 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz81 Qz55 Qze3 Qz1828 Qzf0d Qz5 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.
Theorem resident_alive input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
Held en ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Held z /\C z /\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held (owns & R & Own) Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:runtime_tables_owning x bs tx msg fence first owns)
by(exact(runtime_tables_heap_frame en x _ _ _ _ _ _ R eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(address_queries x bs tx msg fence first target (ex_intro _ owns(conj Rx Own)) Al Read)as(Tk & Bk).
destruct(resident_getter input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Tk Bk Lx B)as(Res & High & Mid).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
{ exists owns;split;[|exact Own].
refine(owning_state_frame last _ bs tx msg fence first owns _ _);[reflexivity|].
refine(runtime_tables_heap_frame y last bs tx msg fence first owns (Res owns Rx) Dom Byte _ _).
- intros key _;rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- intros q _;exact(f_equal (fun m=>m q)(f_equal fst Data)). }
split;[apply(Move y);assumption|].
intros q Small;transitivity(memory y q);[exact(f_equal (fun m=>m q)(f_equal fst Data))|exact(High q Small)].
Qed.
End Qz2404.

Module Qz2405.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz21bf Qz23fa Qz238f Qz23f9 Qz235a Qz2243 Qz2362 Qz2404 Qz1f39 Qz8b7 Qz3 Qz1 Qz1899 Qz188a Qz44f Qzde Qzd52 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qzf0d Qz5 Qz1e Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).


Definition alive_run (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post after_alive v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_alive,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_alive input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
warmed_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
alive_run post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(u & w & fin & _ & _ & _ & At & Key & L & _ & High & (owns & R & Own) & Run & Exit).
destruct(run_alive w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(resident_alive input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as((more & Rz & Oz) & Lz & Keep).
exists v,final;refine(conj (reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj Eval(eq_trans Exit End))))))).
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- intros q Q;exact(eq_trans(Keep q Q)(High q (N.le_trans _ _ _ (executing_stack_floor s ev rec St) Q))).
- exists more;exact(conj(owning_state_frame z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qz2405.

Module Qz2406.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qz21c2 Qz2243 Qz21bb Qz21c0 Qz222a Qz222b Qz2238 Qz8b7 Qzd4 Qz3 Qzde Qz51 Qz50 Qz2c8 Qz8b1 Qz127b Qz1b44 Qzd52 Qz1c19 Qzf21 Qze67 Qz498 Qz6f5 Qz1828 Qzf0d Qz5 Qz63 Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).



Definition gas_step (x z:S) ev:Prop:=
globals z=globals x /\memaddrs z=memaddrs x /\be z=be x /\
(forall a,(forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w) ->memory z a=memory x a).

Lemma charge_step (x z:S) ev r:
code x=guest_table ->active_child x ev ->
evaluate(function_body guestFn_charge_state_gas,x)=(r,z) ->gas_step x z ev.
Proof.
intros M A Run;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(conj(charge_globals x z r M Run)(conj D(conj B(slot3_body_keep x z ev _ state_charge_leaves r M A
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked)) charge_cw Run)))).
Qed.

Lemma gas_store (x z:S) ev dst val:
slot_write [64;72;192] dst val=true ->active_child x ev ->
evaluate(panLang.Store dst val,x)=(None,z) ->gas_step x z ev.
Proof.
intros Safe Ev Run.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word _ _ _ x ev ptr v Safe Ev A V)as(i & scalar & In & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(conj(proj2(store_keeps_bindings _ _ _ _ Run))(conj D(conj B
(fun addr Far=>proj2(proj2(stored_word _ _ _ _ _ _ A V Run))addr(Far i In))))).
Qed.

Lemma gas_context ev rec (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_step x z ev ->Live ev rec (ev+n2w 112)%w x ->
Live ev rec (ev+n2w 112)%w z /\
(forall q,w2n rec<=w2n q ->(forall i,List.In i [64;72;192] ->q<>(ev+n2w i)%w) ->memory z q=memory x q) /\
(forall owns,runtime_tables_owning x bs tx msg fence first owns ->runtime_tables_owning z bs tx msg fence first owns).
Proof.
intros Fr Gap Before After (G & D & B & W) ((Wa & ((Rows & Cache) & aa & ak & Linked) & Tx & Saved) & Bf & Ga).
assert(Low:forall a,w2n a+8<=scratchStart ->memory z a=memory x a).
{ intros a A;apply W;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
assert(Slots:forall i,i<=232 ->i<>64 ->i<>72 ->i<>192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i Bound N1 N2 N3;unfold gas_cell;apply W;intros j J Eq.
apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
assert(High:above_active_frame x z ev).
{ intros a A;apply W;intros i I;apply above_field_disjoint;[exact A|cbn in I;lia]. }
assert(Handles:forall i,i=168 \/i=176 ->gas_cell z ev i=gas_cell x ev i)by(intros;apply Slots;lia).
assert(Path:refund_path x z)by exact(refund_memory x z(conj G(conj D(conj B Low)))).
split.
2:{ split;[intros q _;exact(W q)|].
intros owns R;exact(runtime_tables_heap_frame x z bs tx msg fence first owns R D B ltac:(intros;now rewrite G) Low). }
split.
2:{ split.
- unfold placed_frame_buffer,load_table in Bf|-*;unfold gas_cell in Slots;rewrite G,!Slots by lia;exact Bf.
- unfold guest_arenas,arena_pointers;rewrite G;exact Ga. }
split.
- refine(proj1(watch_refund s x bs tx msg fence first ev rec (ev+n2w 112)%w Fr Gap _ x z G D B _ (conj Wa(refund_same x x eq_refl)))).
+ intros i I Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn[refund_frame_fields List.In]in I;lia.
+ intros a Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto.
- split.
+ split.
* split.
-- intros L Seed;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(Rows L Seed)).
-- intros w item kb Seed;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(Cache w item kb Seed)).
* exists aa,ak;exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) D B Low Handles).
+ split;[exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G) D B Low)|].
exact(target_trans s x z ev msg Saved(target_plain x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx
(conj(conj G(conj D(conj B Low)))(conj Handles High)))).
Qed.
End Loss.
End Qz2406.

Module Qz2407.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23fa Qz2406 Qz23f9 Qz3 Qz1c1f Qz51 Qz2c8 Qz8b1 Qz7 Qz1b26 Qz1c19 Qz18 Qz2c Qz2ac Qz81 Qz54 Qz5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Import ListNotations.

Definition deploy_site:=DecCall(strlit "deployable")One(strlit "account_deployable")warm_args gc_t2.
Definition gas_name k:=k=strlit "contract_address" \/k=strlit "sender_address".
Definition gas_locals (s t:S):=forall k,gas_name k ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Definition through_gas (s t:S) ev r:=
gas_step s t ev \/
exists u last,reached after_alive s deploy_site u /\gas_step s u ev /\gas_locals s u /\
evaluate(deploy_site,u)=(r,last) /\state_frame t=state_frame last.

Lemma gas_chain (s u t:S) ev:gas_step s u ev ->gas_step u t ev ->gas_step s t ev.
Proof.
intros(G & D & B & W)(G' & D' & B' & W').
exact(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)(fun q I=>eq_trans(W' q I)(W q I))))).
Qed.

Definition gas_phrase ev (p:prog 64):=forall (s t:S) r,mapped s ->active_child s ev ->
(r=None \/ (exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(p,s)=(r,t) ->gas_step s t ev /\(r=None ->gas_locals s t).

Lemma gas_charge ev args:gas_phrase ev(panLang.Call(Some(None,None))(strlit "charge_state_gas")args).
Proof.
intros s t r M Act F E;split.
2:{ intro Eq;subst r;intros k _;now rewrite(discard_call_locals _ _ _ _ E). }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
destruct(clock s=?0)in E;[(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)|];rewrite fix_clock_evaluate in E.
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 M) charge_lookup L)as ->.
destruct(evaluate(function_body guestFn_charge_state_gas,set_locals ls(dec_clock s)))as[o z]eqn:Body in E.
pose proof(charge_step (set_locals ls(dec_clock s)) z ev o (proj1 M) Act Body)as Step.
destruct o as[[| | | |v|tag ex|evt]|];try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E).
- destruct(negb _)in E;[(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)|];injection E as _ <-;exact Step.
- injection E as _ <-;exact Step.
Qed.

Lemma gas_assign ev k e:~gas_name k ->gas_phrase ev(Assign Local k e).
Proof.
intros Ne s t r M Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]in E;[|(destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
repeat match type of E with context[if ?b then _ else _]=>destruct b eqn:? in E;try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E) end.
injection E as <- <-;split;[repeat split;intros;reflexivity|].
intros _ name H;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.

Lemma gas_write ev dst val:slot_write [64;72;192] dst val=true ->gas_phrase ev(panLang.Store dst val).
Proof.
intros Safe s t r M Act F E.
assert(r=None).
{ pose proof E as B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval s dst)as[[[ptr]| |]|],(eval s val)as[v|];try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate B).
destruct(mem_stores _ _ _ _)in B;[injection B as <- <-;reflexivity|destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate B]. }
subst r;split;[exact(gas_store s t ev dst val Safe Act E)|].
intros _ k _;now rewrite(proj1(store_keeps_bindings _ _ _ _ E)).
Qed.

Lemma gas_seq ev p q:gas_phrase ev p ->gas_phrase ev q ->gas_phrase ev(Seq p q).
Proof.
intros P Q s t r M Act F E.
destruct(seq_split _ _ _ _ _ E)as[(u & A & B)|(N & A)].
- destruct(P s u _ M Act(or_introl eq_refl) A)as(U & L).
assert(Au:active_child u ev)by(unfold active_child;rewrite(proj1 U);exact Act).
destruct(Q u t r(mapped_preserved _ _ _ _ A M)Au F B)as(V & K).
split;[exact(gas_chain _ _ _ ev U V)|].
intros Eq k H;exact(eq_trans(K Eq k H)(L eq_refl k H)).
- exact(P s t r M Act F A).
Qed.

Lemma gas_if ev c p:gas_phrase ev p ->gas_phrase ev(If c p panLang.Skip).
Proof.
intros P s t r M Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[[[w]| |]|]in E;try (destruct F as [->|[(v0 & ->)|(v0 & ->)]];discriminate E).
destruct(negb _)in E;[exact(P s t r M Act F E)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;repeat split;intros;reflexivity.
Qed.

Definition gas_route ev (p:prog 64):=forall (s x t:S) r,mapped s ->active_child s ev ->
reached after_alive s p x ->gas_step s x ev ->gas_locals s x ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(p,x)=(r,t) ->through_gas s t ev r.

Lemma gas_before ev p q:gas_phrase ev p ->gas_route ev q ->gas_route ev(Seq p q).
Proof.
intros P Q s x t r M Act Site X K F E.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ax:active_child x ev)by(unfold active_child;rewrite(proj1 X);exact Act).
destruct(seq_split _ _ _ _ _ E)as[(u & A & B)|(N & A)].
- destruct(P x u _ Mx Ax(or_introl eq_refl) A)as(U & L).
exact(Q s u t r M Act (reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))
(gas_chain _ _ _ ev X U)(fun k H=>eq_trans(L eq_refl k H)(K k H)) F B).
- left;exact(gas_chain _ _ _ ev X (proj1(P x t r Mx Ax(or_intror F)A))).
Qed.

Lemma gas_decl ev k sh e q:~gas_name k ->gas_route ev q ->gas_route ev(Dec k sh e q).
Proof.
intros Ne Q s x t r M Act Site X K F E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|]eqn:A in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
destruct(bool_decide _)eqn:H in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(u:=st)in E end.
destruct(evaluate(q,u))as[o z]eqn:Run in E;injection E as -> <-.
assert(Loc:gas_locals s u).
{ intros name I;unfold u;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|exact(K name I)]. }
destruct(Q s u z r M Act (reached_child _ _ _ _ _ _ Site(dec_run _ _ _ _ _ _ A (proj1(bool_decide_spec _)H))) X Loc F Run)
as[G|(m & last & Visit & V & L & R & End)].
- left;exact G.
- right;exists m,last;exact(conj Visit(conj V(conj L(conj R End)))).
Qed.

Theorem gas_cut ev:gas_route ev after_alive.
Proof.
apply gas_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply gas_before.
- apply gas_if,gas_seq;[apply gas_assign;unfold gas_name;intros [H|H];discriminate H|apply gas_charge].
- apply gas_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply gas_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply gas_before;[apply gas_write;vm_compute;reflexivity|].
change(gas_route ev deploy_site).
intros s x t r M Act Site X K F E;right;exists x,t;exact(conj Site(conj X(conj K(conj E eq_refl)))).
Qed.
End Qz2407.

Module Qz2408.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz2405 Qz2406 Qz238f Qz2407 Qz23c5 Qz2243 Qz2351 Qz8b7 Qzd4 Qz1 Qz4a Qzde Qz1b44 Qzd52 Qz18 Qz2ac Qz81 Qz54 Qze3 Qzf0d Qz5 Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).



Definition deploy_run (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post deploy_site v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_site,v)=(o,final) /\state_frame last=state_frame final.

Lemma gas_positions (post v t:S) ev (rec:word 64):
frame_record ev ->w2n rec+104<=w2n ev ->
(forall q,w2n rec<=w2n q ->memory v q=memory post q) ->gas_step v t ev ->
(forall q,w2n rec<=w2n q<w2n ev ->memory t q=memory post q) /\(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell t ev i=gas_cell post ev i).
Proof.
intros(_ & End & _) Gap High (_ & _ & _ & Keep).
change(w2n ev+280<=2965299200)in End.
assert(Top:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intros q I;rewrite Keep.
+ apply High;lia.
+ intros j J Eq;subst q;cbn in J;rewrite frame_slot_offset in I by lia;lia.
- intros i I;unfold gas_cell;rewrite Keep.
+ apply High;rewrite frame_slot_offset by lia;lia.
+ intros j J Eq;apply Qz68.offset_equal in Eq;cbn in J;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

Theorem reach_deploy post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\local_refund ev rec v last) \/
deploy_run post last ev rec ca o.
Proof.
intros M Fr Gap Before After F (v & final & At & Key & L & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(gas_cut ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self (fun _ _=>eq_refl) F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(gas_positions post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Rec(conj Fields _))).
assert(Back:local_refund ev rec v final).
{ refine(refund_fields_step ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
exact(refund_join ev rec v final last Back(refund_equal ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(gas_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End)))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qz2408.

Module Qz2409.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qz1c6 Qz23b0 Qz2b5 Qz1c49 Qz44f Qz18 Qz2ac Qz64 Qz81 Qz54 Qz906 Qze3 Qz5 Qzab5 Qz1e Qz159 Qzddd Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma empty_globals (s t:S):
mapped s -> evaluate(empty_sender_call,s)=(None,t) ->
forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Run k Ne.
refine(full_globals_sound k _ (preserves_key_sound k 5) empty_sender_call _ s t None (proj1 M) Run).
assert(E:bool_decide(strlit "heap_ptr"<>k)=true)by(apply bool_decide_spec;congruence).
vm_compute in E|-*;rewrite E;reflexivity.
Qed.

Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Lemma empty_fresh (start sys z b last t:S) main hp rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->
reached main sys(Seq empty_test final_account)b ->
heap_ptr_at z hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n hp ->
state_frame b=state_frame z ->
evaluate(Seq empty_test final_account,b)=(Some(panSem.Return rv),last) ->
state_frame t=state_frame last ->
(forall q,scratchStart<=w2n q ->memory t q=memory z q) ->
exists top,fresh_output z t hp top.
Proof.
intros Map Base Sys Post Ptr Al Lim Front Init Tail Frame High.
destruct(returning_sequence empty_test final_account b last rv eq_refl Tail)as(u & Test & End).
assert(Eq:state_frame t=state_frame u)by exact(eq_trans Frame(direct_return_frame _ _ _ _ End)).

assert(Heap:exists top,table_heap_frame b u hp top /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals u)key=FLOOKUP(globals b)key)).
{ assert(Pb:heap_ptr_at b hp)by(change(heap_ptr_at(state_frame b)hp);rewrite Init;exact Ptr).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->].
2:{ exists hp;split;[constructor;try assumption;try reflexivity;try(split;[lia|exact Lim])|];intros;reflexivity. }
assert(At:reached main sys empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }

pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(returning_empty_account_heap_frame start b u hp Map Base Root Pb Al Lim Front Empty)as(next & H & _).
exists next;exact(conj H(empty_globals b u(path_mapped _ _ _ _ Map Root)Empty)). }
destruct Heap as(top & Hframe & Keys);destruct Hframe as[H Ht Align Span BG TG Dom Byte Older].
exists top;constructor;try assumption.
- change(heap_ptr_at(state_frame t)top);rewrite Eq;exact Ht.
- intros key Ne;change(FLOOKUP(globals(state_frame t))key=FLOOKUP(globals(state_frame z))key).
rewrite Eq,<-Init;exact(Keys key Ne).
- change(memaddrs(state_frame t)=memaddrs(state_frame z));rewrite Eq,<-Init;exact Dom.
- change(be(state_frame t)=be(state_frame z));rewrite Eq,<-Init;exact Byte.
- intros q _ Bound;change(memory(state_frame t)q=memory(state_frame z)q);rewrite Eq,<-Init;exact(Older q Bound).
Qed.
End Qz2409.

Module Qz240a.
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
Import Qz21bc Qz23b5 Qz23b0 Qz23b3 Qz23b4 Qz21c2 Qz2243 Qz182f Qz1f39 Qz44f Qzde Qzd52 Qze93 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context (ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x).

Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n sponge_frontier<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+journal_bytes<=w2n tx).
Context (start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem fresh_paid x z hp stop:
fresh_output x z hp stop ->Live x ->preserves_reservations x z bs tx msg fence first /\Live z.
Proof.
intros Out (((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga).
destruct(fresh_stack x z hp stop ev rec Out Fr Gap s watch Level Cell Buf Ga)as(CellZ & Bz & Az & Wz).
assert(St:startup_stack z ev rec)by exact(proj1(proj1 CellZ)).
destruct(fresh_tables x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor Tables Links)
as(Tz & Lz & Res & Fields).
split;[exact Res|].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(regions_compose s x z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(target_trans s x z ev msg Target Fields))).
split.
+ intros L Seed.
exact(fresh_rows x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor
address lo L Before After (Rows L Seed)).
+ destruct Layout as(ws & item & L & Work & _ & _ & _ & C & _).
intros w q key K.
exact(fresh_cache_all x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor s start ws item kb
Work C w q key K(Cache w q key K)).
Qed.
End Prefix.
End Qz240a.

Module Qz240b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz2ef Qz21bf Qz2299 Qz2409 Qz240a Qz2243 Qz2362 Qz2403 Qz1f39 Qz8b7 Qz3 Qz1 Qz450 Qz44f Qzde Qz23 Qzd52 Qz18 Qzdf7 Qze7 Qz2ac Qz5d5 Qze3e Qz81 Qz55 Qzbfc Qze3 Qz1828 Qzf0d Qz5 Qz1cf9 Qzab5 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem resident_account input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
Held en ->
C en ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Held z /\C z /\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held (owns & R & Own) Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
destruct(reached_optional_return_high input ctxt s0 k en z ret D Root Run)as(args & ls0 & result & y & A0 & L0 & Get0 & HighK).
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).

assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qze7.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:runtime_tables_owning e bs tx msg fence first owns)
by(exact(runtime_tables_heap_frame en e _ _ _ _ _ _ R eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(address_queries e bs tx msg fence first target (ex_intro _ owns(conj Rx Own)) Al Read)as(Tk & Bk).
destruct(resident_getter input ctxt s0 k sys e y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys ReadSite U P Time Sponge Before After Fr Fit Clear Layout Order K Tk Bk Lx Get0)as(Res & High & Mid).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(hp & old & fresh & warm & Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(empty_fresh start sys y (set_var(strlit "a")result(set_locals(locals en)y)) last z main hp ret
M0 (Qz450.declaration_base _ _ _ D) Sys Post Ptr Align Lim ltac:(lia) eq_refl Tail Frame HighK)as(stop & Out).
destruct(fresh_paid o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
(proj1(proj2(proj2 Clear))) Fr Fit Sponge Before After start kb Layout y z hp stop Out Mid)as(Keep & End).
split;[exists owns;exact(conj(Keep owns(Res owns Rx))Own)|].
split;[exact End|].
pose proof Live as(((_ & Cell) & _) & _).
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & _ & Low & Cap).
intros q Bound;rewrite HighK by lia;exact(High q Bound).
Qed.
End Qz240b.

Module Qz240c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz21bf Qz2243 Qz2362 Qz240b Qz1f39 Qz8b7 Qz3 Qz1 Qz44f Qzde Qz23 Qzd52 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qzbfc Qze3 Qzf0d Qz5 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Definition deploy_checks:=match function_body guestFn_account_deployable with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_account input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
Held en ->
C en ->evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
exists x last,reached (function_body guestFn_account_deployable) en deploy_checks x /\has_word x(strlit "addr")target /\
Held x /\C x /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\state_frame z=state_frame last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held (owns & R & Own) Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(resident_account input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys (reached_trans _ _ _ _ _ _ Visit ReadSite) U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Le Get)
as((more & Rm & Om) & Lm & High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj High(conj Tail Frame)))))).
- unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(owning_state_frame mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
Qed.
End Qz240c.

Module Qz240d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23f9 Qz2407 Qz3 Qz1 Qz1c1f Qz1c20 Qz18 Qze89 Qz2c Qz81 Qz54 Qz5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Lemma deployable_shape:deploy_site=DecCall(strlit "deployable")One(strlit "account_deployable")warm_args gc_t2.
Proof. reflexivity. Qed.

Theorem run_deployable (s t:S) r ca:
mapped s ->has_word s(strlit "contract_address")ca ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(deploy_site,s)=(r,t) ->
exists ls z val last,
let en:=set_locals ls(dec_clock s)in
let post:=set_var(strlit "deployable")val(set_locals(locals s)z)in
reached deploy_site s(function_body guestFn_account_deployable)en /\
has_word en(strlit "addr")ca /\
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),z) /\
reached deploy_site s gc_t2 post /\has_word post(strlit "contract_address")ca /\
evaluate(gc_t2,post)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Key Flow Bind;rewrite deployable_shape in Bind|-*.
enough(exists b ls rt z val last,Qz81.entry_call s(strlit "account_deployable")warm_args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(gc_t2,set_var(strlit "deployable")val(set_locals(locals s)z))=(r,last) /\
state_frame t=state_frame last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ pose proof Entry as(vs & Args & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
exists ls,z,val,last.
refine(conj _(conj _(conj Run(conj _(conj _(conj Tail End)))))).
- exact(reached_child _ _ _ _ _ _ (reached_root _ _)(bound_run _ _ _ _ _ s _ _ _ Entry)).
- cbn[warm_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-;reflexivity|discriminate Look].
- exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key. }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(Qz1c20.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(Qz1c20.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:evm_quiet_fn(strlit "account_deployable")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(b,set_locals ls(dec_clock s))(proj1 M)(quiet_callee s _ warm_args b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
End Qz240d.

Module Qz240e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz21bf Qz2408 Qz2406 Qz238f Qz240c Qz240d Qz235a Qz2243 Qz2362 Qz2351 Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qzde Qzd52 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qzf0d Qz5 Qz1e Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition checked_run (post last:S) ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\has_word x(strlit "addr")ca /\
Live ev rec (ev+n2w 112)%w x /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell x ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
state_frame z=state_frame exit /\reached after_sender post gc_t2 z /\
has_word z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_checks input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
deploy_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
checked_run post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(deploy_account input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & Keep & Rest & Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(gas_positions w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qz240e.

Module Qz240f.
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
Import Qz22f4 Qz8b7 Qzd4 Qz3 Qz1 Qz8d5 Qz18 Qz54 Qz203d Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz1c58.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.


Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>runtime_tables_owning x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Variable P:S->Prop.
Hypothesis Carry:forall (x y:S), (forall b len a,O b len ->contained_word b len a ->memory y a=memory x a) ->P x ->P y.

Theorem deploy_mark_owner (x y:S) addr val:
RM x ->mapped x ->table_resident_key_at x bs 72 20 addr ->has_word x(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,x)=(Some(panSem.Return val),y) ->
Own x /\P x ->Own y /\P y.
Proof.
intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _) M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(returning_block_mark x y bs (table_address row) val (proj1 M) Bs Slot Mark)
as(en & fin & rv & arg & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in A,Input;rewrite A in Input;injection Input as <-.
refine(owner_set bs tx msg fence first O BsR TxR MsgR P Carry x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[left|exact T].
change(gas_cell(state_frame en)bs 72=Word(table_address row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.

Theorem deploy_mark_layout {F}(s t:state 64 F) key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall O:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first O ->
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->
runtime_tables_owning t bs tx msg fence first O /\forall base,frozen O base s t.
Proof.
intros M R Q A Run O T BsR TxR MsgR.
refine(deploy_mark_owner bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR
(fun y=>forall base,frozen O base s y) _ s t key ret R M Q A Run (conj T (fun _ _ _=>eq_refl))).
intros x y W I base;exact(frozen_owned O base s x y W(I base)).
Qed.
End Qz240f.

Module Qz2410.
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
Import Qzd65 Qz240f Qz184c Qz3 Qz1 Qz1850 Qz156b Qz1569 Qz18 Qz3ab Qzc54 Qz203d Qze97 Qz5 Qz670 Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma deploy_mark_growth {F}(s t:state 64 F) low ret:
code s=guest_table ->allocated_through low(globals s) ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
allocated_through low(globals t).
Proof.
intros C Init Run;refine(returning_marked_heap_floor _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.

Theorem deploy_mark_inner (s t:state 64 HostMemory.HostMemory) key ret bs pl rows n bo arr tx log builder msg fence first L:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
frozen (layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L) bs s t.
Proof.
intros M RM Q A Run Ext.
pose proof(proj1 M)as Code.
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(deploy_mark_layout s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Own & All).
pose proof(All bs)as Keep.
destruct(returning_block_mark_keeps_resident_key s t bs pl rows n bo arr tx log builder msg fence first key ret M RM Q A Run)as(Post & _).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & _ & Lim & _).
destruct(deploy_mark_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(stop & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
End Qz2410.

Module Qz2411.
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
Import Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz2410 Qz240f Qz3 Qz17c Qz1 Qz18 Qz1390 Qz203d Qze97 Qz5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem deploy_mark_cache (s t:state 64 HostMemory.HostMemory) key ret bs pl rows n bo arr tx log builder msg fence first ws item kb:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M RM Q A Run Prefix.
pose proof(proj1 M)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(deploy_mark_layout s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Post & All).
pose proof(All ws)as Keep.
destruct(returning_block_mark_keeps_resident_key s t bs pl rows n bo arr tx log builder msg fence first key ret M RM Q A Run)as((stop & _ & _ & _ & Ptr & A1 & Cap & _) & _).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A1(conj Cap(conj Low _)))).
destruct(deploy_mark_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_record_pre_state_read,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
End Qz2411.

Module Qz2412.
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
Import Qz1280 Qzd65 Qz240f Qz12af Qz185d Qzf0c Qz3 Qz1 Qz4a Qzde Qz12cd Qz12bc Qzf21 Qz18 Qz12fe Qzf19 Qzf01 Qz6f5 Qz203d Qze97 Qz5 Qz670 Qz8f2 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem deploy_mark_indexes (s t:state 64 HostMemory.HostMemory) key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M R Q A Run (_ & Cache & Ac & _).
set(buf:=block_key_address bs).
pose proof(block_mark_keeps_account_index s t bs pl rows n bo arr tx log builder msg fence first ret R Ac M Run)as Ay.
pose proof(block_account_mark_keeps_code_cache s t bs pl rows n bo arr tx log builder msg fence first buf ret R Cache M Run)as Cy.
destruct(returning_block_mark_keeps_resident_key s t bs pl rows n bo arr tx log builder msg fence first
key ret M R Q A Run)as(Rt & hp & r & H & Slot & Row & Size & _).
split;[exact Rt|split;[exact Cy|split;[exact Ay|exists hp,r;auto]]].
Qed.

Theorem deploy_mark_post (en t:state 64 HostMemory.HostMemory) target rv child bs pl rows n bo arr tx log builder msg fence first rowA rowB:
mapped en ->
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->has_word en(strlit "addr")target ->table_resident_key_at en bs 72 20 target ->
frame_record child ->linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\
exists a b,linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros M (Ix & Handles) Key Bk Fr (_ & (floor & Rows) & Links) Run.
pose proof(proj1 Ix)as R.
pose proof(deploy_mark_indexes en t target rv bs pl rows n bo arr tx log builder msg fence first M R Bk Key Run Ix)as It.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(deploy_mark_layout en t target rv bs pl rows n bo arr tx log builder msg fence first M R Bk Key Run O R BsR TxR MsgR)as(_ & All).
pose proof(All bs)as Keep.
destruct(rebase_child_rows en bs pl rows n bo arr tx log builder msg fence first child floor rowA rowB R Rows (proj1 Links)(proj2 Links))as(h & H & _ & _ & Reb).
pose proof(block_read_mark_child_rows en t bs pl rows n bo arr tx log builder msg fence first h child rowA rowB target rv M R H Fr Reb (proj1 Links)(proj2 Links) Key Run)as New.
pose proof R as(hp & _ & _ & _ & Hp & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
assert(W:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory en)msg off).
{ intros off Fit;unfold load_table;apply f_equal;apply Keep;split.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- exists fence,(w2n first-w2n fence);split;[exact MsgR|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[split;[exact It|unfold Qz12cd.ordered_message_handles;rewrite !W by lia;exact Handles]|].
destruct Fr as(F & B & Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exists rowA,rowB;split;[exact(proj1 It)|split;[exists h;exact New|]].
assert(High:forall off,off<=176 ->load_table(memory t)child off=load_table(memory en)child off).
{ intros off Bound;unfold load_table;apply f_equal.
apply(block_read_mark_high en t bs pl rows n bo arr tx log builder msg fence first rv R M Run).
rewrite frame_slot_offset by lia;change(w2n heap_limit)with scratchStart;lia. }
unfold child_message_links;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.
End Qz2412.

Module Qz2413.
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
Import Qz2410 Qz185b Qz184f Qz3 Qz2b5 Qz1 Qz1850 Qz1386 Qz184e Qzd52 Qz1ba Qz18 Qz36e Qz203d Qze97 Qz5 Qz670.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma deploy_mark_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(function_body guestFn_record_pre_state_read,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (function_body guestFn_record_pre_state_read)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.
Theorem deploy_mark_rows (s t:state 64 HostMemory.HostMemory) key ret bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo L:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M RM Q A Run Before After Rows.
pose proof(proj1 M)as Code.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof RM as(hp & _ & _ & _ & H & _).
pose proof(block_mark_mutable s t bs tx msg fence first _ hp ret RM M Run H)as Mutable.
destruct(deploy_mark_inner s t key ret bs pl rows n bo arr tx log builder msg fence first L
M RM Q A Run Ext)as((stop & old' & fresh' & warm' & New) & Et & Keep).
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_ & _ & Lim & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof New as(Pt & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _).
destruct(deploy_mark_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & Ptr & Grow & _).
pose proof(heap_fold t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(deploy_mark_globals s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists log,journal_bytes;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
End Qz2413.

Module Qz2414.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qzd65 Qz21bc Qz21bf Qz2411 Qz2410 Qz240f Qz2412 Qz2413 Qz2224 Qz21c2 Qz2243 Qz182f Qz2235 Qz185d Qz1c55 Qz8b7 Qzd4 Qz3 Qz1 Qz4a Qzde Qzd52 Qz18 Qz1659 Qz203d Qze97 Qz5 Qz1cf9 Qzf79 Qz12c1 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem deploy_mark_reservations (s t:state 64 HostMemory.HostMemory) key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros M RM Q A Run X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(deploy_mark_layout s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)).
Qed.

Theorem deploy_mark (en z:state 64 HostMemory.HostMemory) ret o ev rec a bs pl rows n bo arr tx log buf address msg fence first lo target:
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
mapped en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
has_word en(strlit "addr")target ->table_resident_key_at en bs 72 20 target ->
C en ->evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return ret),z) ->
preserves_reservations en z bs tx msg fence first /\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros builder C M Before After Fr Fit Clear Addr Kb
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(deploy_mark_post en z target ret ev bs pl rows n bo arr tx log builder msg fence first aa ak
M Ix Addr Kb Fr Linked Run)as(Iz & aa' & ak' & Lz).
pose proof(deploy_mark_reservations en z target ret bs pl rows n bo arr tx log builder msg fence first M RM Kb Addr Run)as Own.
assert(R:preserves_regions en z bs tx msg fence first).
{ intros owns Rx;exists owns;split;[|auto].
exact(Own owns Rx). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;apply(block_read_mark_high en z bs pl rows n bo arr tx log builder msg fence first ret RM M Run).
change(w2n heap_limit)with scratchStart;lia. }
destruct(proj2(paid_block_mark bs pl rows n bo arr tx log builder msg fence first en z ret
RM (proj1(proj1 Iz)) M Run)Ord Links)as(W & Rest).
split;[exact Own|split;[exact High|]].
pose proof(proj1(block_read_mark_layout en z bs pl rows n bo arr tx log builder msg fence first ret RM M Run))as Keep.
assert(Keys:forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals z)k=FLOOKUP(globals en)k).
{ intros k I;apply Keep;unfold setter_layout_keys;cbn[List.map List.In];destruct I as[->|[->|[->| ->]]];tauto. }
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Keep by(unfold setter_layout_keys;cbn[List.map List.In];tauto);exact Sp. }
split.
- split.
+ split;[exact(regions_compose o en z _ _ _ _ _ Reg R)|].
refine(read_cell_high en z ev rec a _ Fr Fit (proj1(proj2(proj2 Clear))) Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+ split.
2:{ refine(conj(conj Iz Rest)(target_trans o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa',ak';exact Lz];split.
* intros L I;exact(deploy_mark_rows en z target ret bs pl rows n bo arr tx log builder msg fence first first (n2w 0) address lo L
M RM Kb Addr Run Before After (Rows L I)).
* intros ws item key I.
exact(deploy_mark_cache en z target ret bs pl rows n bo arr tx log builder msg fence first ws item key
M RM Kb Addr Run (Cache _ _ _ I)).
- split.
+ refine(buffer_fields_transfer en z ev (Keys _ (or_intror(or_intror(or_intror eq_refl)))) _ Bf).
intros i Off;unfold gas_cell;apply High;pose proof Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold buffer_offset in Off.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Ga as(hp & fp & top & (H & Fp & St) & Base & Hi & L & Le & Up & _ & Af & As).
rewrite Sp in St;injection St as <-.
destruct(proj1(proj1 Iz))as(stop & _ & _ & _ & Hz & Al & Lim & _).
destruct(deploy_mark_growth en z (w2n hp) ret (proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)
as(next & Ptr & Grow & _).
unfold heap_ptr_at in Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists stop,fp,sp;split.
* split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
* exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End Qz2414.

Module Qz2415.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import extra.
Import Qzbcc Qzab2 Qz3 Qz17c Qzbcf Qzab1 Qz450 Qz318 Qz44f Qz23 Qz378 Qzd01 Qzcfc Qz44a Qz473 Qz7 Qz414 Qz416 Qz18 Qzab4 Qz8e9 Qz5d5 Qz1879 Qze1 Qz630 Qz31e Qz81 Qz491 Qz330 Qze3 Qz5 Qzcf5 Qz1e Qz17e9 Qz159 Qz173 Qzae5 Qz187a Qz4f Qz697.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).
Local Abbreviation root_tail:=(match root_read with DecCall _ _ _ _ q=>q|_=>panLang.Skip end).
Lemma root_decoder_scratch {F}(s u:state 64 F):
code s=guest_table ->reached root_read s decode_call u ->
FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof.
intros C At.
destruct(witness_sole_parent_sr decode_site decode_seq s u decode_call (proj1 decode_sources) eq_refl eq_refl eq_refl C At eq_refl)as(m & Visit & Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(reach_first _ _ _ _ Visit)as[(Bad & _)|(q & v & Edge & Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")]root_tail)s q v)in Edge.
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & _)end.
assert(Fn:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(ws_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
exact(caller_prefix_key _ _ _ (proj1 predecode_key_checks) _ _ _ _ (spine_caller_path _ _ (proj1 decoder_spine_checks) _ (proj2 decoder_spine_checks) (set_locals ls(dec_clock s)) m decode_seq C Tail eq_refl) C (proj2 predecode_key_checks)).
- pose proof(excluded_reach _ _ (proj1 decoder_spine_checks) root_tail _ _ _ (path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) eq_refl Tail)as Bad;discriminate Bad.
Qed.

Theorem root_hash_frame {F}(start en s t:state 64 F)p args b ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start root_read en ->
reached root_read en p s ->calls_here p(strlit "keccak256")args ->Qz81.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(path_code _ _ (proj1 M) _ _ All)as C.
pose proof(witness_hash_site_sr en s p args (path_code _ _ (proj1 M) _ _ Root) At Here)as Mark.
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

Theorem root_high_cell input ctxt s0 k st last rv nib addr base sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start root_read st ->
scratchStart<=w2n addr ->heap_ptr_at st base ->w2n base<=w2n heap_limit ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(root_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
apply(witness_word_kept_sr st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold witness_writer_sr in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof At as Visit.
+ refine(root_hash_frame start st u t site xs b ls rt r M Base Root Visit Here Enter E Flow (word_points_to addr (memory st addr)) _ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+ pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=initialized_lane_room start u site xs _ ls rt M Base All Here Enter).
assert(Mark:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mark)as ->.
pose proof(reached_exit_clock _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(witness_decoder_arenas_sr start st u base lower M Base U Saved Root Hp Fit At ltac:(lia))as(hp & fp & sc & Ptr & Ord & _).
assert(Arenas:decoder_entry_room(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_ & S);rewrite(root_decoder_scratch st u C At),Sp in S;injection S as <-;exact Cap. }
assert(Fields:decoder_record_sites(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=guest_table) by exact(path_code _ _ (proj1 M) _ _ All).
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(initialized_decoder_field_width start u field_state decode_call xs _ ls rt i e val (proj1 M)
(installed_root_constants input ctxt s0 k D) All Here Enter Seen Read). }
unfold tracked_word in *;rewrite(decoder_entry_frame start u t decode_call xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(reached_keeps_key nibble_key ws_member_sr (proj1 witness_nibble_key_sr) _ _ _ _ C (proj2 witness_nibble_key_sr) At))as G.
apply(witness_nibble_frame_sr st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qz2415.

Module Qz2416.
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
Import Qzd65 Qz1c09 Qz1c13 Qz20ae Qz20b1 Qz20b4 Qz21c2 Qz21bb Qz2351 Qz182f Qz8b7 Qzd4 Qz1386 Qz184e Qz4a Qzde Qz1c23 Qz8b1 Qz127b Qzd52 Qz1ba Qz1aff Qz1322 Qzf45 Qz1c74 Qz1323 Qz1321 Qz1390 Qze93 Qz6f5 Qze99 Qz5 Qz670 Qz6a5 Qz159 Qz129f Qzd60 Qz129d Qz8c5 Qz63 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Definition window_keys:=List.map strlit ["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr";"bs";"ts";"ws";"journal_n";"journal";"journal_cap"].
Local Ltac window_key := unfold window_keys;cbn[List.map List.In];tauto.
Record window_output {F}(x z:state 64 F)(hp stop low rec:word 64):Prop:={
window_old : heap_ptr_at x hp;
window_new : heap_ptr_at z stop;
window_aligned : aligned 3 stop;
window_span : w2n hp<=w2n stop<=w2n heap_limit;
window_globals : forall k,List.In k window_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k;
window_domain : memaddrs z=memaddrs x;
window_byte : be z=be x;
window_low : forall a,w2n low<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a;
window_high : forall a,w2n rec<=w2n a ->memory z a=memory x a
}.

Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Hypotheses (Out:window_output x z hp stop low rec)(Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).

Lemma window_slots i:i<=232 ->gas_cell z ev i=gas_cell x ev i.
Proof.
intros Bound;unfold gas_cell;apply(window_high _ _ _ _ _ _ Out).
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma window_stack (s:state 64 F):
forall a,w2n rec<=w2n a ->
cellP x ev rec a(memory s a) ->placed_frame_buffer x ev ->guest_arenas x ->
cellP z ev rec a(memory s a) /\placed_frame_buffer z ev /\guest_arenas z /\record_words x z rec.
Proof.
intros a LevelA (Stack & Bank & Cell) Buffer (h & fp & sp & (H & Fp & Sp) & L & _ & A & B & C & _ & Al & Als).
pose proof(heap_fold x hp h(window_old _ _ _ _ _ _ Out)H)as Eq;subst h.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
assert(Level:scratchStart<=w2n rec).
{ destruct Stack as((V & R & _) & _ & e & r & E & T & _ & Low & _).
unfold active_child in V,E;rewrite R in T;now injection T as <-. }
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)
by(intros;apply(window_high _ _ _ _ _ _ Out);lia).
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k I;apply G;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];window_key. }
split.
- split;[exact(executing_stack_high_keys x z ev rec Fr Gap Keys High Stack)|].
split;[intros b cap;rewrite !window_slots by lia;exact(Bank b cap)|].
rewrite <-Cell;exact(High a LevelA).
- split.
+ unfold placed_frame_buffer,load_table in Buffer|-*;pose proof window_slots as Slots;unfold gas_cell in Slots;rewrite !Slots by lia.
rewrite G by window_key;exact Buffer.
+ split.
* exists stop,fp,sp;split.
-- unfold arena_pointers;rewrite (G (strlit "frame_mem_ptr")ltac:(window_key)),(G (strlit "scratch_ptr")ltac:(window_key)).
exact(conj(window_new _ _ _ _ _ _ Out)(conj Fp Sp)).
-- pose proof(window_span _ _ _ _ _ _ Out)as Span;change(w2n heap_limit)with scratchStart in Span.
exact(conj (N.le_trans _ _ _ L(proj1 Span))(conj(proj2 Span)(conj A(conj B(conj C(conj(window_aligned _ _ _ _ _ _ Out)(conj Al Als))))))).
* intros i I;unfold gas_cell;apply High;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Fresh.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Context (bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses (Out:window_output x z hp stop low rec)(Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(St:startup_stack z ev rec)
(Floor:w2n low<=w2n bs).

Lemma window_log (Q:word 64->Prop):
(forall a,Q a ->memory z a=memory x a) ->log_footprint x z ev rec hp Q.
Proof.
intros Keep.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
refine(conj St(conj(G (strlit "bs") ltac:(window_key))(conj(G (strlit "ts") ltac:(window_key))(conj Keep(conj _ _))))).
- intros i I;apply(window_slots x z hp stop ev rec low Out Fr Gap);lia.
- exists stop;exact(conj(window_new _ _ _ _ _ _ Out)(conj(window_aligned _ _ _ _ _ _ Out)(window_span _ _ _ _ _ _ Out))).
Qed.

Lemma window_layout old fresh warm:
runtime_lookup_layout x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory z a=memory x a.
Proof.
intros L a Cell.
exact(window_low _ _ _ _ _ _ Out a (N.le_trans _ _ _ Floor
(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.

Lemma window_rows address lo L:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L.
Proof.
intros Before After Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof(heap_fold x hp h(window_old _ _ _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(log_rows_post x z ev rec bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L
Rows Lay After (window_domain _ _ _ _ _ _ Out)(window_byte _ _ _ _ _ _ Out) _ (window_log _ _)).
- intros k I;apply(window_globals _ _ _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];unfold journal_key;window_key.
- pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a [[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J];apply(window_low _ _ _ _ _ _ Out);
try solve[unfold contained_word in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold contained_word in Cell;unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Fresh.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Context (bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses (Out:window_output x z hp stop low rec)(Fr:frame_record ev)(St:startup_stack z ev rec)
(Floor:w2n low<=w2n bs).

Lemma window_cache ws item kb:
w2n low<=w2n ws ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low ((h & H & _ & _ & Base & Ready) & Clear & Buf & q & old & fresh & warm & L & Sep).
pose proof(heap_fold x hp h(window_old _ _ _ _ _ _ Out)H)as E;subst h.
pose proof(heap_fold x hp q(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst q.
destruct Out as[P T Al Span G D B Mem High].
split.
- exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(cache_regions_frame x z hp stop ws item Ready (proj1 Span) (G (strlit "ws")ltac:(window_key)) D B _).
intros b len a R C.
destruct(cache_regions_fit x hp ws item Base Ready b len R)as(_ & _ & End).
unfold contained_word in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(instance_segment_after_header x hp item Re b len Seg);lia.
- refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L T Al Span
(G(strlit "bs")ltac:(window_key))(G(strlit "ts")ltac:(window_key)) D B _).
intros a A;exact(Mem a (N.le_trans _ _ _ Floor(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A))
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
Qed.

End Fresh.
Section Fresh.
Context (x z:state 64 HostMemory.HostMemory)(hp stop ev rec low:word 64).
Context (bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses (Out:window_output x z hp stop low rec)(Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(St:startup_stack z ev rec)
(Floor:w2n low<=w2n bs).

Local Abbreviation Tables:=(fun y:state 64 HostMemory.HostMemory=>paid_tables bs pl rows n bo arr tx log buf msg fence first y).

Lemma window_tables:
Tables x ->root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
Tables z /\root_driver_memory z bs pl rows n bo arr tx log builder msg fence first ev /\
preserves_reservations x z bs tx msg fence first /\target_cells x z ev msg.
Proof.
intros (Ix & Order & Stg & Cr) (a & b & Linked).
destruct(lookup_layout_exists x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(h & old & fresh & warm & L & _).
pose proof(heap_fold x hp h(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst h.
pose proof(window_layout x z hp stop rec low bs pl rows n bo arr tx log buf msg fence first Out Floor old fresh warm L)as Keep.
pose proof(window_domain _ _ _ _ _ _ Out)as D;pose proof(window_byte _ _ _ _ _ _ Out)as B.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
pose proof(window_span _ _ _ _ _ _ Out)as Span.
pose proof(window_new _ _ _ _ _ _ Out)as P.
assert(Foot:log_footprint x z ev rec hp (lookup_layout_cell bs tx msg ((old++fresh)++warm))).
{ eapply window_log; eassumption. }
destruct(log_read_post x z ev rec bs pl rows n bo arr tx log builder msg fence first a b hp old fresh warm
(conj L Ix) Linked D B Foot)as((_ & It) & Link).
pose proof L as(H & _ & _ & BT & TF & FM & Top & FH & _ & _ & _ & Tx & _).
split.
- split;[exact It|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
split.
+ apply(transaction_field_floor_frame x z tx Order);intros spec I;specialize(Fit spec I).
apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ assert(Post:forall spec,List.In spec tx_rows ->linked_transaction_field x tx spec ->linked_transaction_field z tx spec).
{ intros spec I (q & row & Q & Slot & Row).
pose proof(heap_fold x hp q H Q)as E;subst q.
destruct(row_binding_member x tx _ _ spec Tx I)as(_ & item & _ & _ & ((Dom & _) & _)).
destruct(cold_layout_index_field x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
false spec row L I (Fit spec I)(conj Dom Slot)Row(proj1 Span)D B
(fun c C=>Keep c(lookup_layout_without_warm bs tx msg old fresh warm c C)))as((_ & Slt) & R).
exists stop,row;auto. }
split;[refine(Post _ _ Stg)|refine(Post _ _ Cr)];cbn[tx_rows List.In];auto 10.
- split;[exists a,b;exact Link|].
split.
+ exact(layout_reservations x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P
(window_aligned _ _ _ _ _ _ Out) Span (G (strlit "bs") ltac:(window_key)) (G (strlit "ts") ltac:(window_key)) D B Keep).
+ split.
* apply Keep;right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* intros c High;apply(window_high _ _ _ _ _ _ Out);pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;lia.
Qed.
End Fresh.
End Qz2416.

Module Qz2417.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qz76 Qz2415 Qz2416 Qz2f2 Qz3 Qz2b5 Qz450 Qz12c7 Qz44f Qz334 Qz23 Qz197 Qz455 Qz18 Qz8e9 Qz2ac Qz5d5 Qz36e Qze1 Qz31e Qz81 Qzc54 Qz12c5 Qz5 Qz1e Qz17e9 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).
Example sr_scratch_check:arena_check ext_scratch_calls(function_body guestFn_ws_storage_root_of)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sr_returns_scratch {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->evaluate(function_body guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->scratch_value sp(globals t).
Proof.
intros M Sp Run.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) ext_scratch_helpers ext_scratch_seed (ext_scratch_seed_env sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ sr_scratch_check s t _ M Sp Run Logic.I).
Qed.


Definition root_keys:=List.map strlit ["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"bs";"ts";"ws";"journal_n";"journal";"journal_cap"].
Example root_keys_check:
List.forallb(fun k=>call_global_check k(enabled(checked_keys k))root_read)root_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem root_window input ctxt initial k en last lower (bs hp nib sp rec:word 64) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start root_read en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock last ->
heap_ptr_at en hp ->aligned 3 hp ->w2n bs<=w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(root_read,en)=(Some(panSem.Return ret),last) ->
scratchStart<=w2n sp ->w2n sp<=w2n rec ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->
exists next,window_output en last hp next bs rec.
Proof.
intros D start At Earlier Saved Low Ptr Al (Room & Hi)Sponge Nib Below Run LowSp Le Sp.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(Qz450.declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 Map) _ _ At)as Code.
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Lo Fit;apply(witness_word_kept_sr en last a ret Code);[|exact Run].
exact(initialized_witness_word_sr input ctxt initial k en last hp nib a lower ret
D At Ptr Hi Fit Nib ltac:(lia) ltac:(lia) Earlier Saved Run Low). }
destruct(returning_marked_heap_floor root_read en last(w2n hp)ret Code
eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Init:heap_in_range en).
{ exists hp;split;[exact Ptr|unfold valid_heap_mark].
assert(Source:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
split;[lia|exact(conj Hi Al)]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 Map)Base
(source_release_marks start Map Base)(root_read,en)At eq_refl _ _ Run
Logic.I (N.le_0_l _)Init)as(other & PtrAfter & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in PtrAfter;injection PtrAfter as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exists next;constructor;try assumption.
- intros name I.
assert(Cases:List.In name root_keys \/name=strlit "scratch_ptr").
{ unfold window_keys in I;unfold root_keys;cbn[List.map List.In]in I|-*;intuition congruence. }
destruct Cases as[Key| ->].
+ pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(full_globals_sound _ _ (@checked_keys_sound _ name) root_read (All name Key) en last _ Code Run).
+ rewrite Sp;exact(sr_returns_scratch en last sp ret (path_mapped _ _ _ _ Map At)Sp Run).
- intros a Above;refine(root_high_cell input ctxt initial k en last ret nib a hp sp lower D At
ltac:(lia) Ptr Hi Sp ltac:(lia) Earlier Saved Low Nib _ Run).
change(w2n heap_limit)with scratchStart in Hi;lia.
Qed.
End Qz2417.

Module Qz2418.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bc Qz21bf Qz21ab Qz21c2 Qz2243 Qz182f Qz2417 Qz1f39 Qz2416 Qz2151 Qz8b7 Qz3 Qz44f Qzde Qzd52 Qze2e Qz5d5 Qze93 Qz81 Qz8b8 Qze3 Qz5 Qz1cf9 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem root_paid input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_ws_storage_root_of)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
C en ->evaluate(function_body guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->
preserves_reservations en z bs tx msg fence first /\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout
(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga) Run.
destruct Layout as(ws & item & items & Work & _ & Placed & _ & Original & _).
pose proof(cache_slot_below_block o ws bs item (proj1 Original)Placed)as(_ & Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(root_window input ctxt s0 k en z lower ws hp nib sp rec ret D (reached_trans _ _ _ _ _ _ Sys Visit)
U P ltac:(lia) H Al ltac:(lia) Front Now Below Run Low Cap Sp)as(stop & Out).
assert(Level:w2n rec<=w2n a)by exact(proj1(proj2(proj2 Clear))).
destruct(window_stack en z hp stop ev rec ws Out Fr Fit o a Level Cell Buf Ga)as(CellZ & Bz & Az & Wz).
assert(St:startup_stack z ev rec)by exact(proj1(proj1 CellZ)).
destruct(window_tables en z hp stop ev rec ws bs pl rows n bo arr tx log buf msg fence first Out Fr Fit St Floor Tables Links)
as(Tz & Lz & Res & Fields).
split;[exact Res|split;[exact(window_high _ _ _ _ _ _ Out)|]].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(regions_compose o en z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(target_trans o en z ev msg Target Fields))).
split.
+ intros L Seed.
exact(window_rows en z hp stop ev rec ws bs pl rows n bo arr tx log buf msg fence first Out Fr Fit St Floor
address lo L Before After (Rows L Seed)).
+ intros w q key K.
destruct(live_cache_unique o ws item w q(proj1 Original)(proj1 K))as(-> & ->).
exact(window_cache en z hp stop rec ws bs pl rows n bo arr tx log buf msg fence first Out Floor ws item key
(N.le_refl _) (Cache ws item key K)).
Qed.
End Qz2418.

Module Qz2419.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz240c Qz3 Qz1 Qz14b Qz2c Qz81 Qz54 Qzbfc Qz5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.


Lemma deploy_guard root(start s t:S) g e tail v:
reached root start (Seq(If g(panLang.Return e)panLang.Skip)tail)s ->
evaluate(Seq(If g(panLang.Return e)panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->
state_frame t=state_frame s \/ (reached root start tail s /\evaluate(tail,s)=(Some(panSem.Return v),t)).
Proof.
intros At Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:W;try discriminate Run.
destruct(negb _)eqn:Zero in Run.
- rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body]in Run;destruct(eval s _)as[x|]in Run;try discriminate Run;destruct(_ <=? 32)in Run;try discriminate Run;injection Run as _ <-;left;reflexivity.
- right;split;[|exact Run].
eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity].
Qed.

Theorem deploy_storage_path root(start s t:S) key v:
reached root start deploy_checks s ->code s=guest_table ->has_word s(strlit "addr")key ->
evaluate(deploy_checks,s)=(Some(panSem.Return v),t) ->
state_frame t=state_frame s \/
exists x y rv,reached root start (function_body guestFn_account_has_storage)x /\
state_frame x=state_frame s /\has_word x(strlit "addr")key /\
evaluate(function_body guestFn_account_has_storage,x)=(Some(panSem.Return rv),y) /\
state_frame t=state_frame y.
Proof.
intros At C K Run.
cbn[deploy_checks function_body body guestFn_account_deployable]in At,Run.
destruct(deploy_guard _ _ _ _ _ _ _ _ At Run)as[Early|(Site & Rest)];[left;exact Early|].
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Rest)
as(vs & b & ls & rt & val & mid & last & A & L & _ & Get & Post & Tail & Frame & _).
assert(D:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(comparison_preserves_frame (set_locals ls(dec_clock s)) mid _ C Get)as Eq.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(U:has_word u(strlit "addr")key)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(deploy_guard _ _ _ _ _ _ _ _ Post Tail)as[Early|(Next & Hs)];[left;exact(eq_trans Frame(eq_trans Early Eq))|].
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Hs)
as(args & pc & bindings & sh & rv & y & fin & Args & Look & To & Storage & _ & End & Final & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite U in Args;injection Args as <-.
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
assert(Fn:FLOOKUP guest_table(strlit "account_has_storage")=Some([(strlit "addr",One)],(function_body guestFn_account_has_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
right;eexists;exists y,rv;refine(conj To(conj Eq(conj eq_refl(conj Storage _)))).
rewrite Frame,Final.
lazymatch type of End with evaluate(?q,?st)=_=>exact(pure_frame q eq_refl st fin _ (eq_trans(evaluate_code_invariant _ _ _ _ Storage)Cu) End)end.
Qed.
End Qz2419.

Module Qz241a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1c6 Qz3 Qz1 Qz682 Qz2c Qz81 Qz54 Qzbfc Qz679 Qz5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.



Definition storage_guard (g h e:exp 64):=If g (If h(panLang.Return e)panLang.Skip)panLang.Skip.
Lemma storage_guard_exit (s t:S) g h e r:
evaluate(storage_guard g h e,s)=(r,t) ->
match r with None=>t=s|Some(panSem.Return _)=>state_frame t=state_frame s|_=>True end.
Proof.
unfold storage_guard;intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try(injection E as <- <-;exact I).
destruct(negb _)in E;[|injection E as <- <-;reflexivity].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s h)as[[[u]| |]|];try(injection E as <- <-;exact I).
destruct(negb _)in E;[|injection E as <- <-;reflexivity].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)in E;[destruct(_ <=? 32)in E|];injection E as <- <-;first[reflexivity|exact I].
Qed.

Lemma storage_guard_path root(start s t:S) g h e tail v:
reached root start (Seq(storage_guard g h e)tail)s ->
evaluate(Seq(storage_guard g h e)tail,s)=(Some(panSem.Return v),t) ->
state_frame t=state_frame s \/ (reached root start tail s /\evaluate(tail,s)=(Some(panSem.Return v),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_guard g h e,s))as[[r|]u]eqn:G in Run.
- injection Run as -> ->;left;exact(storage_guard_exit _ _ _ _ _ _ G).
- pose proof(storage_guard_exit _ _ _ _ _ _ G)as Eq;change(u=s)in Eq;subst u.
right;split;[eapply reached_child;[exact At|apply seq_right_run;exact G]|exact Run].
Qed.

Definition storage_miss:=match function_body guestFn_account_has_storage with
|DecCall _ _ _ _ (Seq _ (Seq _ (Seq _ tail)))=>tail|_=>panLang.Skip end.

Theorem storage_miss_path root(start s t:S) key v:
reached root start (function_body guestFn_account_has_storage)s ->code s=guest_table ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_account_has_storage,s)=(Some(panSem.Return v),t) ->
state_frame t=state_frame s \/
exists x y,reached root start storage_miss x /\state_frame x=state_frame s /\has_word x(strlit "addr")key /\
evaluate(storage_miss,x)=(Some(panSem.Return v),y) /\state_frame t=state_frame y.
Proof.
intros At C K Run.
cbn[function_body body guestFn_account_has_storage]in At,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)
as(vs & b & ls & rt & val & mid & last & A & L & _ & Get & Post & Tail & Frame & _).
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(get_return_frame (set_locals ls(dec_clock s)) mid _ C Get)as Eq.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(U:has_word u(strlit "addr")key)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(storage_guard_path _ _ _ _ _ _ _ _ _ Post Tail)as[Early|(Next & Hs)];[left;exact(eq_trans Frame(eq_trans Early Eq))|].
lazymatch type of Hs with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl Hs)as(x & Lookup & Rest)end.
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
destruct(returning_local_call u x (Some(strlit "m")) (strlit "htab_get") _ Lookup)
as(pc & ll & sh & rv & y & (args & _ & Look & _) & Read & Exit & Loc).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu D Look)as ->.
assert(Fx:state_frame x=state_frame s)by exact(eq_trans Exit(eq_trans(get_return_frame (set_locals ll(dec_clock u))y _ Cu Read)Eq)).
lazymatch type of Rest with evaluate(?q,_)=_=>assert(Reach:reached root start q x)by(eapply reached_child;[exact Next|apply seq_right_run;exact Lookup])end.
destruct(storage_guard_path _ _ _ _ _ _ _ _ _ Reach Rest)as[Early|(Miss & Body)];[left;exact(eq_trans Frame(eq_trans Early Fx))|].
right;exists x,last;refine(conj Miss(conj Fx(conj _(conj Body Frame)))).
unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact U.
Qed.
End Qz241a.

Module Qz241b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1c6 Qz240c Qz2419 Qz241a Qz3 Qz1 Qz14b Qz2c Qz81 Qz54 Qzbfc Qz679 Qz5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.




Definition storage_witness:=match storage_miss with Seq _ tail=>tail|_=>panLang.Skip end.

Lemma storage_root_path root(start s t:S) v:
reached root start storage_witness s ->code s=guest_table ->
evaluate(storage_witness,s)=(Some(panSem.Return v),t) ->
exists x y rv,reached root start (function_body guestFn_ws_storage_root_of)x /\
state_frame x=state_frame s /\evaluate(function_body guestFn_ws_storage_root_of,x)=(Some(panSem.Return rv),y) /\
state_frame t=state_frame y.
Proof.
intros At C Run.
cbn[storage_witness storage_miss function_body body guestFn_account_has_storage]in At,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)
as(vs & b & ls & rt & val & mid & last & A & L & Site & Get & _ & Tail & Frame & _).
assert(D:FLOOKUP guest_table(strlit "ws_account_has_storage")=Some([(strlit "addr",One)],(function_body guestFn_ws_account_has_storage,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
assert(Fm:state_frame t=state_frame mid).
{ rewrite Frame;lazymatch type of Tail with evaluate(?q,?st)=_=>exact(pure_frame q eq_refl st last _ (eq_trans(evaluate_code_invariant _ _ _ _ Get)C) Tail)end. }
cbn[function_body body guestFn_ws_account_has_storage]in Site,Get.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Get)
as(args & pc & bindings & sh & rv & y & fin & Args & Look & To & Storage & Post & End & Final & _).
assert(Fn:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists;exists y,rv;refine(conj To(conj eq_refl(conj Storage _))).
rewrite Fm,Final.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Post End)
as(aa & bb & ll & rr & res & z & stop & _ & Lookup & _ & Compare & _ & Rest & Exit & _).
assert(Cy:code y=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Storage)C).
assert(Eq:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Eq Lookup)as ->.
rewrite Exit;transitivity(state_frame z).
- lazymatch type of Rest with evaluate(?q,?st)=_=>exact(pure_frame q eq_refl st stop _ (eq_trans(evaluate_code_invariant _ _ _ _ Compare)Cy) Rest)end.
- lazymatch type of Compare with evaluate(_,?st)=_=>exact(comparison_preserves_frame st z _ Cy Compare)end.
Qed.

Local Abbreviation mark_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem deploy_writers root(start s t:S) key v:
reached root start deploy_checks s ->code s=guest_table ->has_word s(strlit "addr")key ->
evaluate(deploy_checks,s)=(Some(panSem.Return v),t) ->
state_frame t=state_frame s \/
exists x y a b r q,
reached root start (function_body guestFn_record_pre_state_read)x /\
state_frame x=state_frame s /\has_word x(strlit "addr")key /\
evaluate(function_body guestFn_record_pre_state_read,x)=(Some(panSem.Return r),y) /\
reached root start (function_body guestFn_ws_storage_root_of)a /\
state_frame a=state_frame y /\
evaluate(function_body guestFn_ws_storage_root_of,a)=(Some(panSem.Return q),b) /\
state_frame t=state_frame b.
Proof.
intros At C K Run.
destruct(deploy_storage_path _ _ _ _ _ _ At C K Run)as[Same|(u & z & rv & To & Eu & Ku & Lookup & Ez)];[now left|].
assert(Cu:code u=guest_table)by exact(eq_trans(f_equal (@code 64 HostMemory.HostMemory) Eu)C).
destruct(storage_miss_path _ _ _ _ _ _ To Cu Ku Lookup)as[Same|(m & n & Site & Em & Km & Miss & En)].
{ left;exact(eq_trans Ez(eq_trans Same Eu)). }
change(reached root start (Seq mark_call storage_witness)m)in Site.
destruct(returning_sequence mark_call storage_witness m n rv eq_refl Miss)as(before & Mark & End).
assert(Visit:reached root start storage_witness before)by(eapply reached_child;[exact Site|apply seq_right_run;exact Mark]).
assert(Cm:code m=guest_table)by exact(eq_trans(f_equal (@code 64 HostMemory.HostMemory) Em)Cu).
destruct(storage_root_path _ _ _ _ _ Visit (eq_trans(evaluate_code_invariant _ _ _ _ Mark)Cm) End)
as(a & b & q & Hit & Start & Body & Exit).
destruct(returning_local_call m before None _ _ Mark)as(pc & l & sh & r & y & (vs & Args & LookupM & Tick) & Write & Out & Loc).
assert(Enter:Qz81.entry_call m (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite Km in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in LookupM;rewrite Cm,Fn in LookupM;destruct(_ && _)%bool in LookupM;[injection LookupM as <- <- <-|discriminate LookupM].
lazymatch type of Write with evaluate(_,?x)=_=>right;exists x,y,a,b,r,q end.
refine(conj _(conj (eq_trans Em Eu)(conj eq_refl(conj Write(conj Hit(conj (eq_trans Start Out)(conj Body (eq_trans Ez(eq_trans En Exit))))))))).
eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|eapply called_run;exact Enter].
Qed.
End Qz241b.

Module Qz241c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz21bf Qz240e Qz2408 Qz2406 Qz238f Qz2299 Qz2414 Qz235a Qz2243 Qz2362 Qz2351 Qz2418 Qz1f39 Qz241b Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qzde Qzd52 Qz18 Qz1c4d Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1e Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition collision_run (post last:S) ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\has_word z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec (ev+n2w 112)%w z /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell z ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_collision input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
checked_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
collision_run post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
set(C:=Live ev rec (ev+n2w 112)%w).
set(Hold:=fun u:S=>runtime_tables_owning u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,state_frame b=state_frame a ->Ok a ->Ok b).
{ intros a b E (I & H & Keep).
refine(conj (paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal (@memory_globals HostMemory.HostMemory)E)(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)I)
(conj (owning_state_frame a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Mx) Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries m bs tx msg fence first ca (ex_intro _ owns(conj Rm Own)) Al (proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark) Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La & Ra & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(gas_positions x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj (ex_intro _ owns(conj Rz Own))(conj Tail End)))))))).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qz241c.

Module Qz241d.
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
Import Parameters.

Import Qz1f51 Qz20b3 Qz20a9 Qz20ad Qz20a8 Qz1bf7 Qz1f47 Qzd4 Qz1 Qz2ee Qz3c9 Qz1899 Qz189f Qzfb0 Qz1a9 Qz4a Qz18c6 Qz127b Qz18a0 Qz473 Qz477 Qz1b29 Qz1b35 Qz1b38 Qz18 Qz1374 Qz2c Qz188c Qz10 Qz1b42 Qz81 Qz54 Qz55 Qz1981 Qz1377 Qz165f Qze3 Qzf0d Qz5 Qz1e Qzc Qz12c1 Qze63 Qz159 Qz63.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.


Definition log_range_origin {F}(a z:state 64 F) ev rec tail l (hp:word 64):=
xinv ev rec tail l z /\
(forall b len,relocated_segment z ev b len ->relocated_segment a ev b len) /\
exists top,heap_ptr_at z top /\ vector_origin a z l (w2n hp) top.

Lemma caught_range_origin {F}(a u out:state 64 F) root stack ev rec tail l (hp:word 64) exn:
mapped u ->nested_frames root stack((ev,rec)::tail) ->log_range_origin a u ev rec tail l hp ->
FLOOKUP(locals u)(strlit "err")=Some exn ->evaluate(frame_error_call,u)=(None,out) ->
log_range_origin a out ev rec tail l hp.
Proof.
intros Mu N (Xu & Back & top & Htop & Origin) Er Handler.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(xinv_caught u out root stack ev rec tail l exn Mu N Xu Er Handler)as Xo.
destruct(caught_handler_body u out exn(proj1 Mu)Er Handler)as(err & ls & u' & v & -> & Arg & Body & End).
set(entry':=set_locals ls(dec_clock u))in *.
pose proof Xu as(((Evu & Curu & Emu & _) & _ & _) & _).
destruct(exception_frame_keys entry' u' ev rec err v(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mu Emu Evu Curu Fe Gap Arg Body)as(Keys & Keep).
pose proof(executing_stack_floor u ev rec(proj1 Xu))as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/(w2n rec+104<=w2n x /\w2n x<w2n ev) \/w2n ev+280<=w2n x \/x=(ev+n2w 136)%w) ->handler_outside ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
(destruct X as[X|[X|[X|X]]];[rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite !Off in X by lia;lia])|].
intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(MemO:memory out=memory u')by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals u')by exact(f_equal(@globals 64 F)End).
pose proof Xu as(_ & ((tab & keys & nodes & ord & cp & size & stride & P136 & _ & Order & Log & Rb & Lh & _) & _) & _ & L).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
split;[exact Xo|split].
- intros b len Seg;apply Back;apply(relocated_back_five u out ev tab b len P136);[|intros i Ii|exact Seg].
+ rewrite MemO;apply Keep;apply Gen;right;right;right;reflexivity.
+ rewrite MemO;apply Keep;apply Gen;right;left;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- exists top;split.
+ unfold heap_ptr_at;rewrite GO,(Keys(strlit "heap_ptr")ltac:(cbn;tauto));exact Htop.
+ apply(vector_origin_frame a u out l _ top top Origin (N.le_refl _)).
destruct Log as(l0 & d & n & c & Slot & _ & _ & Upper & _).
rewrite L in Slot;injection Slot as <-. specialize(Lh l L).
intros i Ii;unfold gas_cell;rewrite MemO;apply Keep;apply Gen;right;left.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem log_dispatch_range {F}(start a out:state 64 F) root stack ev rec tail l op gas height bs tx msg fence first hp:
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->
heap_ptr_at a hp ->w2n hp<=scratchStart ->
(forall en owns,state_frame en=state_frame a ->runtime_tables_owning en bs tx msg fence first owns ->
packet_state en ev rec tail ->frame_log_storage en ev l hp (heap_frozen en hp bs tx msg owns tail)) ->
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer a ev ->guest_arenas a ->gas_cell a ev 16=Word height ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->
len_aligned a ev ->evaluate(frame_dispatch_call,a)=(None,out) ->
log_range_origin a out ev rec tail l hp.
Proof.
intros C H Hi Storage Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(P:=fun z:state 64 F=>log_range_origin a z ev rec tail l hp).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF (X & Back & top & Htop & O).
split;[apply(xinv_data x y root stack ev rec tail l N);[change(memory_globals(state_frame y)=memory_globals x);rewrite SF;reflexivity|exact(f_equal(@memaddrs 64 F)SF)|exact X]|].
split;[intros b len Seg;apply Back;change(relocated_segment(state_frame x)ev b len);rewrite <-SF;exact Seg|].
exists top;change(heap_ptr_at(state_frame y)top /\vector_origin a(state_frame y)l(w2n hp)top);rewrite SF;auto. }
set(en_d:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w op)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(log_dispatch_frame en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:state_frame en=state_frame a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:memory_globals en=memory_globals a)by(unfold memory_globals;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(xinv_data a en root stack ev rec tail l N MG Dom Lx)as Xen.
pose proof Xen as(Sen & Pen & _).
pose proof Sen as((Ev & _) & _).
assert(Bfen:placed_frame_buffer en ev)by exact(buffer_data_transfer a en ev MG Bf).
assert(Baen:guest_arenas en)by(unfold guest_arenas,arena_pointers in *;rewrite G;exact Ba).
assert(H16e:gas_cell en ev 16=Word height)by(unfold gas_cell in *;rewrite Mem;exact H16).
assert(G64e:gas_cell en ev 64=Word gas)by(unfold gas_cell in *;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:log_meter en ev rec l en).
{ split;[exact(conj Sen(watched_logs_start en ev rec tail l Fe Xen))|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(metered_data a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite G;exact H).
pose proof(reserved_chain_mg a en _ _ _ _ _ _ Mem G Dom Be C)as(owns & Ren & Res).
pose proof(log_packet_body start en root stack ev rec tail l hp bs tx msg fence first owns _ gas height Ms Root Men N Ren Hen Hi Pen Nt Nb Ev H16e G64e Gas)as PP.
pose proof(log_inv_entry en hp bs tx msg fence first owns ev rec tail l Xen Bfen Baen Ren Hen)as Base.
assert(Lf:launch_flow o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)(heap_frozen en hp bs tx msg owns tail)en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply vector_origin_start|]. exact(Storage en owns SFa Ren Pen). }
destruct(PP en o zz(reached_root _ _)(conj Base Init) Body Lf)as((Xz & Bfz & Baz & (Fz & Ff) & Kb & Kt & Dz & Bez & stop & Hst & Ast & Sp) & (_ & _ & _ & _ & _ & top & _ & Origin & d & n & c & Htop & _)).
split;[exact Xz|split].
- intros b len Seg;change(relocated_segment(state_frame a)ev b len);rewrite <-SFa.
destruct Pen as((tab & keys & nodes & ord & cp & size & stride & P136 & _) & _).
destruct(Ff ev rec (or_introl eq_refl) tab P136)as(K136 & Kh).
exact(relocated_back_five en zz ev tab b len P136 K136 Kh Seg).
- exists top;split;[exact Htop|].
change(vector_origin(state_frame a)zz l(w2n hp)top);rewrite <-SFa;exact Origin. }
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a out _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & HH & _)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof(Pcl z u eq_refl (Transfer z _ Run eq_refl))as U.
assert(Mu:mapped u)by exact(mapped_preserved _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
exact(caught_range_origin a u out root stack ev rec tail l hp exn Mu N U Er Handler).
Qed.


Theorem active_log_range {F}(start a out:state 64 F) root stack ev rec tail l op gas height bs tx msg fence first hp:
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->
heap_ptr_at a hp ->w2n hp<=scratchStart ->
reserved_log a bs tx msg fence first ev ->
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer a ev ->guest_arenas a ->gas_cell a ev 16=Word height ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->
len_aligned a ev ->evaluate(frame_dispatch_call,a)=(None,out) ->
log_range_origin a out ev rec [] l hp.
Proof.
intros C H Hi Res Ms Site Range Fetch M N X Bf Ba H16 G64 Gas Al Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct X as(S & (A & _) & B & L).
assert(X:xinv ev rec [] l a).
{ split;[exact S|split;[|exact(conj B L)]].
split;[exact A|split;[intros p r []|intros tab stride _ _ _ p r b len []]]. }
assert(C0:reserved_chain a bs tx msg fence first[(ev,rec)]).
{ destruct C as(owns & Rt & Keep);exists owns;split;[exact Rt|].
intros p r [I|[]];exact(Keep p r (or_introl I)). }
refine(log_dispatch_range start a out rec [] ev rec [] l op gas height bs tx msg fence first hp
C0 H Hi _ Ms Site Range Fetch M (single_frame ev rec Fe Gap) X Bf Ba H16 G64 Gas Al Call).
intros en owns Eq Rt Pen.
refine(reserved_frozen_log en ev rec [] l bs tx msg fence first hp owns Pen _
(reserved_log_transfer a en _ _ _ _ _ _ Eq Res) _ Rt _ Hi).
- change(gas_cell(state_frame en)ev 88=panSem.Word l);rewrite Eq;exact L.
- intros l0 d c _ _ _ _ _ p r b len [].
- change(heap_ptr_at(state_frame en)hp);rewrite Eq;exact H.
Qed.
End Qz241d.

Module Qz241e.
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
Import Parameters.

Import Qz241d Qz20a8 Qz1f47 Qz182f Qz1321 Qzf0d Qz1828 Qz189f Qzd4 Qz159 Qz670 Qzc08.
Open Scope N_scope.
Import ListNotations.

(* Both layouts use the same rows. Thus even if the second heap is larger,
   every table segment ends before the new allocation starts. *)
Lemma reserve_after_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm data len:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->
w2n hp<=w2n data ->24<=len ->w2n data+len<=w2n stop ->
w2n msg+176<=w2n data /\exists owns,runtime_tables_owning t bs tx msg fence first owns /\owns data len.
Proof.
intros(_ & _ & _ & _ & _ & _ & MF & FH & _ & _ & _ & _ & _ & G & _)
(Pt & Al & Lim & B & T & Fm & M & H & Bs & Ts & Bl & Tr & Wa & (Ready & Peer) & Nd & _) Low Size End.
split;[lia|].
exists(fun b k=>b=data /\k=len);split;[|auto].
exists stop,old,fresh,warm;do 13(split;[assumption|]).
split.
- split;[|exact Peer]. intros r I;split;[exact(proj1(Ready r I))|].
intros b k c m (-> & ->) Seg;right.
pose proof(ready_segments_below s hp r c m (proj1(proj1 G r I)) Seg);lia.
- split;[exact Nd|]. intros b k (-> & ->);lia.
Qed.

Lemma reserve_log_range {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm ev rec l:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->
preserves_reservations s t bs tx msg fence first ->
gas_cell s ev 88=panSem.Word l ->reserved_log s bs tx msg fence first ev ->
log_range_origin s t ev rec [] l hp ->
gas_cell s l 16<>panSem.Word(n2w 1) ->
reserved_log t bs tx msg fence first ev.
Proof.
intros Before After Keep L Res ((_ & _ & _ & Slot) & _ & top & Ptr & O) Big l0 data c L0 D C Small Low.
rewrite Slot in L0;injection L0 as <-.
destruct(O data c D C Small)as[(D0 & C0)|(Floor & Span & _ & [Size|Tiny])];[| |contradiction].
- destruct(Res l data c L D0 C0 Small Low)as(A & owns & Rt & R).
split;[exact A|exists owns;exact(conj(Keep owns Rt)R)].
- pose proof(proj1 After)as H. unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
exact(reserve_after_layout s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm data (8*c)
Before After Floor ltac:(lia) Span).
Qed.

Import Qz1f4a Qz1377.

Lemma log_packet_origin {F}(s t:state 64 F)ev rec l hp:
gas_cell s ev 88=panSem.Word l ->log_range_origin s t ev rec [] l hp ->
forall b len,packet_allocations t ev b len ->
packet_allocations s ev b len \/w2n hp<=w2n b.
Proof.
intros L ((_ & _ & _ & Slot) & Back & top & _ & O) b len [Del|(l0 & c & S & D & C & Small & Low & E)].
- left;left;exact(Back b len Del).
- rewrite Slot in S;injection S as <-.
destruct(O b c D C Small)as[(D0 & C0)|(Floor & _)];[|now right].
left;right;exists l,c;auto 8.
Qed.

Lemma log_packet_apart {F}(s t:state 64 F)ev rec l hp r:
gas_cell s ev 88=panSem.Word l ->log_range_origin s t ev rec [] l hp ->
(forall c k,instance_segments r c k ->w2n c+k<=w2n hp) ->
apart_from(packet_allocations s ev)r ->apart_from(packet_allocations t ev)r.
Proof.
intros L Range Below Old b len c k P Seg.
destruct(log_packet_origin s t ev rec l hp L Range b len P)as[Prev|Low].
- exact(Old b len c k Prev Seg).
- right;specialize(Below c k Seg);lia.
Qed.
End Qz241e.

Module Qz241f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2375 Qz2376 Qz23f6 Qz241e Qz2389 Qz19d2 Qz1386 Qz44f Qz41a Qz1c1d Qze0 Qz1c74 Qz1323 Qz1321 Qz18 Qz2c Qz12fe Qzf0d Qz5 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).


Import alignment.



Theorem reserve_address (h u prior pre:S) ca second bs pl rows n bo arr tx log builder msg fence first:
mapped h ->Scratch h ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
evaluate(creation_cut true second,h)=(None,prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->
heap_ptr_at prior ca ->w2n ca+24<=w2n(heap_next ca(n2w 24)) ->
w2n sponge_frontier<=w2n bs ->
lookup_handles prior bs pl rows n bo arr tx log builder msg fence first ->
lookup_handles pre bs pl rows n bo arr tx log builder msg fence first ->
exists owns,runtime_tables_owning pre bs tx msg fence first owns /\owns ca 24.
Proof.
intros M ScratchH Path Cut Exec Hp Room Floor Ix Now.
destruct(lookup_layout_exists prior _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L & _).
pose proof(heap_fold prior ca hp Hp(proj1 L))as Eq;subst hp.
pose proof L as(_ & Al & Limit & BT & Th & Fm & Msg & Top & FH & _).
destruct(allocation_writer_frame h u prior pre ca second M ScratchH Path Cut Exec Hp ltac:(lia) Limit)as(New & Low & High).
destruct(evaluate_invariants _ _ _ _ Cut)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(D' & _ & B' & _).
pose proof Now as(((endp & os & fs & ws & Pend & _ & Cap & _ & _ & _ & _ & _ & Bs & Ts & _) & _) & _).
pose proof(heap_fold pre _ _ New Pend)as Eq;subst endp.
pose proof L as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory pre a=memory prior a).
{ intros a C.
exact(Low a (N.le_trans _ _ _ Floor(lookup_layout_above_block prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C))
(lookup_layout_below prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)). }
pose proof(runtime_lookup_layout_frame prior pre bs pl rows n bo arr tx log builder msg fence first ca
(heap_next ca(n2w 24)) old fresh warm L New (aligned_heap_next ca _) ltac:(lia)
(eq_trans Bs(eq_sym Bs0))(eq_trans Ts(eq_sym Ts0))(eq_trans D'(eq_sym D))(eq_trans B'(eq_sym B)) Keep)as After.
exact(proj2(reserve_after_layout prior pre bs pl rows n bo arr tx log builder msg fence first ca
(heap_next ca(n2w 24)) old fresh warm ca 24 L After (N.le_refl _) (N.le_refl _) Room)).
Qed.
End Qz241f.

Module Qz2420.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2ef Qz238f Qz3 Qz1 Qz1c1f Qz318 Qz2c8 Qz42 Qze0 Qz2c Qz81 Qz5 Qzae5 Qz2070.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.


Fixpoint preserves_to (mark:prog 64->bool) k p:bool:=
if mark p then true else match p with
|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(k=name)) && preserves_to mark k q
|Seq a b=>framed k a && preserves_to mark k b
|_=>false end.
Lemma path_local mark target (t:S) p s k:
caller_path mark target t p s ->preserves_to mark k p=true ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Path;induction Path as[Hit|name sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|name sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];[reflexivity|..];
cbn[preserves_to];rewrite Off;intros Test;apply Bool.andb_true_iff in Test as(First & Rest);rewrite(IH Rest).
- exact(unshadowed [k] name st st v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity) k (or_introl eq_refl)).
- exact(framed_sound k a First st mid None Step Logic.I).
- exact(unshadowed [k] name st mid v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity) k (or_introl eq_refl)).
Qed.
Definition nonce_bad:=Eval vm_compute in grow_bad gc_m2 [] 20.
Definition nonce_clear f:=negb(member_name nonce_bad f).
Lemma collision_sources:
forallb(excluded_entry gc_m2 nonce_clear)(functions guestAst)=true /\
checked_spine gc_m2 nonce_clear after_sender=true /\gc_m2 gc_t2=true /\
preserves_to gc_m2 (strlit "sender_address") after_sender=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem collision_sender (x z t:S) ls rt val addr:
code x=guest_table ->
Qz81.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
code post=guest_table ->reached after_sender post gc_t2 t ->
has_word t(strlit "sender_address")addr.
Proof.
intros C (vs & Args & Look & _) Key post Cp To.
destruct collision_sources as(Closed & Spine & Mark & Prefix).
pose proof(spine_caller_path _ _ Closed _ Spine post t _ Cp To Mark)as Path.
pose proof(path_local _ _ _ _ _ _ Path Prefix)as Keep.
unfold has_word;rewrite Keep;unfold post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(m & -> & L & _).
unfold has_word in Key;cbn[set_locals locals]in Key;rewrite L in Key;injection Key as ->.
cbn[sender_args extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "sender_address"))eqn:W in Args;[injection Args as ->;exact W|discriminate Args].
Qed.
End Qz2420.

Module Qz2421.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2406 Qz238f Qz2407 Qz3 Qz1 Qz1c1f Qz8b1 Qz1b26 Qz18 Qze89 Qz2c Qz81 Qz54 Qz679 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.

Definition nonce_call:prog 64:=panLang.Call(Some(None,None))(strlit "increment_nonce")sender_args.
Definition nonce_tail (hit:bool):=if hit then match gc_col with Seq _ q=>q|_=>panLang.Skip end else
match gc_rest2 with Dec _ _ _ (Seq _ (Seq _ q))=>q|_=>panLang.Skip end.
Definition nonce_arm (hit:bool):=Seq nonce_call(nonce_tail hit).
Lemma collision_stops (s t:S):evaluate(gc_col,s)<>(None,t).
Proof.
intro E.
change(evaluate(nonce_arm true,s)=(None,t))in E.
do 4 (lazymatch type of E with evaluate(?p,?u)=_=>let a:=fresh in let b:=fresh in
destruct(seq_split _ _ _ _ _ E)as[(a & _ & b)|(Bad & _)];[clear E;rename b into E|contradiction]end).
lazymatch type of E with evaluate(_,?u)=_=>change(evaluate(panLang.Return(panLang.Const(n2w 0)),u)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
Qed.

Lemma nonce_split (s t:S) r:
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(gc_t2,s)=(r,t) ->
(reached gc_t2 s (nonce_arm true)s /\evaluate(nonce_arm true,s)=(r,t)) \/
(reached gc_t2 s gc_rest2 s /\evaluate(gc_rest2,s)=(r,t)).
Proof.
intros F E;rewrite(proj2 gc_cut2)in E|-*.
destruct(seq_split _ _ _ _ _ E)as[(m & Guard & Tail)|(_ & Guard)].
- pose proof(reached_child _ _ _ _ _ _ (reached_root (Seq(If gc_c2 gc_col panLang.Skip) gc_rest2)s)(seq_right_run _ _ _ _ Guard))as R.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s gc_c2)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;[exact(False_rect _(collision_stops s m Guard))|].
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-.
right;exact(conj R Tail).
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s gc_c2)as[[[w]| |]|]eqn:C in Guard;try solve[destruct F as[(v & ->)|(v & ->)];discriminate Guard].
destruct(negb _)eqn:B in Guard;[|rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;destruct F as[(v & ->)|(v & ->)];discriminate Guard].
left;split;[|exact Guard].
pose proof(branch_run gc_c2 gc_col panLang.Skip s w C)as Step;rewrite B in Step.
exact(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root (Seq(If gc_c2 gc_col panLang.Skip) gc_rest2)s)(seq_left_run _ _ _))Step).
Qed.

Lemma nonce_route (s t:S) ev r:
mapped s ->active_child s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(gc_t2,s)=(r,t) ->
exists hit u last,reached gc_t2 s (nonce_arm hit)u /\gas_step s u ev /\gas_locals s u /\
evaluate(nonce_arm hit,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M A F E.
destruct(nonce_split _ _ _ F E)as[(Site & Done)|(Site & Run)].
{ exists true,s,t;refine(conj Site(conj _(conj _(conj Done eq_refl))));repeat split;intros;reflexivity. }
set(slot:=match gc_rest2 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end).
set(store:=match gc_rest2 with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot (Seq store(nonce_arm false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(nonce_arm false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached gc_t2 s (Seq store(nonce_arm false))x).
{ eapply reached_child;[exact Site|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:gas_phrase ev store)by(apply gas_write;vm_compute;reflexivity).
assert(L:gas_locals s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u & Write & Tail)|(Bad & Write)].
- destruct(G x u None M A (or_introl eq_refl)Write)as(Step & Loc).
exists false,u,last;refine(conj (reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(conj Tail eq_refl)))).
intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try (destruct F as[(v0 & ->)|(v0 & ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0 & ->)|(v0 & ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.

Lemma nonce_run (u last:S) hit addr o:
mapped u ->has_word u(strlit "sender_address")addr ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_arm hit,u)=(o,last) ->
exists en fin rv after,reached (nonce_arm hit) u (function_body guestFn_increment_nonce)en /\
state_frame en=state_frame u /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\locals after=locals u /\
reached (nonce_arm hit) u (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,last).
Proof.
intros Mu Key Flow Run;unfold nonce_arm in Run.
destruct(seq_split _ _ _ _ _ Run)as[(after & Call & Tail)|(_ & Bad)].
2:{ exfalso;pose proof Bad as B.
unfold nonce_call in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(evm_free_sound(nonce_call,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(returning_local_call u after None _ _ Call)as(pc & l & sh & rv & fin & (vs & Args & Lookup & Tick) & Body & Out & Loc).
assert(Enter:Qz81.entry_call u (strlit "increment_nonce") sender_args pc l sh)by(exists vs;auto).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mu),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin,rv,after end.
refine(conj _(conj eq_refl(conj eq_refl(conj Body(conj Out(conj Loc(conj _ Tail))))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Enter].
- eapply reached_child;[apply reached_root|apply seq_right_run;exact Call].
Qed.
End Qz2421.

Module Qz2422.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz2420 Qz241c Qz2408 Qz2406 Qz238f Qz2421 Qz2243 Qz2351 Qz8b7 Qzd4 Qz3 Qz1 Qzde Qz1ebf Qzd52 Qz18 Qz2ac Qz81 Qz54 Qze3 Qzf0d Qz5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition nonce_entry (post last:S) ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\separated_block_account_key bs addr /\
Live ev rec (ev+n2w 112)%w en /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell en ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_nonce (x z last:S) ls rt val addr ev rec ca o:
code x=guest_table ->
Qz81.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->separated_block_account_key bs addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
collision_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
nonce_entry post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(collision_sender x z p ls rt val addr C Ent A (proj1 M) At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp (proj1(proj1 St)) F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
assert(K:has_word u(strlit "sender_address")addr)by(unfold has_word;rewrite Loc by(right;reflexivity);exact Sender).
destruct(nonce_run u stop hit addr o (path_mapped _ _ _ _ Mp To) K F Arm)
as(en & fin & rv & after & Site & Init & Arg & Body & Out & Names & Next & Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G & D & B & W).
refine(conj(eq_trans(f_equal (@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal (@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal (@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le & _ & Hold).
destruct(gas_positions p p en ev rec Fr Gap (fun _ _=>eq_refl) G)as(Re & Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj Key(conj Le(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
End Loss.
End Qz2422.

Module Qz2423.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2373 Qz2262 Qz2254 Qz2243 Qz1f39 Qz1f3a Qz8b7 Qz3 Qz1eb6 Qz1 Qz1a9 Qz4a Qz1aad Qz1ebf Qzd52 Qz18 Qzdf7 Qz81 Qz5 Qz670 Qz12ab Qz1e Qz8c5.
Import Qzde Qz188a Qz1cf9 Qz1c23 Qz2b5 ProtectedGlobal.
Open Scope N_scope.


Import SourceSemantics Parameters.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).





Local Example commit_keys:forallb(fun key=>call_global_check key (preserves_key key 14)
(function_body guestFn_modify_state_commit)) frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem nonce_commit input ctxt s0 k d kb ev rec (u t:S) v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_modify_state_commit)u ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped u ->has_word u(strlit "addr")addr ->separated_block_account_key bs addr ->
Live ev rec (ev+n2w 112)%w u ->
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state t ev rec /\
switch_heap u t bs tx msg fence first /\
(forall q,scratchStart<=w2n q ->memory t q=memory u q).
Proof.
intros D start Site Path Order Before After (ws & item & L & _ & _ & _ & _ & _ & _ & Seed)
Fr Gap M Arg Key (((_ & Stack & _) & ((Rows & _) & _) & ((Ix & _) & Fields & Links) & _) & _) Run.
pose proof(Rows L Seed)as At.
destruct(row_transfer_tables u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
destruct At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Range:separated_account_commit_key tx addr).
{ destruct Key as[Low|Hi];[left;lia|now right]. }
destruct(commit_with_message u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Range Run)
as(New & NewIndexes & NewFloor & NewLinks & High & Message).
pose proof(covered_account_commit u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Range Run)as Cov.
refine(conj (conj New(conj NewIndexes(conj NewFloor NewLinks))) (conj _(conj _ High))).
{ refine(executing_stack_high_keys u t ev rec Fr Gap _ _ Stack).
- intros key I;pose proof commit_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound key _ (preserves_key_sound key 14) _ (Check key I) u t _ (proj1 M) Run).
- destruct(executing_scratch_ptr u ev rec Stack)as(sp & _ & Low & Cap').
intros q BoundQ;apply High;lia. }
split.
- intros owns R;exact(proj1(proj2 Cov owns R)).
- split.
+ intros i I;apply Message;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia.
+ split;apply NewLinks;cbn[Qz8c5.tx_rows List.In];tauto.
Qed.
End Loss.
End Qz2423.

Module Qz2424.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c6 Qz3 Qz1 Qz4a Qze0 Qzc20 Qz18 Qz67 Qz2ac Qz5c Qz54 Qze1 Qz81 Qz679 Qze3 Qz159 Qzddd Qz173 Qz8f Qz17a Qz4f.
Import Qz5.
Import Qz12a8.
Import Parameters.
Import Qz23b0 Qz42.
Open Scope N_scope.


Local Abbreviation nonce_body:=(function_body guestFn_increment_nonce).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example nonce_shape:
nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.

Local Example nonce_callee_bindings:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:
has_word s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn [eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base [Word(x+y)%w](memaddrs s)(memory s) with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base [Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Below].
apply(misses_words_sound a base [Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:
has_word s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn [eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base [Word(x+y)%w](memaddrs s)(memory s) with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base [Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Ne].
apply(misses_words_sound a base [Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.


Local Opaque evaluate guest_table.
Theorem nonce_to_commit_full {F}(s t:state 64 F)ret addr:
mapped s ->has_word s(strlit "addr")addr ->
(forall en loaded value,reached nonce_body s getter en ->state_frame en=state_frame s ->
has_word en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,heap_ptr_at loaded hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->
exists en loaded value u last v hp next,
reached nonce_body s getter en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
reached nonce_body s commit u /\has_word u(strlit "addr")addr /\fresh_output loaded u hp next /\table_heap_frame loaded u hp next /\
evaluate(commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros Map Addr Position Run.
rewrite nonce_shape in Run.
destruct(returning_binding_state _ _ _ _ _ nonce_body s s t ret ltac:(rewrite <-nonce_shape;apply reached_root)Run)
as(vs & body & ls & rt & value & loaded & finish & Args & Lookup & ReadAt & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Arg:forall key,has_word s(strlit "addr")key ->has_word(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in LocalKey;rewrite LocalKey in Args;injection Args as <-.
destruct(Qz2ef.unary_entry_value _ _ _ _ _ _ _ _ (proj1 nonce_callee_bindings) Lookup)as(w & E & Name & _).
injection E as <-;exact Name. }
destruct(Position _ _ _ ReadAt eq_refl (Arg addr Addr) ReadRun)as(hp & Heap & Align & Cap).
destruct(returning_sequence nonce_copy (Seq nonce_store nonce_finish) before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied (strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)
Heap Align Cap Copy)as(Ptr & Fit & NamesCopy & Frame & HighCopy).
destruct(returning_sequence nonce_store nonce_finish copied finish ret eq_refl Suffix)
as(updated & Store & Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Store))as AtFinish.
destruct(returning_sequence nonce_commit (panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)
as(saved & CommitRun & End).
apply return_zero_state in End;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)
as(pc & ls' & rt' & v & last & Entry & Body & Exit & Bind).
pose proof Entry as(vs' & Args' & Lookup' & Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,has_word s(strlit "addr")key ->
has_word(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:has_word updated(strlit "addr")key).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I),
(framed_sound (strlit "addr") nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:has_word updated(strlit "a")hp).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn [nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names & Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_ & Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n heap_limit=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_ & Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & B & _).

exists (set_locals ls(dec_clock s)),loaded,value,(set_locals ls'(dec_clock updated)),last,v,hp,(heap_next hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj (Arg addr Addr)(conj ReadRun(conj AtCommit
(conj (CommitArg addr Addr)(conj _(conj _(conj Body _))))))))).
- constructor;cbn [set_locals dec_clock globals memory].
+ exact OldPtr.
+ change(heap_ptr_at updated (heap_next hp(n2w 56)));unfold heap_ptr_at;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ intros key Ne;change(FLOOKUP(globals updated)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+ exact(eq_trans D Domain).
+ exact(eq_trans B Byte).
+ intros a _ Below;change(memory updated a=memory before a);rewrite Stable by exact Below;exact(Older a Below).
+ exact High.
- change(table_heap_frame loaded (set_locals ls'(dec_clock updated)) hp (heap_next hp(n2w 56))).
constructor.
+ exact OldPtr.
+ change(heap_ptr_at updated (heap_next hp(n2w 56)));unfold heap_ptr_at;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ change(FLOOKUP(globals updated)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+ change(FLOOKUP(globals updated)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+ exact(eq_trans D Domain).
+ exact(eq_trans B Byte).
+ intros a Below;change(memory updated a=memory before a);rewrite Stable by exact Below;exact(Older a Below).
- change(state_frame saved=state_frame last);exact Exit.
Qed.

Theorem nonce_to_commit {F}(s t:state 64 F)ret addr:
mapped s ->has_word s(strlit "addr")addr ->
(forall en loaded value,reached nonce_body s getter en ->state_frame en=state_frame s ->
has_word en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,heap_ptr_at loaded hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->
exists en loaded value u last v hp next,
reached nonce_body s getter en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
reached nonce_body s commit u /\has_word u(strlit "addr")addr /\fresh_output loaded u hp next /\
evaluate(commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros M A R Run.
destruct(nonce_to_commit_full s t ret addr M A R Run)as(en & loaded & value & u & last & v & hp & next &
Path & E & Arg & Read & Visit & Key & Fresh & _ & Body & End).
exists en,loaded,value,u,last,v,hp,next.
exact(conj Path(conj E(conj Arg(conj Read(conj Visit(conj Key(conj Fresh(conj Body End)))))))).
Qed.
End Qz2424.

Module Qz2425.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz21bc Qz21bf Qz23b0 Qz240a Qz235a Qz2424 Qz2244 Qz2243 Qz2362 Qz1f39 Qz8b7 Qz3 Qz1 Qz188a Qz44f Qzde Qz1ebf Qzd52 Qz12bc Qz18 Qzdf7 Qz1c4d Qz5d5 Qz81 Qz8b8 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1cf9 Qz1e Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Theorem nonce_read input ctxt s0 k sys lower kb ev rec (x t:S) rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=function_body guestFn_increment_nonce in
reached Qz1e.entry_call start main sys ->reached main sys nonce x ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
mapped x ->has_word x(strlit "addr")addr ->separated_block_account_key bs addr ->
Live ev rec a x ->(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(function_body guestFn_modify_state_commit)u /\has_word u(strlit "addr")addr /\
Live ev rec a u /\(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode L (owns & R & Own) Run.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(function_body guestFn_get_account)g ->
state_frame g=state_frame x ->has_word g(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\preserves_regions g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(paid_getter input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(key_facts_of_lookup g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(account_region_frame input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Get ltac:(lia) St RM Floor addr Kp Kb Addr). }
unshelve epose proof(nonce_to_commit x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(fresh_paid s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(owning_state_frame x g bs tx msg fence first owns E R))as(more & Rz & Ext).
exists u,last,v.
refine(conj At(conj Key(conj Finish(conj (ex_intro _ more(conj (Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))).
destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qz2425.

Module Qz2426.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c6 Qz23c5 Qz2421 Qz2351 Qz1ca Qz188a Qz4a Qzde Qz51 Qz50 Qz2c8 Qz8c Qz1b47 Qz1b51 Qz18 Qze89 Qze67 Qz48c Qz5 Qz1b4e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Example collision_shape:nonce_tail true=
Seq(refund_slot 184 "create_gas")(Seq refund_if_charged reject_push_tail).
Proof. reflexivity. Qed.

Local Example credit_safe:evm_free evm_quiet_fn refund_if_charged=true.
Proof. vm_compute;reflexivity. Qed.

Lemma collision_store (s t:S) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(refund_slot 184 "create_gas",s)=(None,t) ->local_refund ev rec s t.
Proof.
intros Fr Gap Q Run.
pose proof(proj1(proj1 Q))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
pose proof Run as E;unfold refund_slot in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s (Op asm.Add[gas_load(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word [184] (gas_addr(strlit "ev")184)
(Op asm.Add[gas_load(strlit "ev")184;Var Local(strlit "create_gas")]) s ev ptr v eq_refl Ev A V)
as(i & scalar & [<-|[]] & -> & ->).
pose proof(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)))as Keep.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ro:forall i,i<=96 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(R:record_words s t rec).
{ intros i I;apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Ro,Off in Eq by lia;lia. }
refine(conj (conj _ _) (conj _(conj _(conj D(conj B(conj _ _)))))).
- refine(executing_stack_fields s t ev rec Fr Gap _ _ _ Q).
+ intros;rewrite Gl;reflexivity.
+ intros i I;apply Keep;intro Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Off in Eq by lia;lia.
+ intros i I;exact(R i ltac:(lia)).
- intros a ([(i & I & ->)|Hi] & _);[exact(R i ltac:(lia))|].
apply Keep;intro Eq;subst a;rewrite Off in Hi by lia;lia.
- apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- intros i I;exact(R i ltac:(lia)).
- now rewrite Gl.
- intros a H;apply Keep;apply scratch_frame_slot_disjoint;[exact Fr|lia|lia].
Qed.

Theorem collision_refund (s t:S) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_tail true,s)=(r,t) ->local_refund ev rec s t.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(refund_slot 184 "create_gas",s)=(None,u) /\
evaluate(refund_if_charged,u)=(None,v) /\evaluate(reject_push_tail,v)=(r,t)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(returning_sequence (refund_slot 184 "create_gas") _ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl Rest)as(w & B & C);exists u,w;auto.
- destruct(quiet_before_throw (refund_slot 184 "create_gas") _ s t ex(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw _ _ u t ex(proj1(mapped_preserved _ _ _ _ A M)) credit_safe Rest)as(w & B & C);exists u,w;auto. }
destruct Split as(u & v & A & B & C).
pose proof(mapped_preserved _ _ _ _ A M)as Mu.
pose proof(collision_store s u ev rec Fr Gap St A)as X.
pose proof(refund_optional_step ev rec Fr Gap u v Mu (proj1(proj1 X)) B)as Y.
refine(refund_join ev rec s u t X(refund_join ev rec u v t Y _)).
refine(refund_phrase_step ev rec Fr Gap reject_push_tail v t 2 r reject_push_effect
(mapped_preserved _ _ _ _ B Mu) (proj1(proj1 Y)) C _).
destruct Flow as[(val & ->)|(ex & ->)];[exact I|reflexivity].
Qed.
End Qz2426.

Module Qz2427.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21de Qz2373 Qz238f Qz2421 Qz2423 Qz2422 Qz2425 Qz2243 Qz2351 Qz182f Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz188a Qz44f Qz1a9 Qz4a Qzde Qz1ebf Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1cf9 Qz12ab Qz1e.
Import Qz2350 Qz23c5 Qz2426.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).


Definition nonce_exit (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
separated_block_account_key bs addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
exists hit,nonce_exit post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key L R Run)
as(u & t & v & At & A & Lu & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After Layout
Fr Gap (path_mapped _ _ _ _ M At) A Key Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans (Hi i (proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans (Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(indexed_transfer_tables_same_data t after _ _ _ _ _ _ _ _ _ _ _ _ Data (f_equal memaddrs E)(f_equal be E) Tables)|].
split;[exact(executing_stack_data t after ev rec Data St)|].
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj Key(conj Next(conj Tail End))))).
Qed.

Lemma noncollision (post last:S) ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(forall u z,Live ev rec (ev+n2w 112)%w u ->record_words post u rec ->
(forall i,i=168 \/i=176 ->gas_cell u ev i=gas_cell post ev i) ->
executing_stack_state z ev rec ->
(forall q,w2n rec<=w2n q ->memory z q=memory u q) ->
switch_heap u z bs tx msg fence first ->launcher_state bs tx msg fence first z) ->
(forall z,executing_stack_state z ev rec ->launcher_state bs tx msg fence first z ->local_refund ev rec z last ->False) ->
(exists hit,nonce_exit post last ev rec ca o hit) ->nonce_exit post last ev rec ca o false.
Proof.
intros M Fr Gap Flow Resume Bad ([] & Case);[|exact Case].
destruct Case as(u & after & stop & addr & Lu & Rec & Handles & _ & _ & St & Hi & Heap & _ & _ & _ & Next & Run & End).
exfalso;apply(Bad after St (Resume u after Lu ltac:(intros i I;apply Rec;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia) (fun i I=>Handles i (or_introl I)) St Hi Heap)).
pose proof(collision_refund after stop ev rec o (path_mapped _ _ _ _ M Next) Fr Gap St Flow Run)as R.
exact(refund_join ev rec after stop last R (refund_equal ev rec stop last End (proj1(proj1 R)))).
Qed.
End Loss.
End Qz2427.

Module Qz2428.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz238a Qz238d Qz2382 Qzd4 Qz1b3c Qz1 Qz1c1f Qz1b57 Qz2c2 Qz8b1 Qze0 Qz2c Qz5 Qzfc2 Qz2354.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.
Import lemmas.

Lemma creation_sender_zero (en x:S) ev:
code en=guest_table ->active_child en ev ->empty_word en ->
caller_path account_mark sender_site x gc_body en ->
gas_cell x ev 216=panSem.Word(n2w 0).
Proof.
intros C Ev (w & Empty) Path.
rewrite sender_shape in Path.
destruct(Qz1b57.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
pose proof(if_raise_skip _ _ _ _ _ Guard)as ->.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & _ & P1).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & Emp & P2).
destruct(Qz1b57.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
unfold sender_read in P3.
destruct(caller_path_dec _ _ _ _ _ _ _ _ P3 eq_refl)as(m & Read & P4).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P4 eq_refl)as(v & ReadAddr & Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
subst x.
change(FLOOKUP(globals en)(strlit "evm_empty")=Some empty)in Emp.
rewrite Empty in Emp;injection Emp as <-.
refine(clear_at_call_capacity (set_var(strlit "empty")(ValWord w)(set_var(strlit "call_data")cd en))
y ev w C _ Ev Empty Clear).
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2428.

Module Qz2429.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2377 Qz21bf Qz2378 Qz237e Qz2244 Qz21c2 Qz2243 Qz2362 Qz21bb Qz2351 Qz2381 Qz2240 Qz2238 Qz1f39 Qz8b7 Qz1b56 Qz3 Qz1 Qz1197 Qz44f Qz4a Qzde Qzfc Qz8b1 Qz480 Qz23 Qz1ebf Qzd52 Qz12bc Qz1aff Qzf45 Qz18 Qzdf7 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz1e Qz173 Qz63 Qz4f.
Import Qzd4.
Import Qz2383 Qz2375 Qz1c1d.
Import Qz238e Qz238d Qz238f Qz235a Qz188a Qz68 Qz1c1f Qz2374.
Import Qz2391 Qz23f1 Qz238a Qz2382 Qz2376 Qz23cb Qz2350 Qz23c4 Qz21a8 Qz1b3 Qz1a9 Qz1b0 Qze0.
Import Qz23f3 Qz2389 Qz1386 Qz159.
Import alignment.
Import Qz23f5 Qz23f4 Qz23d0 Qz23c5 Qz205f Qz23c6 Qz477.
Import Qz23f8 Qz1be1 Qz41a Qz450 Qzf86 Qz6f5.
Import Qz23f9 Qz2405 Qz2408 Qz240e Qz241c.
Import Qz241f.
Import Qz2422 Qz2427.
Import Qz2428 Qz2c2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation Ready:=(prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(launcher_state bs tx msg fence first).

Definition after_loss (h t:S) second r:Prop:=
exists pre u ls rt mid o ev rec x ls' z val last,
let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\state_frame pre=state_frame en /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body en /\creation_outcome u en mid t r /\
Ready s h pre second /\evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
active_child pre ev /\frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state pre ev rec /\
caller_path account_mark Qz238a.sender_site x gc_body en /\
reached gc_body en(function_body guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(function_body guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached gc_body en after_sender post /\evaluate(after_sender,post)=(o,last) /\state_frame mid=state_frame last /\
(Live ev rec (ev+n2w 112)%w post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post /\creation_warming post last o /\
(forall i,(i=168 \/i=176) \/i=88 ->gas_cell post ev i=gas_cell pre ev i) /\gas_cell post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec (ev+n2w 112)%w prior /\heap_ptr_at prior ca /\aligned 3 ca /\
w2n ca+24<=w2n(heap_next ca(n2w 24)) /\w2n(heap_next ca(n2w 24))<=w2n heap_limit /\
has_word post(strlit "contract_address")ca /\clear_step en x ev /\
heap_ptr_at pre(heap_next ca(n2w 24)) /\warm_relative_key post(load_table(memory post)ev 168)ca /\
nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o false).

Definition after_residual op (h t:S) r:Prop:=
Launch h /\~Launch t /\
((op=240 /\after_loss h t false r) \/ (op=245 /\after_loss h t true r)).

Definition getter_bridge:Prop:=forall y base,
separated_head base bs pl rows n bo arr tx log buf address msg fence first lo y ->~Launch y ->
launch_handler s y (sender_residual bs pl rows n bo arr tx log buf address msg fence first lo s) ->
launch_handler s y after_residual.

Theorem getter_bridge_at input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->getter_bridge.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout y base Head Lost
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Good & Bad & Cases) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Iter Site) Path)as Hit.
assert(Step:forall second,reached frame_dispatch_call (frame_call_state(before_selection s)pc)(creation_body second)h ->
reached main sys(creation_body second)h ->
sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->after_loss h t second r).
{ intros second Via Handler (pre & u & ls & rt & mid & o & Exec & Eq & Origin & Entry & At & Out & Setup & Body & Flow & Get).
pose proof Setup as(ev & rec & Fr & Gap & Stack & PreStack & _ & _ & _ & _ & _ & _ & _ & LivePre & Early & Resume & Commit & _).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Read & Post & Tail & Exit).
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
destruct(post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L & Record & Fields & Zero & Preserve & Transfer).
assert(Rpre:forall i,i<=96 ->gas_cell (set_var(strlit "sender")val(set_locals(locals x)z)) rec i=gas_cell pre rec i).
{ intros i I;apply Record;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre (fun i I=>Fields i (or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(NoRefund:forall a,executing_stack_state a ev rec ->Launch a ->local_refund ev rec a last ->False).
{ intros a StA GoA Reject.
exfalso;apply Lost.
assert(Fl:launch_flow r)by(destruct End as[(v & -> & _)|(ex & w & q & -> & _)];[exact I|reflexivity]).
pose proof(creation_refund_exit _ _ _ _ _ _ ev rec r Me Fr Gap Fl Out Exit Reject)as Back.
destruct End as[(v & _ & Fin)|(ex & w & q & _ & Frame & Err & Catch & Fin)].
- exact(refund_launcher base _ y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Head (proj1(proj1 StA)) (proj1(proj2(proj1 StA)))
(refund_join ev rec _ t y Back(refund_equal ev rec t y Fin(proj1(proj1 Back)))) GoA).
- exact(paid_refund_caught base y bs pl rows n bo arr tx log buf address msg fence first lo Head
_ t w q ev rec ex (mapped_preserved _ _ _ _ Run Mh) StA Back Frame Err Catch Fin GoA). }
destruct(insufficient_refund _ _ ev rec o Mp Fr Gap St Flow Tail)as[Reject|Warm].
{ exfalso;exact(NoRefund _ St Go Reject). }
assert(Cap:gas_cell x ev 216=panSem.Word(n2w 0)).
{ refine(creation_sender_zero _ _ _ (proj1 Me) _ _ Caller).
- unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals (set_locals ls(dec_clock u)));exact Act.
- unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals (set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj (conj L(conj Record(conj Go(conj Warm(conj Fields(eq_trans Zero Cap)))))) _).
destruct(contract_allocation h u x z second ls rt val Mh Origin Entry Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj (Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals E:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first
Mh ScratchH Origin Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak
Mh ScratchH Origin Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).
refine(conj Allocated(conj (Transfer ca Safe) _)).
pose proof(reach_alive s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow
(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack
Before After LocalKey (Transfer ca Safe) L Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Warm))as Alive.
destruct(reach_deploy s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Before After Flow Alive)as[(v & Lv & Rec & Handles & Reject)|Done].
2:{ refine(noncollision s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Flow _ NoRefund _).
{ intros a endstate La Ra Ha;refine(Commit a endstate La _ _).
- intros i I;exact(eq_trans(Ra i I)(Rpre i I)).
- intros i I;exact(eq_trans(Ha i I)(Fields i (or_introl I))). }
refine(reach_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o
D Sys (reached_trans _ _ _ _ _ _ Iter Site)
(reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At Post))
U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(reach_nonce s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A Key Mp Fr Gap Before After Flow _).
refine(reach_collision s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Before After
Layout Mp Fr Gap Stack Align _).
exact(reach_checks s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow Done). }
exfalso;refine(NoRefund v (proj1(proj2(proj1(proj1 Lv)))) (Resume v Lv _ _) Reject).
- intros i I;refine(eq_trans _ (Rpre i I));apply Rec;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
- intros i I;exact(eq_trans(Handles i (or_introl I))(Fields i (or_introl I))). }
destruct Cases as[(Op & Trace)|(Op & Trace)];rewrite Op in Hit,Path.
- left;exact(conj Op(Step false Path Hit Trace)).
- right;exact(conj Op(Step true Path Hit Trace)).
Qed.
End Loss.
End Qz2429.

Module Qz242a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2421 Qz1 Qz1c20 Qz1c2a Qz18 Qze89 Qz2c Qz2ac Qz81 Qz54 Qze3 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Definition create_flow (r:option(result 64)):Prop:=
(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex).

Lemma quiet_binding_run (x y:S) k sh f args q r:
code x=guest_table ->evm_quiet_fn f=true ->create_flow r ->
evaluate(DecCall k sh f args q,x)=(r,y) ->
exists b ls rt z val last,Qz81.entry_call x f args b ls rt /\
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
shape_of val=sh /\shape_of val=rt /\
evaluate(q,set_var k val(set_locals(locals x)z))=(r,last) /\
state_frame y=state_frame last.
Proof.
intros C Free [(v & ->)|(ex & ->)] Bind.
- exact(Qz1c20.dcall_ret _ _ _ _ _ _ _ _ Bind).
- destruct(Qz1c20.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;exact(evm_free_sound(b,set_locals ls(dec_clock x))C(quiet_callee x _ args b ls rt C Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.

Definition creation_actuals:list(exp 64):=[
Var Local(strlit "sender_address");panLang.Const(n2w 0);Var Local(strlit "contract_address");
Var Local(strlit "create_gas");Var Local(strlit "reservoir");Var Local(strlit "endowment");
Var Local(strlit "empty");panLang.Const(n2w 0);panLang.Const(n2w 0);Var Local(strlit "call_data");
Var Local(strlit "msize");panLang.Const(n2w 1);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition creation_begin:=Seq sc_call(panLang.Return(panLang.Const(n2w 1))).
Definition creation_message:=DecCall(strlit "cm")One(strlit "child_message")creation_actuals creation_begin.
Definition creation_second_mark:=DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[] creation_message.
Example creation_tail_shape:nonce_tail false=DecCall(strlit "child_mark")One(strlit "scratch_mark")[] creation_second_mark.
Proof. reflexivity. Qed.

Lemma marker_binding (s t:S) k f g q r:
code s=guest_table ->evm_quiet_fn f=true ->
FLOOKUP guest_table f=Some([],(panLang.Return(Var Global g),One)) ->
create_flow r ->evaluate(DecCall k One f [] q,s)=(r,t) ->
exists v u last,reached(DecCall k One f [] q)s q u /\
FLOOKUP(globals s)g=Some v /\u=set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros C Free Fn Flow Bind.
destruct(quiet_binding_run s t _ _ _ _ _ _ C Free Flow Bind)as(b & ls & rt & z & v & last & Entry & Run & Shape & Ty & Tail & End).
exists v,(set_var k v(set_locals(locals s)z)),last;split.
- exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- destruct Entry as(vs & Args & Look & _);injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run];split;[exact E|auto].
Qed.

Theorem creation_marks (s t:S) sp fp ca sender r:
mapped s ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
has_word s(strlit "contract_address")ca ->has_word s(strlit "sender_address")sender ->
create_flow r ->evaluate(nonce_tail false,s)=(r,t) ->
exists x z,reached(nonce_tail false)s creation_message x /\state_frame x=state_frame s /\
has_word x(strlit "contract_address")ca /\has_word x(strlit "sender_address")sender /\
has_word x(strlit "child_mark")sp /\has_word x(strlit "child_mem_mark")fp /\
evaluate(creation_message,x)=(r,z) /\state_frame t=state_frame z.
Proof.
intros M Sp Fp Ca Sender Flow Run.
rewrite creation_tail_shape in Run|-*.
destruct(marker_binding s t (strlit "child_mark") (strlit "scratch_mark") (strlit "scratch_ptr") _ _ (proj1 M)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Flow Run)
as(a & u & last & At & Read & -> & Body & End).
rewrite Sp in Read;injection Read as <-.
destruct(marker_binding _ last (strlit "child_mem_mark") (strlit "frame_mem_mark") (strlit "frame_mem_ptr") _ _ (proj1(path_mapped _ _ _ _ M At))
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Flow Body)
as(b & x & z & Next & Get & -> & Tail & Exit).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some b)in Get;rewrite Fp in Get;injection Get as <-.
eexists;exists z;split;[exact(reached_trans _ _ _ _ _ _ At Next)|].
split;[reflexivity|];split;[|split;[|split;[|split;[|exact(conj Tail(eq_trans End Exit))]]]].
all:unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Qz242a.

Module Qz242b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz242a Qzf3 Qz3 Qz1 Qze01 Qz81 Qz54 Qz5 Qzfd0 Qz1b4e Qz8f Qzf0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition create_init:=match child_prelude with If _ p _=>p|_=>panLang.Skip end.
Definition create_guard:=match function_body guestFn_start_child with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.

Lemma creation_prelude (s t:S) m r:
code s=guest_table ->has_word s(strlit "cm")m ->has_word s(strlit "kind")(n2w 2) ->
create_flow r ->evaluate(function_body guestFn_start_child,s)=(r,t) ->
let u:=set_var(strlit "csnap")(ValWord(n2w 0))s in
exists z last,reached(function_body guestFn_start_child)s create_init u /\
has_word u(strlit "cm")m /\evaluate(create_init,u)=(None,z) /\
reached(function_body guestFn_start_child)s create_guard z /\
evaluate(create_guard,z)=(r,last) /\state_frame t=state_frame last.
Proof.
intros C Cm Kind Flow Run u.
assert(Body:exists last,evaluate(Seq child_prelude create_guard,u)=(r,last) /\state_frame t=state_frame last).
{ rewrite start_child_exn_shape in Run.
destruct Flow as[(v & ->)|(v & ->)].
- destruct(finished_decl false _ _ _ _ _ _ v Run)as(x & last & [= <-] & B & ->);exists last;split;[exact B|reflexivity].
- destruct(finished_decl true _ _ _ _ _ _ v Run)as(x & last & [= <-] & B & ->);exists last;split;[exact B|reflexivity]. }
destruct Body as(last & B & End).
assert(Both:exists z,evaluate(child_prelude,u)=(None,z) /\evaluate(create_guard,z)=(r,last)).
{ destruct Flow as[(v & ->)|(v & ->)].
- exact(seq_return_after child_prelude _ u last v (fun a b x Bad=>falls_through_sound child_prelude eq_refl a b _ Bad) B).
- exact(quiet_before_throw child_prelude _ u last v C ltac:(vm_compute;reflexivity) B). }
destruct Both as(z & Prefix & Rest).
assert(Site:reached(function_body guestFn_start_child)s(Seq child_prelude create_guard)u).
{ rewrite start_child_exn_shape;eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
assert(K:has_word u(strlit "kind")(n2w 2)).
{ unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kind. }
exists z,last;split.
- eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
unfold child_prelude;cbn[function_body guestFn_start_child body].
lazymatch goal with |-child_run(If ?g ?a ?b)_ _ _ =>
exact(branch_run g a b u (n2w 1) ltac:(cbn[eval];rewrite K;reflexivity)) end.
- split;[unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cm|].
split.
+ rewrite evaluate_eqn in Prefix;cbn[child_prelude function_body guestFn_start_child body evaluate_body eval]in Prefix.
rewrite K in Prefix;exact Prefix.
+ exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Prefix))(conj Rest End)).
Qed.
End Qz242b.

Module Qz242c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz242b Qzf3 Qz2c5 Qz3 Qz1 Qz42 Qz3a0 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Definition creation_locals {F}(s z:state 64 F):Prop:=
(exists w,has_word z(strlit "csnap")w) /\
forall key,key=strlit "cm" \/key=strlit "kind" \/List.In key resume_args ->
FLOOKUP(locals z)key=FLOOKUP(locals s)key.

Lemma creation_init_locals {F}(s z:state 64 F):
has_word s(strlit "kind")(n2w 2) ->
evaluate(create_init,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,z) ->
creation_locals s z.
Proof.
intros K E.
set(s0:=set_var(strlit "csnap")(ValWord(n2w 0))s)in *.
assert(K0:has_word s0(strlit "kind")(n2w 2)).
{ unfold has_word,s0;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K. }
assert(Prefix:evaluate(child_prelude,s0)=(None,z)).
{ rewrite evaluate_eqn;cbn[child_prelude function_body guestFn_start_child body evaluate_body eval].
rewrite K0;exact E. }
split.
{ pose proof(shape_checked_sound (strlit "csnap") child_prelude eq_refl s0 z None Prefix Logic.I) as Shape.
unfold slot_shape,s0 in Shape;cbn [set_var set_locals locals] in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map (@shape_of 64)(FLOOKUP(locals z)(strlit "csnap"))=Some One) in Shape.
destruct(FLOOKUP(locals z)(strlit "csnap")) as[[[w]|fs|ty fs]|] eqn:W;try discriminate Shape;exists w;exact W. }
intros key J.
destruct J as[->|[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];
match goal with |-context[FLOOKUP(locals z)?key]=>rewrite(framed_sound key child_prelude eq_refl _ _ _ Prefix Logic.I) end;
unfold s0;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz242c.

Module Qz242d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz242c Qz242a Qz242b Qzf3 Qzd4 Qz2c5 Qz1 Qz88c Qz8c Qze89 Qze8b Qzf5e Qz81 Qz54 Qz5 Qzfd0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Lemma guard_state {F} g eid x(u t:state 64 F) r:
evaluate(If g(Raise eid x)panLang.Skip,u)=(r,t) ->state_frame t=state_frame u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];repeat match goal with |-context[match ?y with _=>_ end]=>destruct y end;
try(rewrite evaluate_eqn;cbn [evaluate_body]);repeat match goal with |-context[match ?y with _=>_ end]=>destruct y end;
intros E;injection E as _ <-;reflexivity.
Qed.

Lemma creation_depth {F}(en z last:state 64 F) m o:
code z=guest_table ->creation_locals en z ->has_word en(strlit "cm")m ->
create_flow o ->evaluate(create_guard,z)=(o,last) ->
(exists x,o=Some(Exception(strlit "EvmErr")x) /\state_frame last=state_frame z) \/
(exists v depth,o=Some(panSem.Return v) /\gas_cell z m 128=panSem.Word depth /\w2n depth<=1024 /\
reached create_guard z open_target z /\evaluate(open_target,z)=(o,last)).
Proof.
intros C (_ & Keep) Cm Flow Run.
assert(Shape:create_guard=Seq(If sc_guard_cond(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq sc_open after_open)))by reflexivity.
rewrite Shape in Run|-*.
destruct Flow as[(v & ->)|(x & ->)].
- right.
assert(M:has_word z(strlit "cm")m)by(unfold has_word;rewrite Keep by auto;exact Cm).
pose proof(raise_guard_passed (If sc_guard_cond(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip) _ _ _ _ eq_refl Run)as Pass.
destruct(after_raise_guard _ _ _ _ _ _ _ Run)as(G & Tail).
destruct(child_depth_guard _ _ _ M G)as(depth & Cell & Low).
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists v,depth;refine(conj eq_refl(conj Cell(conj Low(conj _ Tail)))).
eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pass)]|].
apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity.
- left;exists x;split;[reflexivity|].
destruct(Qzfd0.seq_cases _ _ _ _ _ Run)as[(r & _ & G)|(u & G & Tail)].
+ exact(guard_state _ _ _ _ _ _ G).
+ exfalso.
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ G);exact C).
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
destruct(Qzfd0.seq_cases _ _ _ _ _ Tail)as[(r & Eq & Open)|(w & Op & Af)].
* injection Eq as <-.
exact(evm_free_sound(sc_open,u)Cu ltac:(vm_compute;reflexivity)_ _ Open x eq_refl).
* assert(Cw:code w=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu).
exact(after_open_quiet w last x Cw Af).
Qed.
End Qz242d.

Module Qz242e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz3 Qz2b5 Qz1c23 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Definition creation_keys {F}(x y:state 64 F):Prop:=
forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k.

Lemma creation_writer_keys {F}(x y:state 64 F) f v:
code x=guest_table ->
(f=guestFn_destroy_storage \/ f=guestFn_mark_account_created \/ f=guestFn_modify_state_commit) ->
evaluate(function_body f,x)=(Some(panSem.Return v),y) ->
creation_keys x y.
Proof.
intros C Kind Run key In.
assert(A:forallb(fun k=>call_global_check k (preserves_key k 14)(function_body f))frame_keys=true).
{ destruct Kind as[->|[->| ->]];vm_compute;reflexivity. }
rewrite forallb_forall in A.
exact(full_globals_sound key _ (preserves_key_sound key 14) _ (A key In) x y _ C Run).
Qed.
End Qz242e.

Module Qz242f.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qzd65 Qzd4 Qzef0 Qz3 Qz1 Qz4a Qz184 Qz18 Qzdf2 Qz129a Qz1379 Qzefe Qze99 Qze97 Qz1ea9 Qz178a Qz5 Qz670 Qz12ab Qzc08 Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qzeed Qzebc Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem resident_tx_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_read_key hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer) /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(runtime_resident_read_set s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as(stop & target & Stop & Span & _ & Address & Size & New & Tables & Keep).
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(RecordCell:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|split;[|exact Keep]]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct Own as[Impossible|(cap & other & Heap & Other & Row)];[contradiction|].
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(widen_truncate_row t hp stop other (proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(truncate_row_segments s t hp other Row Domain Byte).
assert(Apart:apart_from(instance_segments other)r).
{ exact(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer (not_eq_sym Different) Slot (proj1 Linked) Other (proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(reusable_set_segment s t hp r key value ret (proj1 Linked)Ptr Limit Map T K V Run
b len a Low Len Top((proj1(apart_as_segments _ _))Apart b len Seg)Cell).
Qed.

Theorem resident_tx_indexes {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows owner) ->
gas_cell s(owner_record owner bs tx msg)(record_offset spec)=Word(table_address selected) ->
truncate_row s hp selected ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_read_key hp selected key ->
read_indexes s bs tx ->
(forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
apart_from owns row ->apart_from(instance_segments row)selected) ->
mapped s ->has_word s(strlit "t")(table_address selected) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(runtime_resident_read_set s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)
as(stop & target & Next & Span & _ & Addr & Width & Done & Tables & Keep).
split;[exact Tables|].
pose proof R as(h & past & fresh & warm & Ptr & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop
R Indexes Heap Next (proj1 Span) Domain Byte _ _ _).
- unfold gas_cell;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B & W & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents B Wide b len Seg)
as(Low & Len & Top).
exact(reusable_set_segment s t hp selected key value ret (proj1 Selected)Heap Limit Map Tab K V Run
b len cell Low Len Top
((proj1(apart_as_segments _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.

Theorem resident_nonread_set {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec row key value ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->record_offset spec<>8 ->
gas_cell s tx(record_offset spec)=Word(table_address row) ->
truncate_row s hp row ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_read_key hp row key ->mapped s ->has_word s(strlit "t")(table_address row) ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R (Tables & Indexes & Floor & Links)Member Other Slot Row Ptr Align Limit Safe Map T K V Run.
assert(Keep:forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address q) ->truncate_row s hp q ->
apart_from(message_table_regions bs pl rows n bo arr tx log builder fence first)q ->
apart_from(instance_segments q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(runtime_transaction_read_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec row Tables Ptr Member Other Slot (proj1 Row)base off q Which ReadSlot ReadRow). }
destruct(resident_tx_indexes s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec row hp key value ret Tables Member Slot Row Ptr Align Limit Safe Indexes Keep Map T K V Run)
as(Ready & Reads).
destruct(resident_tx_fields s t bs pl rows n bo arr tx log builder msg fence first
hp spec row key value ret Tables Member Slot Row Ptr Align Limit Safe Map T K V Run)
as(_ & Fields & Linked & Frame).
split;[|exact Frame].
split;[exact Ready|split;[exact Reads|split]].
- apply(transaction_field_floor_frame s t tx Floor);intros peer In;exact(Fields _ (transaction_field_fits peer In)).
- intros peer In;exact(Linked peer In(or_intror(Links peer In))).
Qed.
End Qz242f.

Module Qz2430.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qzd65 Qz229a Qz225c Qz182f Qz242f Qz1839 Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qzd52 Qz184 Qz18 Qzdf2 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qzf19 Qz54 Qz55 Qzed2 Qz1659 Qzdd3 Qz1eae Qze97 Qz129c Qz1ea9 Qz670 Qzc08 Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qzebc.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem creation_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
has_word en(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
preserves_reservations s t bs tx msg fence first /\
forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
pose proof(modify_state_commit_journal_key en s ca (proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold has_word in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:preserves_reservations s z bs tx msg fence first).
{ intros X RX;refine(proj1(relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(created_key_row z bs tx msg fence first ca account_row stop row
(created_key_keep s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot z base off(table_address q) ->truncate_row z stop q ->
apart_from(message_table_regions bs pl rows n bo arr tx log builder fence first)q ->
apart_from(instance_segments q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(runtime_transaction_read_apart z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(resident_tx_indexes z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast & ReadsLast).
destruct(resident_tx_fields z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_ & CellsLast & LinkedLast & Message).
split;[exact(runtime_msg_state_frame last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(read_indexes_state_frame last t bs tx End ReadsLast)|split;[|split;[|split]]].
- apply(transaction_field_floor_frame s t tx Floor);intros spec MemberSpec.
change(gas_cell(state_frame t)tx(record_offset spec)=gas_cell s tx(record_offset spec)).
rewrite End;change(gas_cell last tx(record_offset spec)=gas_cell s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(linked_transaction_field_data last t tx spec(f_equal (@memory_globals F) End)
(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X (proj1 Layout) (Pass X RX))as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:resident_tx_key z (table_address row) ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(resident_tx_tables z last bs tx msg fence first account_row (table_address row) ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post & _).
exact(preserve_reservations_frame last t _ _ _ _ _ End X
(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- intros a Cell.
assert(OwnMsg:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Within:contained_word fence(w2n first-w2n fence)a)by(unfold contained_word in *;lia).
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold contained_word in Cell;apply Write;[left;lia|lia].
Qed.
End Qz2430.

Module Qz2431.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz225f Qz229a Qz2430 Qz182f Qz225b Qz3 Qz1e6a Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz5 Qz670 Qz8f2 Qz6ac Qz6a5 Qz129f Qz129d Qz8c5 Qz1e69.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Theorem creation_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->created_key en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
preserves_reservations en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
preserves_reservations en st bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory st a=memory en a) /\
(forall a,contained_word msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Pass & Scratch & Message);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(transfer_data u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Pass & Scratch & Message).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(creation_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr (created_key_keep en u _ _ _ _ _ _ Pass CK) Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
split.
{ intros a High.
rewrite(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(returning_indexed_commit_frame en t ret P Code Same Writers Run (conj Ready(conj Reads(conj Floor(conj Links(conj (fun _ H=>H)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))).
Qed.
End Qz2431.

Module Qz2432.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.

Import Qz8c3 Qzd65 Qz242f Qz6aa Qzd4 Qzef0 Qz3 Qz1 Qz8d5 Qz4a Qz1281 Qz1ebc Qz184 Qz18 Qzdf2 Qzf19 Qz54 Qz55 Qzed2 Qz1379 Qzefe Qze99 Qze97 Qz670 Qz12ab Qzc08 Qz6a5 Qz159 Qz129f Qzd60 Qz129d Qz1295 Qz8c5 Qzeed Qzebc.
Open Scope N_scope.
Local Opaque evaluate.

Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem resident_transaction_mark_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
(forall hp row,heap_ptr_at s hp ->leaf_table_slot s tx 8(table_address row) ->truncate_row s hp row ->
table_bytes row=20 ->resident_read_key hp row addr) ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->R t /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables & (Read & Block) & Floor & Links).
destruct Read as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(returning_mark_read s t 8 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
destruct(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Entry)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:gas_cell en tx(record_offset account_reads)=Word(table_address row)).
{ change(gas_cell(state_frame en)tx 8=Word(table_address row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
pose proof(KeyRange hp row Ptr Slot Linked Width)as Safe.
destruct(resident_tx_fields en fin bs pl rows n bo arr tx log builder msg fence first
hp account_reads row addr(n2w 1)ret TablesE read_row Field (truncate_row_frame s en hp row Entry Linked)
PtrE Align Hi Safe Me T K V Body)as(New & Cells & Kept & Regions).
assert(Layout:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first)
by(exact(runtime_msg_state_frame fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
{ intros spec Member;exact(linked_transaction_field_data fin t tx spec(f_equal (@memory_globals F)Exit)
(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)
(Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+ exact(linked_transaction_read_from_layout t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+ exact(transaction_read_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first
account_reads "addr" addr Tables Block read_row Map Addr Run).
+ apply(transaction_field_floor_frame en t tx OrderE);intros spec Member.
change(gas_cell(state_frame t)tx(record_offset spec)=gas_cell en tx(record_offset spec)).
rewrite Exit;exact(Cells _ (field_fit spec Member)).
+ exact LinksT.
- intros b len a Own Cell.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.

Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp item spec peer:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->gas_cell s bs 72=Word(table_address item) ->reusable_instance_ready s hp item ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address peer) ->
reusable_instance_ready s hp peer ->apart_from(instance_segments peer)item.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Group & Unique & _)
Hp Fld BlockItem Member Slot TxItem.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(MemberBlock:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block MemberBlock)
as(pre & selected & post & Old & ((_ & Cell) & _)).
destruct(row_binding_member s tx _ fresh spec Tx Member)
as(earlier & kept & later & Fresh & ((_ & Other) & _)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(gas_cell s bs 72=Word(table_address selected))in Cell.
assert(First:selected=item).
{ apply(reusable_address_unique s hp hp selected item (proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(reusable_address_unique s hp hp kept peer (proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj (map table_address old)(map table_address fresh)Unique(table_address item)
(in_map table_address old item Selected)ltac:(rewrite Equal;exact(in_map table_address fresh peer Kept))).
Qed.

Theorem resident_block_mark_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
(forall hp row,heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->
table_bytes row=20 ->resident_read_key hp row addr) ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables & (_ & Block) & Floor & Links).
destruct Block as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(returning_block_mark s t bs (table_address row)ret (proj1 Map)Bs Slot Run)
as(en & fin & value & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
destruct(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Entry)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:gas_cell en bs 72=Word(table_address row)).
{ change(gas_cell(state_frame en)bs 72=Word(table_address row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(RowE:truncate_row en hp row)by(exact(truncate_row_frame s en hp row Entry Linked)).
assert(MemberBlock:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
pose proof(Supported hp row Ptr Slot Linked Width)as Safe.
destruct(runtime_resident_read_set en fin bs pl rows n bo arr tx log builder msg fence first
block_fields account_index_table row hp addr(n2w 1)value TablesE MemberBlock Field RowE
PtrE Align Hi Safe Me T K V Body)
as(stop & target & Next & Span & _ & Address & Size & New & TablesF & Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain & _ & Byte & _).
assert(Cells:forall off,off+8<=72 ->gas_cell fin tx off=gas_cell en tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->linked_transaction_field fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h & peer & H & Peer & Row).
unfold heap_ptr_at in PtrE,H;rewrite PtrE in H;injection H as <-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(widen_truncate_row fin hp stop peer (proj1 Span)).
apply(truncate_row_segments en fin hp peer Row Domain Byte).
assert(Apart:apart_from(instance_segments peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first
hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base & W & Wide & Contents).
destruct(reusable_table_contents_segments en hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(reusable_set_segment en fin hp row addr(n2w 1)value (proj1 RowE)PtrE Hi Me T K V Body
b len a Low Len Top((proj1(apart_as_segments _ _))Apart b len Seg)Cell). }
assert(BlockF:linked_block_index fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(state_frame en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold gas_cell;rewrite(Keep bs 80).
+ exact Field.
+ left;left;left;split;reflexivity.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(indexed_transfer_tables_same_data fin t bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Exit)(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)
(conj TablesF(conj(conj(linked_transaction_read_from_layout fin bs pl rows n bo arr tx log builder msg fence first
TablesF (LinksF (Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF)
(conj(transaction_field_floor_frame en fin tx OrderE(fun spec Member=>Cells _ (field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End Qz2432.

Module Qz2433.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qzd65 Qz22f3 Qz2432 Qz3 Qz1 Qz44f Qz23 Qz1c50 Qz184 Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qz55 Qzed2 Qz1379 Qz203d Qze3 Qz12ad Qz670 Qz12ab Qzc08 Qz1e Qz159 Qzebc.
Open Scope N_scope.

Local Abbreviation optional := (function_body guestFn_get_account_optional).


Lemma resident_from_slot {F}(s:state 64 F)base off bytes key hp row:
table_resident_key_at s base off bytes key ->heap_ptr_at s hp ->leaf_table_slot s base off(table_address row) ->
truncate_row s hp row ->table_bytes row=bytes ->resident_read_key hp row key.
Proof.
intros(h & other & H & A & T & _ & Q) P B R _.
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
assert(Same:row=other)by(apply(reusable_address_unique s hp hp row other(proj1 R)(proj1 T));pose proof(proj2 A);pose proof(proj2 B);congruence).
now subst row.
Qed.

Theorem resident_indexed_optional input ctxt initial k s t ret lower
bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start optional s ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
R s ->w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")addr ->
table_resident_key_at s tx 8 20 addr ->table_resident_key_at s bs 72 20 addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
R t /\forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
set(P:=fun x=>R x /\forall a,contained_word msg 176 a ->memory x a=memory s a).
assert(Step:forall x y,P x ->R y ->
(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory y a=memory x a) ->P y).
{ intros x y (Ready & Old) New Keep;split;[exact New|].
intros a Cell;rewrite <-Old by exact Cell.
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & _).
apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold contained_word in *;lia]. }
refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first optional s Ms P
_ _ _ _ s t addr ret (reached_root _ _)(proj1 Live) TxKey BlockKey Key Run (conj Live(fun _ _=>eq_refl)))).
- intros x y _ Eq (L & Start);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Eq)(f_equal memaddrs Eq)(f_equal be Eq)L).
+ intros a In;rewrite(f_equal memory Eq:memory y=memory x);now apply Start.
- intros x y key _ _ M Q A Mark I.
destruct(resident_transaction_mark_frame x y bs pl rows n bo arr tx log builder msg fence first key
M (proj1 I) A (fun hp row=>resident_from_slot x tx 8 20 key hp row Q) Mark)as(New & Frame).
exact(Step x y I New Frame).
- intros x y key val _ _ M Q A Mark I.
destruct(resident_block_mark_frame x y bs pl rows n bo arr tx log builder msg fence first key val
M (proj1 I) A (fun hp row=>resident_from_slot x bs 72 20 key hp row Q) Mark)as(New & Frame).
exact(Step x y I New Frame).
- intros u v value Witness _ Read (Ready & Old).
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other & nib & B & Nib & Before).
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & First & Block & _).
rewrite Block in B;injection B as <-.
destruct(returning_witness_keeps_indexed_tables_and_message input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first
nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read)as(New & Keep).
split;[exact(proj1 New)|split;[exact New|intros a In;rewrite Keep by exact In;now apply Old]].
Qed.
End Qz2433.

Module Qz2434.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qz1c5b Qz229a Qz2433 Qz220e Qz182f Qz22f6 Qz3 Qz1 Qz44f Qz12a0 Qz186f Qz5d5 Qz81 Qz55 Qze3 Qz5 Qz670 Qz12ab Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_account input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot getter s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
Tables s ->has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\preserves_reservations s t bs tx msg fence first /\
forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u /\preserves_reservations s u bs tx msg fence first /\
forall a,contained_word msg 176 a ->memory u a=memory s a).
refine(returning_account_frame_k input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I(conj(fun _ V=>V)(fun _ _=>eq_refl))) _ _ _ _ Call).
- intros u w Frame (L & Own & Msg).
split;[exact(indexed_transfer_tables_same_data u w bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
split;[intros X H;exact(preserve_reservations_frame u w _ _ _ _ _ Frame X(Own X H))|].
intros q In;rewrite(f_equal memory Frame:memory w=memory u);exact(Msg q In).
- intros u (((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next ((Live & Indexes & Ord & Links) & Own & Msg) F.
split;[exact(indexed_table_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)|].
split;[intros X H;exact(proj1(relocation_heap u w bs tx msg fence first hp next F X(Own X H)))|].
intros a In;rewrite <-Msg by exact In.
destruct Live as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Fits & Top & _).
destruct F as[Before _ _ _ _ _ _ _ Keep].
unfold heap_ptr_at in Ptr,Before;rewrite Before in Ptr;injection Ptr as <-.
apply Keep;unfold contained_word in In;lia.
- intros en last rv At Fr Ad (L & Own & Msg) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(created_key_reads en bs tx msg fence first ca (created_key_keep s en _ _ _ _ _ _ Own Key)
(proj1(proj2 L)))as(Tx & Bl).
destruct(resident_indexed_optional input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia) L Floor (Ad ca Addr) Tx Bl Opt)as(New & Words).
split;[exact New|split].
+ intros X H;exact(resident_reservations input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor ca Tx Bl (Ad ca Addr)(proj1 L) X(Own X H)).
+ intros a In;rewrite Words by exact In;exact(Msg a In).
Qed.
End Qz2434.

Module Qz2435.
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
Import Qz1c5b Qz2ef Qz23fc Qz3 Qz1 Qz186f Qze7 Qz5d5 Qze1 Qze3e Qz81 Qzf19 Qz906 Qz203d Qze3 Qze97 Qz5 Qzab5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem creation_account_high input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall key,table_resident_key_at s tx 8 20 key ->has_word s(strlit "addr")key ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Cs.
destruct(reached_optional_return_high input ctxt s0 k s t ret D Root Run)as(args & ls & result & z & A & L & Get & HighK).
pose proof Run as Run1;rewrite get_account_shape in Run1.
assert(R0:reached(function_body guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If empty_sender_test empty_sender_call panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-get_account_shape;exact(reached_root _ _)).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs & b & ls1 & rt & v & mid & last & A1 & L1 & Visit & Get1 & _ & _ & _).
rewrite A in A1;injection A1 as <-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0 & -> & Lm & _).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(table_resident_key_frame s en tx 8 20 key eq_refl Kp)as Phase.
assert(Key:has_word en(strlit "addr")key)by(unfold has_word,en;cbn[set_locals locals];exact Lm).
assert(Ren:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qze3.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(resident_high input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.
End Qz2435.

Module Qz2436.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qz229a Qz2434 Qz220e Qz182f Qz3 Qz1 Qz44f Qz12a0 Qz18 Qz186f Qz1bd4 Qz5d5 Qz81 Qz54 Qz55 Qze3 Qz5 Qz670 Qz12ab Qz1e Qz159.
Import Qz2435 Qz23b0 Qz2424 Qz1c5a Qz2ac Qz1c23 Qzddd Qz1386.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Theorem creation_commit_entry input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot nonce s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last v,reached nonce s commit u /\has_word u(strlit "addr")ca /\
Tables u /\created_key u bs tx msg fence first ca /\preserves_reservations s u bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory u a=memory s a) /\
(forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k) /\
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory u a=memory s a) /\
evaluate(commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D boot Tables Site U P M I Addr Key Floor Call Time.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\preserves_reservations s z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory s a) /\
forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory s a).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(preserve_reservations_frame s g bs tx msg fence first E)as Pass.
pose proof(created_key_keep s g _ _ _ _ _ _ Pass Key)as K.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P L Arg K Floor Get ltac:(lia))as(New & Keep & Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|split]].
- intros a In;rewrite Words by exact In;now rewrite(f_equal memory E:memory g=memory s).
- intros sp Sp.
assert(G:FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp))by(now rewrite(f_equal globals E:globals g=globals s)).
pose proof(path_mapped _ _ _ _ M At)as Mg.
split.
+ intros key In;rewrite <-(f_equal globals E:globals g=globals s).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply(get_account_frame_keys g z _ (proj1 Mg)Get);auto].
rewrite G;exact(get_account_returns_scratch g z sp val Mg G Get).
+ intros a H Fit;rewrite <-(f_equal memory E:memory g=memory s).
exact(creation_account_high input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first
D Root (proj1 L) ca (proj1(created_key_reads g bs tx msg fence first ca K (proj1(proj2 L))))
Arg G Fit H U P Get ltac:(lia)). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own & Msg & Scratch).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:preserves_reservations s u bs tx msg fence first)by
(intros X H;exact(proj1(relocation_heap z u bs tx msg fence first hp top Frame X(Own X H)))).
exists u,last,v.
refine(conj At(conj A(conj New(conj (created_key_keep s u _ _ _ _ _ _ Pass Key)
(conj Pass(conj _(conj _(conj Body End)))))))).
- intros a In;rewrite <-Msg by exact In.
destruct Live as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Fits & Top & _).
pose proof(heap_fold z hp h (fresh_old _ _ _ _ Fresh) Ptr)as Eq;subst h.
apply(table_older_words _ _ _ _ Frame);unfold contained_word in In;lia.
- intros sp Sp;destruct(Scratch sp Sp)as(Names & High);split.
+ intros key In;rewrite <-Names by exact In;apply(fresh_globals _ _ _ _ Fresh).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+ intros a H Fit;rewrite(fresh_high _ _ _ _ Fresh a H);exact(High a H Fit).
Qed.
End Qz2436.

Module Qz2437.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz225f Qz229a Qz1f39 Qz225b Qzd54 Qz8b7 Qz3 Qz17c Qz1a9 Qz32a Qz152b Qz1aad Qzd52 Qz876 Qz18 Qzdf7 Qze1 Qz81 Qz54 Qz1eb4 Qze3 Qz5 Qz670 Qz12ab Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import SourceSemantics Parameters.

Lemma dispatch_journal input ctxt s0 k d p u key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d p u ->fixed_journal_global key ->
FLOOKUP(globals u)key=FLOOKUP(globals d)key.
Proof.
intros D start Site Later (Stable & Checks).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
rewrite(proj2(reached_keeps_key _ _ Checks _ _ _ _ Cs Stable Full)).
symmetry;exact(proj2(reached_keeps_key _ _ Checks _ _ _ _ Cs Stable From)).
Qed.

Theorem creation_destroy input ctxt s0 k d s en t bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_destroy_storage)en ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped en ->indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
evaluate(function_body guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\
created_key t bs tx msg fence first ca /\transfer_step en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros D start builder Site Path Eq (ws & item & L & _ & _ & _ & _ & _ & _ & Seed)
M (R & Ix & Order & Links) Key SK Before After Run.
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj1 journal_globals_fixed)) in J.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj2 journal_globals_fixed)) in Cap.
pose proof(covered_destroy_storage en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(returning_indexed_storage_clear_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as(T & I & F & A & High & Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(created_key_keep en t bs tx msg fence first ca (fun owns H=>proj1(proj2 Step owns H)) Key).
Qed.
End Qz2437.

Module Qz2438.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz242a Qz2c5 Qz3 Qz1 Qz2c Qz3e5 Qz81 Qz54 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.



Import Qz2376 Qz1b4b Qz1c1f.

Definition creation_exit (t:S) r (stop:S) (o:option(result 64)):Prop:=
forall (fin:S) (child:option(result 64)),state_frame stop=state_frame fin ->
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists v,child=Some(panSem.Return v)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\child=o) ->
state_frame t=state_frame fin /\
((exists v w,child=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,child=Some(Exception(strlit "EvmErr")ex) /\r=child).

Lemma started_exit (s t:S) r:
has_word s(strlit "started")(n2w 1) ->evaluate(Qz1b4b.after_started,s)=(r,t) ->
state_frame t=state_frame s /\exists v,r=Some(panSem.Return v).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[Qz1b4b.after_started evaluate_body]in E.
rewrite ?fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold has_word in H;rewrite H in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as <- <-;split;[reflexivity|eexists;reflexivity].
Qed.

Lemma creation_exit_run (t u en mid stop:S) r o:
creation_outcome u en mid t r ->evaluate(gc_body,en)=(o,mid) ->
state_frame mid=state_frame stop ->creation_exit t r stop o.
Proof.
intros Outcome Run Eq fin child End Flow.
destruct Outcome as[(ex & R & G & F)|(v & w & G & Tail & F)];rewrite Run in G;injection G as E.
- rewrite R in E;subst o;split;[exact(eq_trans F(eq_trans Eq End))|].
destruct Flow as[(Bad & _)|(x & X & C)];[discriminate|right;exists x;now rewrite C,R].
- subst o;destruct Flow as[(A & x & X)|(ex & Bad & _)];[|discriminate].
injection A as ->.
destruct(started_exit (set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)mid)) _ _ ltac:(unfold has_word,set_var;cbn;try rewrite FLOOKUP_UPDATE;reflexivity) Tail)
as(H & y & Y).
split;[refine(eq_trans F(eq_trans H _));exact(eq_trans Eq End)|left;exists x,y;auto].
Qed.
End Qz2438.

Module Qz2439.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2373 Qz2353 Qz2243 Qz182f Qz236a Qz23c3 Qz2352 Qzd4 Qz4a Qzde Qz5.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.


Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma saves_nonce (s pre u a:S) ev rec tail:
frame_record ev ->w2n rec+104<=w2n ev ->log_between pre ev rec ->
upper_switch s pre ev rec ->
(forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell s msg i) ->
saves_on_push bs tx msg fence first ev rec tail s ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w u ->
(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory pre q) ->
(forall i,i=168 \/i=176 \/i=88 ->gas_cell u ev i=gas_cell pre ev i) ->
(forall q,w2n rec<=w2n q ->memory a q=memory u q) ->
switch_heap u a bs tx msg fence first ->
saves_on_push bs tx msg fence first ev rec tail a.
Proof.
intros Fr Gap Between Up Handles Save
((_ & (_ & ap & bp & Lp) & _ & _ & _) & _)
(((Reg & _ & _ & Field) & (_ & au & bu & Lu) & _ & Msg & High) & _)
Band Slots After (Keep & Words & _).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Ev:forall i,i<=176 ->gas_cell a ev i=gas_cell u ev i).
{ intros i I;apply After;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(saves_prefix bs tx msg fence first ev rec tail s a Save _
(preserve_reservations_trans _ _ _ _ _ _ _ _ (regions_to_reserved _ _ _ _ _ _ _ Reg) Keep) _).
- destruct Up as(_ & Records & Logs & Old).
split;[intros q B;exact(eq_trans(After q ltac:(lia))(High q B))|].
assert(Inside:forall q,w2n rec<=w2n q<w2n ev ->memory a q=memory pre q).
{ intros q I;exact(eq_trans(After q (proj1 I))(Band q I)). }
split.
+ intros i I;refine(eq_trans _ (Records i I));apply Inside.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
+ split.
* intros l L i I;refine(eq_trans _ (Logs l L i I)).
destruct(Between l (eq_trans(Old 88 (or_introl eq_refl)) L))as(B & T).
apply Inside;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
* intros i I;rewrite Ev by(cbn in I;lia).
destruct I as[<-|[<-|I]].
-- rewrite Slots by lia;apply Old;now left.
-- exact Field.
-- rewrite Slots by(cbn in I;lia);apply Old;right;right;exact I.
- intros i I;refine(eq_trans(Words i I)_).
destruct I as[<-|I];[exact Msg|].
refine(eq_trans(saved_handles pre u ev msg (proj2(proj2 Lp)) (proj2(proj2 Lu))
(fun j J=>Slots j ltac:(lia)) i ltac:(cbn in I;lia)) (Handles i(or_intror I))).
Qed.
End Setup.
End Qz2439.

Module Qz243a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2429 Qz2376 Qz229a Qz2421 Qz2243 Qz8b7 Qz1 Qz188a Qzde Qz1ebf Qz81 Qz203d Qze3 Qz5 Qz12ab.
Import Qz2438.
Import Qz2350 Qz2353 Qzd4 Qz188f Qz4a Qz3d1 Qz8b1 Qz1374 Qz3ca.
Import Qz2373 Qz182f.
Import Qz23c3 Qz2439.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).



Definition creation_parent (a:S) ev rec:Prop:=
(forall y,executing_stack_state y ev rec ->
(forall q,w2n rec<=w2n q ->memory y q=memory a q) ->
switch_heap a y bs tx msg fence first ->launcher_state bs tx msg fence first y) /\
launcher_state bs tx msg fence first a /\log_between a ev rec /\
gas_cell a ev 216=panSem.Word(n2w 0) /\
exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
saves_on_push bs tx msg fence first ev rec tail a.

(* The address is neither a block input nor a scratch pointer. In the
   child it must be handled using the reservation that survives commit. *)
Theorem address_after_nonce h t second r:
after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after stop o ev rec ca sender,creation_exit t r stop o /\
reached(creation_body second)h (nonce_tail false)after /\
evaluate(nonce_tail false,after)=(o,stop) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
has_word after(strlit "sender_address")sender /\separated_block_account_key bs sender /\
has_word after(strlit "contract_address")ca /\created_key after bs tx msg fence first ca /\
~separated_block_account_key bs ca /\
(table_resident_key_at after tx 8 20 ca /\table_resident_key_at after bs 72 20 ca) /\
creation_parent after ev rec.
Proof.
intros(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
_ & _ & _ & _ & At & Out & Setup & Generic & Flow & _ & Fr & Gap & Pre & _ & _ & _ & Post & _ & Back & (LivePost & Rec & _ & _ & Log & Zero) &
prior & ca & _ & LiveP & Hp & Al & _ & _ & _ & _ & _ & _ &
entry & after & stop & sender & LiveU & Record & Fields & R & Tables & Stack & High & Heap & CA & Sender & Key & Next & Run & Final).
pose proof LiveP as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(creation_exit_run _ _ _ _ _ _ _ Out Generic (eq_trans Back Final))|].
split;[exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
split;[exact(created_key_in_heap after bs tx msg fence first ca Owner)|].
split;[exact(created_key_reads after bs tx msg fence first ca Owner (proj1(proj2 Tables)))|].
destruct Setup as(p & c & _ & _ & _ & Old & _ & _ & _ & _ & _ & Between &
(tail & root & stack & (_ & _ & Chain) & Nest & hp & _ & _ & _ & _ & _ & Up & Handles & Save) & LivePre & _ & _ & Commit & _).
pose proof(proj1 Pre)as(E & C & _);pose proof(proj1 Old)as(E' & C' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite C in C';injection C' as <-.
assert(Band:forall q,w2n rec<=w2n q<w2n ev ->memory entry q=memory pre q).
{ intros i I;exact(eq_trans(Record i I)(Rec i I)). }
assert(Keep:forall i,i<=96 ->gas_cell entry rec i=gas_cell pre rec i).
{ intros i I;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
assert(Resume:=Commit entry).
assert(Fixed:forall i,i=168 \/i=176 ->gas_cell entry ev i=gas_cell pre ev i).
{ intros i I;exact(eq_trans(Fields i(or_introl I))(Log i(or_introl I))). }
split.
{ intros y Sy Hy (Ky & My & Links).
destruct Heap as(Ka & Ma & _).
refine(Resume y LiveU Keep Fixed Sy (fun q B=>eq_trans(Hy q B)(High q B)) _).
exact(conj (preserve_reservations_trans _ _ _ _ _ _ _ _ Ka Ky)
(conj (fun i I=>eq_trans(My i I)(Ma i I)) Links)). }
split.
- exact(Resume after LiveU Keep Fixed Stack High Heap).
- assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+ intros l L;rewrite Hi,Fields,(Log 88 (or_intror eq_refl)) in L by lia;exact(Between l L).
+ split;[rewrite Hi,Fields by lia;exact Zero|].
exists tail,root,stack;split.
2:{ split;[exact Nest|].
refine(saves_nonce bs pl rows n bo arr tx log buf address msg fence first lo
s pre entry after ev rec tail Fr Gap Between Up Handles Save LivePre LiveU Band _ High Heap).
intros i I;exact(eq_trans(Fields i ltac:(lia))(Log i ltac:(lia))). }
pose proof(proj1 Stack)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(transport_spill_links pre after ev rec _ _ Chain (proj1(nested_link_cells _ _ _ _ _ Nest)) _).
intros q ([(i & Small & ->)|Above] & _).
* rewrite High;[apply Keep;lia|rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia].
* rewrite High by lia.
destruct LivePre as((_ & _ & _ & _ & Hpre) & _).
destruct LiveU as((_ & _ & _ & _ & Hu) & _).
exact(eq_trans(Hu q Above)(eq_sym(Hpre q Above))).
Qed.
End Loss.
End Qz243a.

Module Qz243b.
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
Import Qz21b5 Qz242a Qze4d Qze4b Qze49 Qzd4 Qz3 Qz1 Qz18 Qz67 Qz2c Qz81 Qz54 Qz5 Qze4a.
Open Scope N_scope.


Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Lemma creation_formals (x:S) vs ls rt sender ca:
extra.OPT_MMAP(eval x)creation_actuals=Some vs ->
lookup_code guest_table(strlit "child_message")vs=Some(function_body guestFn_child_message,(ls,rt)) ->
has_word x(strlit "sender_address")sender ->has_word x(strlit "contract_address")ca ->
has_word(set_locals ls(dec_clock x))(strlit "caller")sender /\
has_word(set_locals ls(dec_clock x))(strlit "current_target")ca.
Proof.
intros Args Look Caller To.
cbn [creation_actuals extra.OPT_MMAP eval]in Args.
rewrite Caller,To in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
split;reflexivity.
Qed.

Theorem creation_message_run (x z:S) ev sp fp ca sender r:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->
has_word x(strlit "contract_address")ca ->has_word x(strlit "sender_address")sender ->
has_word x(strlit "child_mark")sp ->has_word x(strlit "child_mem_mark")fp ->
create_flow r ->evaluate(creation_message,x)=(r,z) ->
exists m site last,reached creation_message x creation_begin site /\
has_word site(strlit "cm")m /\has_word site(strlit "contract_address")ca /\
has_word site(strlit "child_mark")sp /\has_word site(strlit "child_mem_mark")fp /\
memaddrs x m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals site=globals x |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 16=panSem.Word sender /\gas_cell site m 32=panSem.Word ca /\
gas_cell site m 152=gas_cell x ev 168 /\gas_cell site m 160=gas_cell x ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory x a) /\
evaluate(creation_begin,site)=(r,last) /\state_frame z=state_frame last.
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark Flow Run.
destruct(quiet_binding_run x z _ _ (strlit "child_message") creation_actuals creation_begin r (proj1 M)
ltac:(vm_compute;reflexivity) Flow Run)as(b & ls & rt & t & val & last & Entry & Body & Shape & Ty & Tail & End).
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(child_entry_arguments(dec_clock x) vs b ls rt Fn)as(-> & gas & bank & Typed).
destruct(creation_formals x vs ls rt sender ca Args Fn Sender Ca)as(Caller & To).
set(en:=set_locals ls(dec_clock x))in *.
destruct(child_message_inherits_access en t ev fp sp gas bank val (proj1 M) E Sp Fp Ord Parent Roof Typed Body)
as(m & -> & Valid & Low & High & A & B).
destruct(constructed_child_addresses en t fp sp gas bank sender ca (ValWord m)
(proj1 M) Sp Fp Ord Typed Caller To Body)as(m' & [= <-] & From & Dest).
destruct(child_message_globals en t fp sp (ValWord m) (proj1 M) Sp Fp Ord Body)as(m' & [= <-] & _ & _ & Globals).
destruct(constructed_child_message_footprint en t fp sp gas bank (ValWord m)
(proj1 M) Sp Fp Ord Typed Body)as(region & Above & Limit & Outside).
exists m,(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)),last.
split;[exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Body Shape Ty))|].
split;[|split;[|split;[|split]]].
1-4:unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B(conj _(conj Tail End)))))))))).
intros a H;apply Outside;unfold outside_allocation;lia.
Qed.
End Qz243b.

Module Qz243c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2429 Qz2376 Qz229a Qz2421 Qz2243 Qz8b7 Qz1 Qz188a Qzde Qz1ebf Qz81 Qz203d Qze3 Qz5 Qz12ab.
Import Qz1c7 Qz243a Qz242a Qz243b Qz182f Qz1828 Qz170f Qze50 Qz18 Qz54 Qzd4 Qz4a Qz3 Qz2ac.
Import Qz2438.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Theorem begin_from_loss h t second r:
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m site last o,creation_exit t r last o /\
reached(creation_body second)h (nonce_tail false)after /\
reached(nonce_tail false)after creation_begin site /\
create_flow o /\evaluate(creation_begin,site)=(o,last) /\
has_word site(strlit "cm")m /\has_word site(strlit "contract_address")ca /\
has_word site(strlit "child_mark")sp /\has_word site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals site=globals after |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 16=panSem.Word sender /\gas_cell site m 32=panSem.Word ca /\
gas_cell site m 152=gas_cell after ev 168 /\gas_cell site m 160=gas_cell after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
separated_block_account_key bs sender /\created_key site bs tx msg fence first ca /\
~separated_block_account_key bs ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
creation_parent bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(address_after_nonce s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Loss)
as(a & stop & o & ev & rec & ca & sender & Return & Path & Run & Flow & Fr & Gap & Stack & Tables & Sender & Key & Ca & New & NotLow & _ & Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
destruct(creation_marks a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(creation_message_run x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)
ltac:(rewrite G;exact Sp) ltac:(rewrite G;exact Fp) Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold gas_cell in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ (conj NotLow (conj Sp (conj Fp Family)))))))))).
refine(created_key_keep a site bs tx msg fence first ca _ New).
intros owns R.
refine(runtime_tables_heap_frame a site bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Loss.
End Qz243c.

Module Qz243d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz242a Qz2c5 Qz3 Qz1 Qz2c Qz3e5 Qz81 Qz54 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Definition create_args:list(exp 64):=[
Var Local(strlit "cm");panLang.Const(n2w 2);Var Local(strlit "child_mark");
Var Local(strlit "child_mem_mark");Var Local(strlit "new_account_charged");panLang.Const(n2w 0);
panLang.Const(n2w 0);Var Local(strlit "contract_address")].
Local Example create_call:creation_begin=
Seq(panLang.Call(Some(None,None))(strlit "start_child")create_args)(panLang.Return(panLang.Const(n2w 1))).
Proof. reflexivity. Qed.

Theorem creation_kind (s t:S) m sp fp ca r:
code s=guest_table ->has_word s(strlit "cm")m ->has_word s(strlit "child_mark")sp ->
has_word s(strlit "child_mem_mark")fp ->has_word s(strlit "contract_address")ca ->
create_flow r ->evaluate(creation_begin,s)=(r,t) ->
exists en fin o,reached creation_begin s(function_body guestFn_start_child)en /\
state_frame en=state_frame s /\has_word en(strlit "cm")m /\has_word en(strlit "kind")(n2w 2) /\
has_word en(strlit "child_mark")sp /\has_word en(strlit "child_mem_mark")fp /\
has_word en(strlit "out_start")(n2w 0) /\has_word en(strlit "out_size")(n2w 0) /\
has_word en(strlit "contract_address")ca /\scalar_locals en resume_args /\
evaluate(function_body guestFn_start_child,en)=(o,fin) /\state_frame t=state_frame fin /\
((r=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,o=Some(panSem.Return rv)) \/
exists ex,r=Some(Exception(strlit "EvmErr")ex) /\o=r).
Proof.
intros C Cm Sp Fp Ca Flow E.
rewrite create_call in E|-*.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in E.
cbn[evaluate_body]in E.
assert(Good:forall e,r=Some e ->(exists v,e=panSem.Return v) \/exists ex,e=Exception(strlit "EvmErr")ex).
{ intros e Eq;destruct Flow as[(v & H)|(ex & H)];rewrite Eq in H;injection H as ->;eauto. }
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as H _;destruct(Good _ (eq_sym H))as[[? Bad]|[? Bad]];discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|injection E as H _;destruct(Good _ (eq_sym H))as[[? Bad]|[? Bad]];discriminate].
destruct(clock s=?0)eqn:Tick;[injection E as H _;destruct(Good _ (eq_sym H))as[[? Bad]|[? Bad]];discriminate|].
apply N.eqb_neq in Tick.
assert(Entry:Qz81.entry_call s(strlit "start_child")create_args p ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[o z]eqn:Body.
pose proof(start_scalar_inputs s vs p ls rt C L)as Keys.
cbn[create_args extra.OPT_MMAP eval]in A;rewrite Cm,Sp,Fp,Ca in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))eqn:Charged in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C,start_decl in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
eexists;exists z,o;split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)]. }
do 8 (split;[reflexivity|]).
split;[exact Keys|split;[exact Body|]].
destruct Flow as[(value & ->)|(ex & ->)].
- destruct o as[res|];[destruct res|];try discriminate E.
destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as <- <-;split;[reflexivity|left;split;[reflexivity|eauto]].
- destruct o as[res|];[destruct res|];try discriminate E.
+ destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;discriminate E.
+ injection E as -> -> <-;split;[reflexivity|right;exists ex;auto].
Qed.
End Qz243d.

Module Qz243e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2429 Qz2376 Qz229a Qz2421 Qz2243 Qz8b7 Qz1 Qz188a Qzde Qz1ebf Qz81 Qz203d Qze3 Qz5 Qz12ab.
Import Qz1c7 Qz243a Qz242a Qz243b Qz182f Qz1828 Qz170f Qze50 Qz18 Qz54 Qzd4 Qz4a Qz3 Qz2ac.
Import Qz243c Qz243d Qz3e5 Qz2c5 Qzf5e.
Import Qz2438.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).





Theorem kind_from_loss h t second r:
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m en fin o,
state_frame t=state_frame fin /\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h (nonce_tail false)after /\
reached(nonce_tail false)after (function_body guestFn_start_child)en /\
create_flow o /\evaluate(function_body guestFn_start_child,en)=(o,fin) /\
has_word en(strlit "cm")m /\has_word en(strlit "kind")(n2w 2) /\
has_word en(strlit "contract_address")ca /\has_word en(strlit "child_mark")sp /\
has_word en(strlit "child_mem_mark")fp /\has_word en(strlit "out_start")(n2w 0) /\
has_word en(strlit "out_size")(n2w 0) /\scalar_locals en resume_args /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals after |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell en m 16=panSem.Word sender /\gas_cell en m 32=panSem.Word ca /\
gas_cell en m 152=gas_cell after ev 168 /\gas_cell en m 160=gas_cell after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
separated_block_account_key bs sender /\created_key en bs tx msg fence first ca /\
~separated_block_account_key bs ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
creation_parent bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(begin_from_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)
as(a & ev & rec & ca & sender & sp & fp & m & site & last & v & Return & Path & Next & Flow & Tail &
Cm & Ca & Ms & Fs & Low & Bound & Room & Parent & G & From & To & A & B & Outside & Fr & Gap &
Stack & Tables & Key & New & Bad & Ptr).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Path) Next)as Msite.
destruct(creation_kind site last m sp fp ca v (proj1 Msite) Cm Ms Fs Ca Flow Tail)
as(en & fin & o & At & Eq & Msg & Kind & Mark & Mem & Start & Size & Contract & Scalar & Run & End & Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back & Exit).
split;[exact Back|split;[exact Exit|]].
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_ & V)|(ex & -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal (@memory 64 _) Eq:memory en=memory site)as W.
unfold gas_cell;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ (conj Bad Ptr))))))).
exact(created_key_keep site en bs tx msg fence first ca (preserve_reservations_frame site en _ _ _ _ _ Eq) New).
Qed.
End Loss.
End Qz243e.

Module Qz243f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd65 Qz6aa Qz1302 Qze50 Qz129e Qz81 Qze99 Qz5 Qz12ab Qzdde Qz6a5 Qz159 Qz129f Qz1c7 Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Parameters.
Import ListNotations.

Lemma creation_tables {F}(x t:state 64 F) root site bs pl rows n bo arr tx log builder msg fence first (m fp sp:word 64):
reached root x site t ->
indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first ->
globals t=globals x |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory t a=memory x a) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Path (R & Ix & Order & Links) Gl Low Outside.
pose proof(reached_domain _ _ _ _ Path)as Dom.
pose proof(Qze50.reached_byte_order _ _ _ _ Path)as Byte.
assert(Keys:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k K;rewrite Gl,FLOOKUP_UPDATE;destruct K as[<-|[<-|[<-|[]]]];reflexivity. }
pose proof R as(hp & _ & _ & _ & H & Al & Hi & BT & _).
assert(P:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact H).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory x a).
{ intros;apply Outside;left;change(w2n hp<=scratchStart)in Hi;lia. }
split.
- apply(runtime_message_frame x t bs pl rows n bo arr tx log builder msg fence first hp hp R H P Al (conj(N.le_refl _)Hi));try assumption;apply Keys;cbn;auto.
- split.
+ destruct Ix as((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb).
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(bounded_message_index_field x t bs pl rows n bo arr tx log builder msg fence first hp hp false (Build_record_table 8 20 24 32) a R H (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra (N.le_refl _) Dom Byte (fun a L _=>Keep a L))as(As & Ar).
destruct(bounded_message_index_field x t bs pl rows n bo arr tx log builder msg fence first hp hp true _ b R H Bin ltac:(change(72+8<=80);lia) Sb Rb (N.le_refl _) Dom Byte (fun a L _=>Keep a L))as(Bs & Br).
split;[exists hp,a;exact(conj P(conj As(conj Ar Wa)))|exists hp,b;exact(conj P(conj Bs(conj Br Wb)))].
+ assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields x t bs pl rows n bo arr tx log builder msg fence first
hp hp bs 80 R H P (N.le_refl _) Own BT Dom Byte (fun a Lo _=>Keep a Lo))as(Cells & Transfer).
split.
* apply(transaction_field_floor_frame x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
* intros spec Member;exact(Transfer spec Member (Links spec Member)).
Qed.
End Qz243f.

Module Qz2440.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.


Import Qz1e9e Qz1ea1 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd4 Qzd2 Qzde Qz8b1 Qz31e Qze6f Qze6b Qz18 Qze93 Qz2c2 Qz159 Qz5 Qz3 Qz81 Qz2dd Qz1 Qz2ac Qze3 Qz1c5 Qz6f5 Qz12c1 Qz54 Qz55 Qze78 Qz17c Qz8f Qz101f.
Import Qz89 Qz56 Qz76.
Import Qz1e9f Qz2017 Qz1b6b.

Import Qz202f Qzfc8 Qzfd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* push_site also keeping the parent's capacity cell +232. *)
Theorem message_push_cap {F}(e u:state 64 F) q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
gas_cell e parent 144=panSem.Word rd ->gas_cell e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16 /\gas_cell u parent 232=gas_cell e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(finish_push_message e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':placed_stack ds parent)
by(apply(placed_stack_frame e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:gas_cell ds parent 144=panSem.Word rd)by(unfold gas_cell;rewrite Mem;exact R144).
assert(R216d:gas_cell ds parent 216=panSem.Word cp)by(unfold gas_cell;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(failed_push_entry_gen ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea) Acc Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evds)|split;unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa & hp' & Hp' & Hpl').
destruct(returned_push_entry_gen ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evds)|split;unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Mem;reflexivity]].
Qed.

Theorem creation_push_cap {F}(e u:state 64 F) q args(rec parent prev ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->state_frame sn=state_frame e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell e parent 16 /\gas_cell mid parent 232=gas_cell e parent 232) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16 /\gas_cell u parent 232=gas_cell e parent 232.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(finish_push_creation e u q args Site Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid & Room & (hp & Hp & Hpl) & Hmid & Hcap).
set(x:=set_var(strlit "empty")v ds)in *.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:active_child x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:placed_stack x parent)
by(apply(placed_stack_frame mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:return_room x parent prev)by exact(room_memory mid x parent prev Memx Room).
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(creation_empty_kept sn mid None Csn F4);change(FLOOKUP(globals(state_frame sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:heap_ptr_at x hp)by(unfold heap_ptr_at;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & y & cargs & body & ls & rt & val & z & Ea & Ey & En & Run & ->)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(failed_push_entry_room x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea) Acc Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evx)|split;unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Memx;exact Hcap]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys incorporate_success_call _ _ _(proj1 Mx) ltac:(cbn;tauto) Ea)as Ka.
pose proof(mapped_preserved _ _ _ _ Ea Mx)as Ma.
destruct(creation_retdata_words a y parent ew(proj1 Ma)(kept_active _ _ _ Ka Evx) Fr(kept_empty _ _ _ Ka Empx) Ey)as(Wy & Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(address_call_data y z cargs body ls rt val Cy En Run)as(Mz & Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:parent_words x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(words_trans _ _ _ _(words_of_fields _ _ _ Pa) Wy a0 H0). }
assert(K:keys_kept x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(keys_trans _ _ _ Ka Ky k I). }
split;[exact(kept_active _ _ _ K Evx)|split;unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Memx;exact Hcap]].
Qed.

Theorem push_site2 {F}(e u:state 64 F) q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
gas_cell e parent 144=panSem.Word rd ->gas_cell e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->state_frame sn=state_frame e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell e parent 16 /\gas_cell mid parent 232=gas_cell e parent 232) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16 /\gas_cell u parent 232=gas_cell e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(message_push_cap e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)
as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;
exact(creation_push_cap e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Qz2440.

Module Qz2441.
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
Import panSem.
Import Qz1024 Qz1022 Qzc14.
Import Qze68 Qzea0 Qz16f2 Qz60c Qz1e.
Import Qz1483 Qz1715 Qze50.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz16f3 Qz1711 Qz1681 Qz479 Qz477 Qz473 Qz8b1 Qz2c2 Qz1 Qz5 Qz3 Qze1 Qz2ac Qz18 Qz1576 Qzdde Qzd52 Qz1ba Qzd4 Qz1a9 ProtectedGlobal Qz1710 Qz170f Qz31e Qzd65 Qz8b7 Qz2c8 Qze67 Qze7a Qz101f Qz3de Qz4f5 Qz159 Qz4f Qz184 Qz54 Qzde.
Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz378 Qz14a Qzd87 Qzdb0 Qz6f5 Qz1717 Qz1722 Qz1723 Qz1336 Qz1719 Qz8c.
Import Qz1c5 Qze0 Qz55 Qz1b39 Qze89 Qz318 Qz17c Qze78 Qz1218 Qz46c Qz150a Qz1713 Qz81.
Import Qz1010 Qz1b3c Qze3 Qz1b3a Qz148 Qz467 Qz42 Qz1b3b Qz1263.
Import lemmas.
Import Qz3 Qz5 Qz1 Qz2c Qz899 Qz8b0 Qzde Qz8b1 Qz8b5 Qz1bd Qz1da Qz1b3 Qz81 Qz54.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d.
Import alignment.
Import alist.
Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz3de Qz171e Qz201a Qz1713 Qz1711 Qz2c8 Qz17a Qze67 Qze7a Qz101f Qz150a Qz16f3 Qz15c4 Qz1712 Qz1710 Qz170f Qz2ac Qz31e Qz479 Qz477 Qz171a Qze50.

Import Qz1719 Qz18c4 Qz2026 Qz2027 Qz1718 Qz1336 Qz123e.
Import extra.
Import Qz18c5 Qz18c9.
Import Qz1716 Qze7a Qz188f Qz16f3 Qz1483.
Import Qz1231 Qz188b Qze7d Qz2ec.

Import Qz2029 Qz1ea0 Qz2028 Qz1711 Qz314 Qz1b3d.


Import Qz1e9e Qz1ea1 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd4 Qzd2 Qzde Qz8b1 Qz31e Qze6f Qze6b Qz18 Qze93 Qz2c2 Qz159 Qz5 Qz3 Qz81 Qz2dd Qz1 Qz2ac Qze3 Qz1c5 Qz6f5 Qz12c1 Qz54 Qz55 Qze78 Qz17c Qz8f Qz101f Qzfc8.
Import Qz89 Qz56 Qz76.
Import Qz1e9f Qz2017 Qz1b6b Qzfd4.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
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

Import Qzdca Qz86 Qz16a Qz11fd Qz49.

Import Qz41a Qz41b Qz44f.
Import Qz1386.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz382 Qz1384 Qzdf7 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzf83 Qzf13 Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz1540 Qz1524.
Import Qz1382.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1465.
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
Import Qz1675 Qz1677 Qz1533 Qzdcb.
Import Qz1668 Qze9f Qzeb3 Qze9a.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz167d Qz16f1 Qz1680 Qz167f Qz16f4 Qz479.
Import Qz150a Qz60c Qze68 Qzea0.
Import Qz1262 Qzddd.
Import Qze67 Qze6d Qze6e Qz4c0.
Import Qz100c.
Import Qze66 Qz4c4 Qze6b Qz16f5.
Import Qz4b7.
Import Qz2c8 Qz2c Qz899 Qz8b0 Qz8b5.


Import Qz50 Qz156 Qz1d0 Qz2b5 Qz51.
Import Qz11 Qz131c Qz712 Qz155 Qz2b Qz166.
Import Qz131d Qz167 Qz18f Qz1325 Qz492 Qz18d.
Import Qz5d9 Qzf0 Qz1c5.
Import Qz1bcd.
Import Qz1bca.
Import Qz1326 Qz1bcf Qz202c Qz491 Qz165e.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz63 Qz67 Qz4f9 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz101e Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211 Qz11f1 Qz120d Qz1212.
Import Qz122d Qz122e Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz389 Qzc8d Qz122f.
Import Qz202b Qz1230.
Import Qz1e9e Qz1714 Qz2b4 Qzd2 Qz1010 Qz2013 Qz6f5 Qzd7b Qz149 Qz494 ProtectedGlobal.
Import Qz378.
Import Qz2014 Qz1349 Qz127b.
Import Qz202f Qz2030 Qz2031 Qz2032.
Import Qz2018 Qz2033 Qz2034 Qz1b3d Qz1b6b.
Import Qz2035 Qz2036 Qz48b Qz48c.
Import Qz2ef Qz2037 Qz2039 Qz2b2 Qz1350 Qz135a.
Import Qz203a Qz2028 Qz202a Qz1ea2.
Import Qzf3b Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330.
Import Qzf47.
Import Qz318 Qzf48 Qz326.
Import Qzf4b Qzef6 Qzef5.

Import Qzf4e Qz64f Qz64e Qz629.
Import Qz499 Qz1c7.
Import Qz6f8 Qz8ad Qz45a Qz450.



Import Qz203b Qz1884 Qze50 Qz477 Qz1e84.
Import Qz1e85 Qz159 Qz1e87 Qz1e89 Qz1ecb Qz1e26 Qz203c.
Import Qz187d Qz203f Qz60f Qz8b8.
Import Qz2040 Qz2042 Qz2017 Qz202d.
Import Qz187e Qzf4f Qz2ac Qz4f Qz1a9 Qz4a Qz3b7 Qz4ff Qzf46 Qz2e5 Qzf Qz23 Qzf49 Qz187f Qz17c Qz3e4 Qzf51 Qze3 Qz1da.
Import Qz1374 Qz3d1 Qz3cb Qz89d Qz3b9 Qz86a Qz3be Qz8b1 Qz3d2.
Import Qz5d5.
Import Qzf50.
Import Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55.
Import Qz18 Qz3e7 Qz461 Qz2c2.

Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463.
Import Qz466 Qz468 Qz467 Qz462.
Import Qzf3c Qz473 Qz465 Qz3de.
Import Qz1b3 Qz1b4 Qz8f Qzd4 Qz1af Qz54 Qz8c Qz325 Qz40 Qz64 Qz2ee Qz46d Qz469 Qz46f Qz1b9 Qz2e2 Qz1bd Qz81 Qz5 Qz1e Qz472 Qz489 Qz1b0 Qzc Qz10 Qz3 Qze1.
Import Qzf3d.
Import Qz46b Qz1c Qz3b8 Qzf4a Qz471 Qz1bc Qz464 Qz46c Qz46e.
Import ffi.
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Import Qz48e.
Import Qz48f Qz491 Qz499.
Import Qze1 Qz715 Qz494.
Import Qz2043 Qz1e83 Qz716 Qz18 Qzde Qz3d1 Qz1c7 Qz3b9 Qz42 Qz8c Qz50 Qz1a Qzd4 Qz492 Qz467.
Import Qz1218 Qz1383 Qz325 Qz2044 Qz6ff Qz1262 Qz7.
Import Qz2045 Qz189a Qz2e5 Qz2e2 Qz202d.
Import Qz202f Qzfc8 Qzfd4.
Import Qz2049 Qz2440 Qz2046.
Open Scope N_scope.
Local Opaque evaluate.

(* The finish stack-push room from the bundled entry facts and the creation callback keeping +232. *)
Lemma room_from_facts(fin:state 64 HostMemory.HostMemory) child rec parent prev:
finish_entry_facts fin child rec parent prev ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16 /\gas_cell mid parent 232=gas_cell fin parent 232) ->
finish_push_room fin.
Proof.
intros(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38) Cr.
exact(finish_room_from_sites fin parent sp cap H1 H7 H19 H20 H21 H22
(fun q u args L C=>push_site2 fin u q args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L C)).
Qed.
End Qz2441.

Module Qz2442.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.


Import Qz1e9e Qz1ea1 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd4 Qzd2 Qzde Qz8b1 Qz31e Qze6f Qze6b Qz18 Qze93 Qz2c2 Qz159 Qz5 Qz3 Qz81 Qz2dd Qz1 Qz2ac Qze3 Qz1c5 Qz6f5 Qz12c1 Qz54 Qz55 Qze78 Qz17c Qz8f Qz101f.
Import Qz89 Qz56 Qz76.
Import Qz1e9f Qz2017 Qz1b6b.

Import Qz202f Qzfc8 Qzfd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* push_site also keeping the parent's base +8 and capacity +232. *)
Theorem message_push_cap8 {F}(e u:state 64 F) q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
gas_cell e parent 144=panSem.Word rd ->gas_cell e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16 /\gas_cell u parent 232=gas_cell e parent 232 /\gas_cell u parent 8=gas_cell e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(finish_push_message e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':placed_stack ds parent)
by(apply(placed_stack_frame e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:gas_cell ds parent 144=panSem.Word rd)by(unfold gas_cell;rewrite Mem;exact R144).
assert(R216d:gas_cell ds parent 216=panSem.Word cp)by(unfold gas_cell;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(failed_push_entry_gen ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea) Acc Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evds)|split;[|split];unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold comp_cell;left;reflexivity)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa & hp' & Hp' & Hpl').
destruct(returned_push_entry_gen ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evds)|split;[|split];unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold comp_cell;left;reflexivity)),Mem;reflexivity]].
Qed.

Theorem creation_push_cap8 {F}(e u:state 64 F) q args(rec parent prev ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->state_frame sn=state_frame e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell e parent 16 /\gas_cell mid parent 232=gas_cell e parent 232 /\gas_cell mid parent 8=gas_cell e parent 8) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16 /\gas_cell u parent 232=gas_cell e parent 232 /\gas_cell u parent 8=gas_cell e parent 8.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(finish_push_creation e u q args Site Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid & Room & (hp & Hp & Hpl) & Hmid & Hcap & Hbase).
set(x:=set_var(strlit "empty")v ds)in *.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:active_child x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:placed_stack x parent)
by(apply(placed_stack_frame mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:return_room x parent prev)by exact(room_memory mid x parent prev Memx Room).
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(creation_empty_kept sn mid None Csn F4);change(FLOOKUP(globals(state_frame sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:heap_ptr_at x hp)by(unfold heap_ptr_at;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & y & cargs & body & ls & rt & val & z & Ea & Ey & En & Run & ->)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(failed_push_entry_room x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea) Acc Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evx)|split;[|split];unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold comp_cell;left;reflexivity)),Memx;exact Hbase]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys incorporate_success_call _ _ _(proj1 Mx) ltac:(cbn;tauto) Ea)as Ka.
pose proof(mapped_preserved _ _ _ _ Ea Mx)as Ma.
destruct(creation_retdata_words a y parent ew(proj1 Ma)(kept_active _ _ _ Ka Evx) Fr(kept_empty _ _ _ Ka Empx) Ey)as(Wy & Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(address_call_data y z cargs body ls rt val Cy En Run)as(Mz & Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:parent_words x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(words_trans _ _ _ _(words_of_fields _ _ _ Pa) Wy a0 H0). }
assert(K:keys_kept x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(keys_trans _ _ _ Ka Ky k I). }
split;[exact(kept_active _ _ _ K Evx)|split;[|split];unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold comp_cell;left;reflexivity)),Memx;exact Hbase]].
Qed.

Theorem push_site3 {F}(e u:state 64 F) q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
gas_cell e parent 144=panSem.Word rd ->gas_cell e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->state_frame sn=state_frame e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell e parent 16 /\gas_cell mid parent 232=gas_cell e parent 232 /\gas_cell mid parent 8=gas_cell e parent 8) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16 /\gas_cell u parent 232=gas_cell e parent 232 /\gas_cell u parent 8=gas_cell e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(message_push_cap8 e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)
as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;
exact(creation_push_cap8 e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Qz2442.

Module EndsPush.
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
Import lemmas.
Import finite_map.
Import SourceSemantics.
Import asm.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz4bc Qz4be Qz2c0.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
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

Import Qzdca Qz86 Qz16a Qzef Qz11fd Qz49.

Import Qz41a Qz41b Qz44f.
Import Qz1386.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz382 Qz1384 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzef6 Qzf83 Qzf13 Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1270 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz1540 Qz1524.
Import Qz1382.
Import Qzc08 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb.
Import Qz1668 Qze9f Qzeb3 Qze9a.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz1680 Qz167f.

Import Qz1262.
Import Qze6d Qze6e.
Import Qz100c.
Import Qz123e Qz1454 Qz64f Qz64e Qz1238 Qz1231 Qz3e4 Qz314.
Import Qz1024 Qz1022.
Import Qzea0 Qz16f2 Qz60c.
Import Qz1483 Qz1715.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz1681 Qz1576 Qzd52 Qz1ba Qz8b7 Qz184.
Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz14a Qzd87 Qzdb0 Qz6f5 Qz1717 Qz1722 Qz1723 Qz1336 Qz1719.
Import Qz1c5 Qze0 Qz1b39 Qz1218.
Import Qz1b3c Qz1b3a Qz148 Qz467 Qz42 Qz1b3b Qz1263.
Import Qz8b0 Qz8b5.
Import Qzd66 ProtectedGlobal.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7.
Import Qze68 Qzdf7.
Import Qz2ee Qze65.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2b5 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz100d Qz17b Qz101e Qz97d.
Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz3de Qz171e Qz201a Qz1713 Qz1711 Qz2c8 Qz17a Qze67 Qze7a Qz101f Qz150a Qz16f3 Qz15c4 Qz1712 Qz1710 Qz170f Qz2ac Qz31e Qz479 Qz477 Qz171a Qze50.

Import Qz1719 Qz18c4 Qz2026 Qz2027 Qz1718 Qz1336 Qz123e.
Import Qz18c5 Qz18c9.
Import Qz1716 Qz188f Qz16f3 Qz1483.
Import Qz1231 Qz188b Qz2ec.

Import Qz2029 Qz1ea0 Qz1711 Qz314.
Import Qze66 Qz4c4 Qz16f5.



Import Qz1ea1 Qz1bcc Qz131b Qze6f Qze6b Qz2c2 Qz12c1.
Import Qz89 Qz56 Qz76.
Import Qz1e9f.
Import Qz4b7.
Import Qz2c8 Qz2c Qz899 Qz8b0 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz54.


Import Qz50 Qz8f Qz1c Qzc Qz10 Qz156 Qz1d0 Qz2b5 Qz42 Qz51.
Import Qz11 Qz131c Qz712 Qz155 Qz2b Qz166.
Import Qz131d Qz2dd Qz167 Qz18f Qz1325 Qz489 Qz492 Qz18d.
Import Qz5d9 Qzf0 Qz1c5.
Import Qz1bcd.
Import Qz1bca.
Import Qz1326 Qz1bcf Qz202c Qz491 Qz165e.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz63 Qz67 Qz4f9 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211 Qz11f1 Qz120d Qz1212.
Import Qz122d Qz122e Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz389 Qzc8d Qz122f.
Import Qz202b Qz1230.
Import Qz1e9e Qz1714 Qz148 Qz2b4 Qz1 Qzd2 Qz8b1 Qz4a Qzde Qz3d2 Qzd4 Qz1010 Qz2013 Qz81 Qz18 Qz3 Qz5 Qze3 Qz2ac Qz6f5 Qzd7b Qz149 Qz494 ProtectedGlobal.
Import Qz378.
Import Qz2014 Qz1349 Qz127b.
Import Qz202f Qz2030 Qz2031 Qz2032.
Import Qz2018 Qz2033 Qz2034 Qz1b3d Qz1b6b.
Import Qz2035 Qz2036 Qz48b Qz48c.
Import Qz2ef Qz2037 Qz2039 Qz2b2 Qz1350 Qz135a.
Import Qz203a Qz2028 Qz202a Qz1ea2.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.


Import Qz3de Qz8c Qz4f.
Import Qz203b Qz1884 Qze50 Qz477 Qz1e84.
Import Qz1e85 Qz159 Qz1e87 Qz1e89 Qz1ecb Qz1e26 Qz203c.
Import Qz187d Qz203f Qz60f Qz8b8.
Import Qz2040 Qz2042 Qzf51 Qz2017 Qz325 Qz202d.
Import ffi.
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Import Qz48e.
Import Qz48f Qz491 Qz499.
Import Qze1 Qz715 Qz494.
Import Qz2043 Qz1e83 Qz716 Qz18 Qzde Qz2e2 Qz3d1 Qz1c7 Qz3b9 Qz42 Qz8c Qz50 Qz1a Qzd4 Qz492 Qz467.
Import Qz1218 Qz1383 Qz325 Qz2044 Qz6ff Qz1262 Qz7.
Import Qz17c Qz1010 Qz1c Qz2046 Qz40.
Open Scope N_scope.

(* Programs whose every normal completion ends with a discarded stack_push call. *)
Fixpoint ends_push(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "stack_push")
|Seq _ b=>ends_push b
|If _ a b=>ends_push a && ends_push b
|Dec _ _ _ a=>ends_push a
|DecCall _ _ _ _ a=>ends_push a
|_=>false end.

Section EndsPush.
Context {F:Type}(root:prog 64)(fin:state 64 F)(parent sp:word 64).
Hypothesis Site:forall u args z,lreach root fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->
evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->gas_cell z parent 16=panSem.Word(sp+n2w 1)%w.

Theorem ends_push_height(x:prog 64*state 64 F):lreach root fin(fst x)(snd x) ->ends_push(fst x)=true ->
forall w,evaluate x=(None,w) ->gas_cell w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros R Q w E.
assert(Go:forall q u,lchild p s q u ->ends_push q=true ->forall w',evaluate(q,u)=(None,w') ->gas_cell w' parent 16=panSem.Word(sp+n2w 1)%w).
{ intros q u C Qq w' Eq;exact(IH(q,u)(child_decreases _ _ _ _(lchild_child _ _ _ _ C))(lrs _ _ _ _ _ _ R C)Qq w' Eq). }
clear IH;destruct p;cbn[ends_push]in Q;try discriminate Q.
all:lazymatch type of E with
|evaluate(Dec ?x ?sh ?e ?a,_)=_ =>
pose proof E as E0;destruct(normal_decl _ _ _ _ _ _ E)as(val & u & V & Ea & ->);
rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite ?fix_clock_evaluate in E0;rewrite V in E0;
destruct(bool_decide _)eqn:S in E0;[apply bool_decide_spec in S|discriminate E0];
exact(Go a(set_var x val s)(l_dec x sh e a s val V ltac:(first[exact S|exact(eq_sym S)]))Q u Ea)
|evaluate(Seq ?a ?b,_)=_ =>
destruct(seq_done _ _ _ _ E)as(m & Ea & Eb);exact(Go b m(l_seqr a b s m Ea)Q w Eb)
|evaluate(If ?g ?a ?b,_)=_ =>
apply Bool.andb_true_iff in Q as[Qa Qb];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;
destruct(eval s g)as[[[wd]| | ]|]eqn:G;try discriminate E;
pose proof(l_branch g a b s wd G)as C;
destruct(negb _)in C,E;[exact(Go a s C Qa w E)|exact(Go b s C Qb w E)]
|evaluate(DecCall ?k ?sh ?f ?args ?a,_)=_ =>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]z]eqn:Run;[destruct r0 as[| | | |val|tag exn|evt]|];try discriminate E;
destruct(_ && _)%bool eqn:Sh;[|discriminate E];
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2;
destruct(evaluate(a,_))as[r' last]eqn:Body in E;injection E as -> <-;
exact(Go a _(l_cont k sh f args a s b ls rt val z(ex_intro _ vs(conj A(conj L Ck)))Run
ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)]))Q last Body)
|evaluate(panLang.Call ?o ?f ?args,_)=_ =>
destruct o as[[d h]|];[|discriminate Q];destruct d;[discriminate Q|];destruct h;[discriminate Q|];
apply bool_decide_spec in Q;subst f;exact(Site s args w R E)
end.
Qed.
End EndsPush.
End EndsPush.

Module Qz2444.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz4bc Qz4be Qz2c0.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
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

Import Qzdca Qz86 Qz16a Qzef Qz11fd Qz49.

Import Qz41a Qz41b Qz44f.
Import Qz1386.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz382 Qz1384 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzef6 Qzf83 Qzf13 Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1270 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz1540 Qz1524.
Import Qz1382.
Import Qzc08 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb.
Import Qz1668 Qze9f Qzeb3 Qze9a.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz1680 Qz167f.

Import Qz1262.
Import Qze6d Qze6e.
Import Qz100c.
Import Qz123e Qz1454 Qz64f Qz64e Qz1238 Qz1231 Qz3e4 Qz314.
Import Qz1024 Qz1022.
Import Qzea0 Qz16f2 Qz60c.
Import Qz1483 Qz1715.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz1681 Qz1576 Qzd52 Qz1ba Qz8b7 Qz184.
Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz14a Qzd87 Qzdb0 Qz6f5 Qz1717 Qz1722 Qz1723 Qz1336 Qz1719.
Import Qz1c5 Qze0 Qz1b39 Qz1218.
Import Qz1b3c Qz1b3a Qz148 Qz467 Qz42 Qz1b3b Qz1263.
Import Qz8b0 Qz8b5.
Import Qzd66 ProtectedGlobal.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7.
Import Qze68 Qzdf7.
Import Qz2ee Qze65.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2b5 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz100d Qz17b Qz101e Qz97d.
Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz3de Qz171e Qz201a Qz1713 Qz1711 Qz2c8 Qz17a Qze67 Qze7a Qz101f Qz150a Qz16f3 Qz15c4 Qz1712 Qz1710 Qz170f Qz2ac Qz31e Qz479 Qz477 Qz171a Qze50.

Import Qz1719 Qz18c4 Qz2026 Qz2027 Qz1718 Qz1336 Qz123e.
Import Qz18c5 Qz18c9.
Import Qz1716 Qz101f Qz17a Qze7a Qz188f Qz2c2 Qz16f3 Qz1483 Qz1010.
Import Qz1231 Qze78 Qz188b Qze7d Qz2ec.
Import Qz31e.
Import Qz2029 Qz1ea0 Qz1711 Qz314 Qz1b3d.
Import Qz202a Qz2028 Qze66 Qz4c4 Qze6b Qz4b7 Qz16f5.
Import Qz202c.
Open Scope N_scope.

(* room_push_layout with the ev global in place of the full chain. *)
Theorem push_body_height {F} (s t:state 64 F) ev base capacity sp ret:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n base+32*w2n capacity<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\gas_cell t ev 8=panSem.Word base /\gas_cell t ev 232=panSem.Word capacity /\gas_cell t ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Gap Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u capacity _ (frame_slot_read x ev 232 capacity Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord capacity)x) in Body.
assert(S:has_word y(strlit "sp")sp /\has_word y(strlit "cap")capacity) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as (S & C).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
rewrite S,C in Body;cbn [ValWord word_cmp] in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true) by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn [negb] in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite(evaluate_eqn(Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body;rewrite S in Body;cbn [ValWord word_cmp] in Body.
destruct(bool_decide(sp=n2w 1024)) eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity) in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(push_tail_updates_height y v ev base sp capacity ret M Fr Ev Base Cap S Gap Room Wid Body) as (Gl & Slot & C' & H).
pose proof(eq_trans Last End) as Eq;injection Eq as Mem Globals.
split;[exact(eq_trans Globals Gl)|unfold gas_cell in *;rewrite Mem;auto].
Qed.

(* A stack_push callee entry with room: the parent height goes from sp to sp+1, base/cap and globals kept. *)
Lemma push_entry_height {F}(x z:state 64 F) args body ls rt rv ev base sp cap:
mapped x ->frame_record ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
gas_cell x ev 8=panSem.Word base ->gas_cell x ev 16=panSem.Word sp ->gas_cell x ev 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n ev ->
Qz81.entry_call x(strlit "stack_push")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->
globals z=globals x /\gas_cell z ev 8=panSem.Word base /\gas_cell z ev 232=panSem.Word cap /\gas_cell z ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev B S C Room Lim Gap Enter Run.
destruct(stack_push_entry_width x args body ls rt(proj1 M)Enter)as(-> & Width).
exact(push_body_height(set_locals ls(dec_clock x))z ev base cap sp rv M Fr Ev B S C Room Lim Gap Width Run).
Qed.
End Qz2444.

Module Qz2445.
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
Import panSem.
Import Qz1024 Qz1022 Qzc14.
Import Qze68 Qzea0 Qz16f2 Qz60c Qz1e.
Import Qz1483 Qz1715 Qze50.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz16f3 Qz1711 Qz1681 Qz479 Qz477 Qz473 Qz8b1 Qz2c2 Qz1 Qz5 Qz3 Qze1 Qz2ac Qz18 Qz1576 Qzdde Qzd52 Qz1ba Qzd4 Qz1a9 ProtectedGlobal Qz1710 Qz170f Qz31e Qzd65 Qz8b7 Qz2c8 Qze67 Qze7a Qz101f Qz3de Qz4f5 Qz159 Qz4f Qz184 Qz54 Qzde.
Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz378 Qz14a Qzd87 Qzdb0 Qz6f5 Qz1717 Qz1722 Qz1723 Qz1336 Qz1719 Qz8c.
Import Qz1c5 Qze0 Qz55 Qz1b39 Qze89 Qz318 Qz17c Qze78 Qz1218 Qz46c Qz150a Qz1713 Qz81.
Import Qz1010 Qz1b3c Qze3 Qz1b3a Qz148 Qz467 Qz42 Qz1b3b Qz1263.
Import lemmas.
Import Qz3 Qz5 Qz1 Qz2c Qz899 Qz8b0 Qzde Qz8b1 Qz8b5 Qz1bd Qz1da Qz1b3 Qz81 Qz54.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d.
Import alignment.
Import alist.
Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz3de Qz171e Qz201a Qz1713 Qz1711 Qz2c8 Qz17a Qze67 Qze7a Qz101f Qz150a Qz16f3 Qz15c4 Qz1712 Qz1710 Qz170f Qz2ac Qz31e Qz479 Qz477 Qz171a Qze50.

Import Qz1719 Qz18c4 Qz2026 Qz2027 Qz1718 Qz1336 Qz123e.
Import extra.
Import Qz18c5 Qz18c9.
Import Qz1716 Qze7a Qz188f Qz16f3 Qz1483.
Import Qz1231 Qz188b Qze7d Qz2ec.

Import Qz2029 Qz1ea0 Qz2028 Qz1711 Qz314 Qz1b3d.


Import Qz1e9e Qz1ea1 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd4 Qzd2 Qzde Qz8b1 Qz31e Qze6f Qze6b Qz18 Qze93 Qz2c2 Qz159 Qz5 Qz3 Qz81 Qz2dd Qz1 Qz2ac Qze3 Qz1c5 Qz6f5 Qz12c1 Qz54 Qz55 Qze78 Qz17c Qz8f Qz101f Qzfc8.
Import Qz89 Qz56 Qz76.
Import Qz1e9f Qz2017 Qz1b6b Qzfd4.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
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

Import Qzdca Qz86 Qz16a Qz11fd Qz49.

Import Qz41a Qz41b Qz44f.
Import Qz1386.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz382 Qz1384 Qzdf7 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzf83 Qzf13 Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz1540 Qz1524.
Import Qz1382.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1465.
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
Import Qz1675 Qz1677 Qz1533 Qzdcb.
Import Qz1668 Qze9f Qzeb3 Qze9a.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz167d Qz16f1 Qz1680 Qz167f Qz16f4 Qz479.
Import Qz150a Qz60c Qze68 Qzea0.
Import Qz1262 Qzddd.
Import Qze67 Qze6d Qze6e Qz4c0.
Import Qz100c.
Import Qze66 Qz4c4 Qze6b Qz16f5.
Import Qz4b7.
Import Qz2c8 Qz2c Qz899 Qz8b0 Qz8b5.


Import Qz50 Qz156 Qz1d0 Qz2b5 Qz51.
Import Qz11 Qz131c Qz712 Qz155 Qz2b Qz166.
Import Qz131d Qz167 Qz18f Qz1325 Qz492 Qz18d.
Import Qz5d9 Qzf0 Qz1c5.
Import Qz1bcd.
Import Qz1bca.
Import Qz1326 Qz1bcf Qz202c Qz491 Qz165e.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz63 Qz67 Qz4f9 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz101e Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211 Qz11f1 Qz120d Qz1212.
Import Qz122d Qz122e Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz389 Qzc8d Qz122f.
Import Qz202b Qz1230.
Import Qz1e9e Qz1714 Qz2b4 Qzd2 Qz1010 Qz2013 Qz6f5 Qzd7b Qz149 Qz494 ProtectedGlobal.
Import Qz378.
Import Qz2014 Qz1349 Qz127b.
Import Qz202f Qz2030 Qz2031 Qz2032.
Import Qz2018 Qz2033 Qz2034 Qz1b3d Qz1b6b.
Import Qz2035 Qz2036 Qz48b Qz48c.
Import Qz2ef Qz2037 Qz2039 Qz2b2 Qz1350 Qz135a.
Import Qz203a Qz2028 Qz202a Qz1ea2.
Import Qzf3b Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330.
Import Qzf47.
Import Qz318 Qzf48 Qz326.
Import Qzf4b Qzef6 Qzef5.

Import Qzf4e Qz64f Qz64e Qz629.
Import Qz499 Qz1c7.
Import Qz6f8 Qz8ad Qz45a Qz450.



Import Qz203b Qz1884 Qze50 Qz477 Qz1e84.
Import Qz1e85 Qz159 Qz1e87 Qz1e89 Qz1ecb Qz1e26 Qz203c.
Import Qz187d Qz203f Qz60f Qz8b8.
Import Qz2040 Qz2042 Qz2017 Qz202d.
Import Qz187e Qzf4f Qz2ac Qz4f Qz1a9 Qz4a Qz3b7 Qz4ff Qzf46 Qz2e5 Qzf Qz23 Qzf49 Qz187f Qz17c Qz3e4 Qzf51 Qze3 Qz1da.
Import Qz1374 Qz3d1 Qz3cb Qz89d Qz3b9 Qz86a Qz3be Qz8b1 Qz3d2.
Import Qz5d5.
Import Qzf50.
Import Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55.
Import Qz18 Qz3e7 Qz461 Qz2c2.

Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463.
Import Qz466 Qz468 Qz467 Qz462.
Import Qzf3c Qz473 Qz465 Qz3de.
Import Qz1b3 Qz1b4 Qz8f Qzd4 Qz1af Qz54 Qz8c Qz325 Qz40 Qz64 Qz2ee Qz46d Qz469 Qz46f Qz1b9 Qz2e2 Qz1bd Qz81 Qz5 Qz1e Qz472 Qz489 Qz1b0 Qzc Qz10 Qz3 Qze1.
Import Qzf3d.
Import Qz46b Qz1c Qz3b8 Qzf4a Qz471 Qz1bc Qz464 Qz46c Qz46e.
Import ffi.
Import Qze3 Qz48d Qz49.
Import Qz48e.
Import Qz48f Qz491 Qz499.
Import Qz715 Qz494.
Import Qz2043 Qz1e83 Qz716 Qz1c7 Qz1a Qz492 Qz467.
Import Qz1218 Qz1383 Qz325 Qz2044 Qz6ff Qz1262 Qz7.
Import Qz2045 Qz189a Qz2e5 Qz2e2 Qz202d.
Import Qz202f Qzfc8 Qzfd4.
Import Qz2440.
Import Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzf0 Qzd4 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz4bc Qz4be Qz2c0.
Import Qz202c.
Import Qz17c Qz1010 Qz1c Qz2046 Qz40.
Import Qz2441 Qz2442 EndsPush Qz2444 Qz2049.
Open Scope N_scope.
Local Opaque evaluate.

(* A discarded call that completes normally ran its callee to a Return; the caller keeps the callee's memory. *)
Lemma discard_none_inv {F}(s z:state 64 F) f args:
evaluate(panLang.Call(Some(None,None))f args,s)=(None,z) ->
exists vs b ls rt v u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\clock s<>0 /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\z=set_locals(locals s)u.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]u]eqn:Run;[destruct r0 as[| | | |v|tag exn|evt]|];
try solve[discriminate E];
try solve[repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E].
destruct(bool_decide(shape_of v=rt))eqn:Sv in E;cbn[negb]in E;[|discriminate E].
injection E as <-;exists vs,b,ls,rt,v,u;auto.
Qed.

(* From the bundled entry facts and the +8/+16/+232 creation callback: every push site raises the parent height by one. *)
Theorem facts_push_height(fin:state 64 HostMemory.HostMemory) child rec parent prev:
finish_entry_facts fin child rec parent prev ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16 /\gas_cell mid parent 232=gas_cell fin parent 232 /\gas_cell mid parent 8=gas_cell fin parent 8) ->
exists sp cap,gas_cell fin parent 16=panSem.Word sp /\gas_cell fin parent 232=panSem.Word cap /\w2n sp<w2n cap /\
forall u args z,lreach(function_body guestFn_finish_child)fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->
evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->gas_cell z parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38) Cr.
exists sp,cap;split;[exact H19|split;[exact H20|split;[exact H21|]]].
intros u args z L E.
destruct(push_site3 fin u _ args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L ltac:(split;reflexivity))
as(Act & K16 & K232 & K8).
pose proof(path_mapped _ _ _ _ H1(lreach_reached _ _ _ _ L))as Mu.
destruct(discard_none_inv u z _ args E)as(vs & b & ls & rt & v & u' & A & Lk & Ck & Run & ->).
destruct(push_entry_height u u' args b ls rt v parent base sp cap Mu H7 Act
ltac:(rewrite K8;exact H18) ltac:(rewrite K16;exact H19) ltac:(rewrite K232;exact H20) H21 H22 H23
(ex_intro _ vs(conj A(conj Lk Ck)))Run)as(_ & _ & _ & Hh).
exact Hh.
Qed.
End Qz2445.

Module Qz2446.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz242b Qzd4 Qz304 Qz1 Qz40 Qz1c Qz2445 Qz81 Qz54 Qz88a Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_snapshot:prog 64:=panLang.Call(Some(Some(Local,strlit "csnap"),None))(strlit "state_snapshot")[].
Definition target_call f:prog 64:=panLang.Call(Some(None,None))f[Var Local(strlit "target")].
Definition creation_writes:=Seq(target_call(strlit "destroy_storage"))
(Seq(target_call(strlit "mark_account_created"))(target_call(strlit "increment_nonce"))).

Lemma creation_snapshot_frame(s u:S)m:
code s=guest_table ->has_word s(strlit "cm")m ->
evaluate(creation_snapshot,s)=(None,u) ->state_frame u=state_frame s /\has_word u(strlit "cm")m.
Proof.
intros C Cm Call.
assert(D:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by (vm_compute;reflexivity).
assert(Fn:lookup_code guest_table (strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with |-context[bool_decide ?P] => assert(T:bool_decide P=true) by (apply bool_decide_spec;constructor);rewrite T;reflexivity end. }

rewrite evaluate_eqn in Call;cbn [creation_snapshot evaluate_body OPT_MMAP]in Call;rewrite C,Fn in Call.
destruct(clock s=?0);[discriminate Call|];rewrite fix_clock_evaluate in Call.
destruct(evaluate(panLang.Return _,_)) as [[r|] z] eqn:Run;try destruct r;try discriminate Call.
destruct(negb _) in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _) in Call;[injection Call as <-|discriminate Call].
rewrite(return_state _ _ _ _ Run);split;[reflexivity|].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cm.
Qed.

Lemma creation_target (s z:S) m ca:
code s=guest_table ->has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->
evaluate(create_init,s)=(None,z) ->
exists x last,reached create_init s creation_writes x /\state_frame x=state_frame s /\
has_word x(strlit "target")ca /\evaluate(creation_writes,x)=(None,last) /\state_frame z=state_frame last.
Proof.
intros C Cm Cell Run.
change(create_init)with(Seq creation_snapshot(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))creation_writes))in *.
destruct(seq_done _ _ _ _ Run)as(u & Snap & Rest).
destruct(creation_snapshot_frame _ _ _ C Cm Snap)as(Eq & M).
destruct(normal_decl _ _ _ _ _ _ Rest)as(v & last & Arg & Body & ->).
destruct(load_scalar_word _ _ _ _(increment_eval _ _ _(n2w 32)M)Arg)as(w & -> & Mem).
rewrite(f_equal memory Eq:memory u=memory s)in Mem.
unfold gas_cell in Cell;rewrite Cell in Mem;injection Mem as <-.
exists(set_var(strlit "target")(ValWord ca)u),last;split.
- eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Snap)]|].
exact(dec_run _ _ _ _ _ _ Arg eq_refl).
- split;[exact Eq|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Body eq_refl)]].
Qed.

Lemma target_callee (s t:S) f key body ca:
code s=guest_table ->FLOOKUP guest_table f=Some([(key,One)],(body,One)) ->
has_word s(strlit "target")ca ->evaluate(target_call f,s)=(None,t) ->
exists en last ret,reached(target_call f)s body en /\state_frame en=state_frame s /\
has_word en key ca /\evaluate(body,en)=(Some(panSem.Return ret),last) /\
state_frame t=state_frame last /\has_word t(strlit "target")ca.
Proof.
intros C Fn H Call.
destruct(discard_none_inv _ _ _ _ Call)as(vs & b & ls & rt & v & u & Args & Lookup & Clock & Run & ->).
cbn[OPT_MMAP eval]in Args;rewrite H in Args;injection Args as <-.
assert(Entry:Qz81.entry_call s f [Var Local(strlit "target")] b ls rt).
{ exists[ValWord ca];split;[cbn[OPT_MMAP eval];rewrite H;reflexivity|auto]. }
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
lazymatch type of Lookup with context[bool_decide ?P] => assert(T:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite T in Lookup end.
injection Lookup as <- <- <-.
eexists _,u,v;split;[eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]|].
split;[reflexivity|split;[unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];change(FLOOKUP(FEMPTY |+ (key,ValWord ca))key=Some(ValWord ca));rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Run(conj eq_refl H))]].
Qed.
End Qz2446.

Module Qz2447.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz242a Qz242b Qz2446 Qzd4 Qz3 Qz1 Qz1c Qze1 Qz81 Qz54 Qze3 Qz5.
Import Qz242c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_invocation(s:S)ca body (u v:S):Prop:=
reached(function_body guestFn_start_child)s body u /\has_word u(strlit "addr")ca /\
exists ret,evaluate(body,u)=(Some(panSem.Return ret),v).

Definition creation_trace (s:S) ca z:Prop:=
exists a b c d e f,
state_frame a=state_frame s /\creation_invocation s ca (function_body guestFn_destroy_storage)a b /\
state_frame c=state_frame b /\creation_invocation s ca (function_body guestFn_mark_account_created)c d /\
state_frame e=state_frame d /\creation_invocation s ca (function_body guestFn_increment_nonce)e f /\
state_frame z=state_frame f.

Theorem creation_trace_run(s t:S)m ca r:
code s=guest_table ->has_word s(strlit "cm")m ->has_word s(strlit "kind")(n2w 2) ->
gas_cell s m 32=panSem.Word ca ->create_flow r ->evaluate(function_body guestFn_start_child,s)=(r,t) ->
exists z last,creation_locals s z /\creation_trace s ca z /\reached(function_body guestFn_start_child)s create_guard z /\
evaluate(create_guard,z)=(r,last) /\state_frame t=state_frame last.
Proof.
intros C Cm Kind Cell Flow Run.
destruct(creation_prelude s t m r C Cm Kind Flow Run)as(z & last & Site & M & Init & Guard & Rest & End).
exists z,last;split;[exact(creation_init_locals _ _ Kind Init)|split;[|auto]].
destruct(creation_target (set_var(strlit "csnap")(ValWord(n2w 0))s) z m ca C M Cell Init)as(x & fin & At & Eq & Target & Writes & Out).
pose proof(reached_trans _ _ _ _ _ _ Site At)as W.
destruct(seq_done _ _ _ _ Writes)as(y & Delete & More).
destruct(seq_done _ _ _ _ More)as(w & Mark & Nonce).
pose proof(reached_child _ _ _ _ _ _ W (seq_right_run _ _ _ _ Delete))as Y.
pose proof(reached_child _ _ _ _ _ _ Y (seq_right_run _ _ _ _ Mark))as N.
destruct(target_callee x y (strlit "destroy_storage")(strlit "addr")(function_body guestFn_destroy_storage)ca
(path_code _ _ C _ _ W) ltac:(vm_compute;reflexivity) Target Delete)as(a & b & v & P & A & Addr & Del & B & Ty).
destruct(target_callee y w (strlit "mark_account_created")(strlit "addr")(function_body guestFn_mark_account_created)ca
(path_code _ _ C _ _ Y) ltac:(vm_compute;reflexivity) Ty Mark)as(c & d & v' & Q & D & Adr & Mk & E & Tw).
destruct(target_callee w fin (strlit "increment_nonce")(strlit "addr")(function_body guestFn_increment_nonce)ca
(path_code _ _ C _ _ N) ltac:(vm_compute;reflexivity) Tw Nonce)as(e & f & v'' & R & F & Arg & Inc & G & _).
exists a,b,c,d,e,f.
refine(conj(eq_trans A Eq)(conj _(conj(eq_trans D B)(conj _(conj(eq_trans F E)(conj _(eq_trans Out G))))))).
- split;[eapply reached_trans;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply reached_trans;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- split;[exact(reached_trans _ _ _ _ _ _ N R)|split;[exact Arg|now exists v'']].
Qed.
End Qz2447.

Module Qz2448.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2429 Qz2376 Qz229a Qz2437 Qz243e Qz242a Qz242b Qz243f Qz2447 Qz182f Qz1f39 Qz225b Qz8b7 Qz3 Qz1a9 Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qz54 Qz55 Qze3 Qz5 Qz670 Qz12ab Qz1e.
Import Qz188a Qzde Qz1ebf Qz2421 Qz2c5 Qzd4 Qz1.
Import Qz242e Qz1c23.
Import Qz242c.
Import Qz243a Qz2350.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Lemma creation_frame_tables (x y:S) ca:
state_frame y=state_frame x ->Tables x ->Key x ca ->Tables y /\Key y ca.
Proof.
intros Eq Tbl K;split.
- exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(created_key_keep x y bs tx msg fence first ca(preserve_reservations_frame x y _ _ _ _ _ Eq)K).
Qed.

Definition creation_initial (h:S) second (en:S) ca o (last t:S) (r:option(result 64)):Prop:=
exists after ev rec sender sp fp m fin,state_frame fin=state_frame last /\
state_frame t=state_frame fin /\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h (nonce_tail false)after /\
reached(nonce_tail false)after (function_body guestFn_start_child)en /\
create_flow o /\evaluate(function_body guestFn_start_child,en)=(o,fin) /\
has_word en(strlit "cm")m /\has_word en(strlit "kind")(n2w 2) /\
has_word en(strlit "contract_address")ca /\has_word en(strlit "child_mark")sp /\
has_word en(strlit "child_mem_mark")fp /\has_word en(strlit "out_start")(n2w 0) /\
has_word en(strlit "out_size")(n2w 0) /\scalar_locals en resume_args /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals after |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell en m 16=panSem.Word sender /\gas_cell en m 32=panSem.Word ca /\
gas_cell en m 152=gas_cell after ev 168 /\gas_cell en m 160=gas_cell after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
separated_block_account_key bs sender /\created_key en bs tx msg fence first ca /\
~separated_block_account_key bs ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
creation_parent bs tx msg fence first after ev rec.

Theorem creation_mark_entry input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca c endmark e f z last o,
creation_initial h second en ca o last t r /\creation_locals en z /\creation_keys en c /\reached(creation_body second)h(function_body guestFn_start_child)en /\
reached frame_dispatch_call d (function_body guestFn_mark_account_created)c /\
mapped c /\Tables c /\Key c ca /\transfer_step en c bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory c a=memory en a) /\
(forall a,contained_word msg 176 a ->memory c a=memory en a) /\
creation_invocation en ca (function_body guestFn_mark_account_created)c endmark /\
state_frame e=state_frame endmark /\creation_invocation en ca (function_body guestFn_increment_nonce)e f /\
state_frame z=state_frame f /\reached(function_body guestFn_start_child)en create_guard z /\
create_flow o /\evaluate(create_guard,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(kind_from_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)
as(x & ev & rec & ca & sender & sp & fp & m & en & fin & o & Facts).
pose proof Facts as(_ & _ & At & Next & Flow & Run & Cm & Kind &
_ & _ & _ & _ & _ & _ & Low & _ & _ & _ & Gl & _ & Cell & _ & _ & Outside & _ & _ & _ & T & _ & K & _).
pose proof(creation_tables x en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as Dispatch.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(creation_trace_run en fin m ca o (proj1 Me) Cm Kind Cell Flow Run)
as(z & last & Loc & (a & b & c & v & e & f & A & (Del & _ & ret & Done) & B & Mark & E & Inc & F) & Guard & Rest & Exit).
destruct(creation_frame_tables en a ca A Te K)as(Ta & Ka).
destruct(creation_destroy input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Site (reached_trans _ _ _ _ _ _ Dispatch Del) Eq Layout (path_mapped _ _ _ _ Me Del) Ta Ka SK Before After Done)
as(Tb & Kb & Step & High & Msg).
destruct(creation_frame_tables b c ca B Tb Kb)as(Tc & Kc).
exists en,ca,c,v,e,f,z,last,o.
split;[exists x,ev,rec,sender,sp,fp,m,fin;exact(conj Exit Facts)|].
split;[exact Loc|].
split.
{ intros k0 Mem;rewrite(f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals en).
exact(creation_writer_keys a b guestFn_destroy_storage ret (proj1(path_mapped _ _ _ _ Me Del)) (or_introl eq_refl) Done k0 Mem). }
refine(conj Reach(conj(reached_trans _ _ _ _ _ _ Dispatch(proj1 Mark))(conj(path_mapped _ _ _ _ Me(proj1 Mark))
(conj Tc(conj Kc(conj _(conj _(conj _(conj Mark(conj E(conj Inc(conj F(conj Guard(conj Flow Rest)))))))))))))).
- refine(transfer_trans en a c _ _ _ _ _ _ (transfer_trans a b c _ _ _ _ _ Step _)).
+ exact(transfer_data en a _ _ _ _ _ (f_equal memory_globals A)(f_equal memaddrs A)(f_equal be A)).
+ exact(transfer_data b c _ _ _ _ _ (f_equal memory_globals B)(f_equal memaddrs B)(f_equal be B)).
- intros q H;rewrite(f_equal memory B:memory c=memory b),High by exact H;now rewrite(f_equal memory A:memory a=memory en).
- intros q H;rewrite(f_equal memory B:memory c=memory b),Msg by exact H;now rewrite(f_equal memory A:memory a=memory en).
Qed.
End Entry.
End Qz2448.

Module Qz2449.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qz8c3 Qzd65 Qz1c6 Qz229a Qz182f Qz242f Qz1839 Qzd4 Qz3 Qz1 Qz18 Qz54 Qz55 Qz1659 Qzeff Qz670 Qz12ab Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz8f Qz4f.
Open Scope N_scope.

Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem resident_mark_created {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
created_key s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
R t /\preserves_reservations s t bs tx msg fence first /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a) /\forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(returning_sequence created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply return_zero_state in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h & row & Hp & Cell & Live).
change(heap_ptr_at s hp)in Ptr.
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
assert(Val:table_address stored=table_address row)
by(pose proof(proj2 Slot)as Stored;change(gas_cell s tx 56=Word(table_address stored))in Stored;
change(gas_cell s tx 56=Word(table_address row))in Cell;congruence).
rewrite Val in Slot.
destruct(returning_mark_read s mid 56 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Ce:gas_cell en tx 56=Word(table_address row))
by(change(gas_cell(state_frame en)tx 56=Word(table_address row));rewrite Entry;exact Cell).
pose proof(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry)Ready)as LiveE.
pose proof(truncate_row_data s en hp row (f_equal(@memory 64 F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(created_key_row en bs tx msg fence first addr created_row hp row
(created_key_keep s en bs tx msg fence first addr (preserve_reservations_frame s en _ _ _ _ _ Entry) Safe)
Member eq_refl Ce Pe (proj1 RowE))as Query.
destruct(resident_nonread_set en fin bs pl rows n bo arr tx log builder msg fence first
hp created_row row addr (n2w 1)value LiveE Member ltac:(discriminate)Ce RowE Pe Align Hi
Query Me T K V Body)as(Last & Frame).
split.
- exact(indexed_transfer_tables_same_data fin (empty_locals mid) bs pl rows n bo arr tx log builder msg fence first
(f_equal(@memory_globals F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)Last).
- split.
+ intros X RX.
pose proof(preserve_reservations_frame s en bs tx msg fence first Entry X RX)as RE.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations en bs tx msg fence first base X (proj1 LiveE) RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:resident_tx_key en (table_address row) addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(resident_tx_tables en fin bs tx msg fence first created_row (table_address row) addr (n2w 1)value
O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(Post & _).
exact(preserve_reservations_frame fin (empty_locals mid) bs tx msg fence first Exit X
(runtime_table_restriction fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
+ split.
{ intros a High;change(memory(state_frame mid)a=memory(state_frame s)a).
rewrite Exit,<-Entry;exact(reusable_set_high en fin hp row addr (n2w 1)value (proj1 RowE) Pe Hi Me T K V Body a High). }
intros a Own.
assert(CellIn:contained_word fence (w2n first-w2n fence)a)by(unfold contained_word in *;lia).
change(memory(state_frame mid)a=memory(state_frame s)a).
rewrite Exit,<-Entry.
exact(Frame fence (w2n first-w2n fence)a (or_intror(conj eq_refl eq_refl))CellIn).
Qed.
End Qz2449.

Module Qz244a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2429 Qz2376 Qz229a Qz2437 Qz243e Qz242a Qz242b Qz243f Qz2447 Qz182f Qz1f39 Qz225b Qz8b7 Qz3 Qz1a9 Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qz54 Qz55 Qze3 Qz5 Qz670 Qz12ab Qz1e.
Import Qz2449 Qz2448 Qz1.
Import Qz242e Qz1c23.
Import Qz242c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Theorem creation_nonce_entry input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca e f z last o,
creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\creation_locals en z /\creation_keys en e /\
reached(creation_body second)h(function_body guestFn_start_child)en /\
reached frame_dispatch_call d (function_body guestFn_increment_nonce)e /\
mapped e /\Tables e /\Key e ca /\preserves_reservations en e bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory e a=memory en a) /\
(forall a,contained_word msg 176 a ->memory e a=memory en a) /\
has_word e(strlit "addr")ca /\(exists ret,evaluate(function_body guestFn_increment_nonce,e)=(Some(panSem.Return ret),f)) /\
state_frame z=state_frame f /\reached(function_body guestFn_start_child)en create_guard z /\
create_flow o /\evaluate(create_guard,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(creation_mark_entry s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r
D Site Path Eq Layout SK Before After M Loss)
as(en & ca & c & v & e & f & z & last & o & Init & Loc & Keys & Reach & _ & Mc & Tc & Kc & Step & High & Msg &
(_ & Addr & ret & Mark) & E & (Visit & Arg & Run) & F & Guard & Flow & Tail).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca ret Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & Words).
pose proof(created_key_keep c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(creation_frame_tables bs pl rows n bo arr tx log buf msg fence first v e ca E Tv Kv)as(Te & Ke).
pose proof(reached_trans _ _ _ _ _ _ Reach Visit)as ToNonce.
exists en,ca,e,f,z,last,o.
split;[exact Init|split;[exact Loc|]].
split.
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals v),<-(Keys k0 Mem).
exact(creation_writer_keys c v guestFn_mark_account_created ret (proj1 Mc) (or_intror(or_introl eq_refl)) Mark k0 Mem). }
refine(conj Reach(conj(reached_trans _ _ _ _ _ _ Path ToNonce)(conj(path_mapped _ _ _ _ M ToNonce)
(conj Te(conj Ke(conj _(conj _(conj _(conj Arg(conj Run(conj F(conj Guard(conj Flow Tail))))))))))))).
- intros X R;exact(preserve_reservations_frame v e _ _ _ _ _ E X(Keep X(proj1(proj2 Step X R)))).
- intros q H;rewrite(f_equal memory E:memory e=memory v),Hi,High;[reflexivity|exact H|exact H].
- intros q H;rewrite(f_equal memory E:memory e=memory v),Words,Msg;assumption || reflexivity.
Qed.
End Entry.
End Qz244a.

Module Qz244b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2429 Qz2376 Qz229a Qz2431 Qz2436 Qz2437 Qz2448 Qz242a Qz244a Qz242b Qz182f Qz1f39 Qzd54 Qz8b7 Qz3 Qz44f Qz1a9 Qz1aad Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qze3 Qz5 Qz670 Qz12ab Qz1e.
Import Qz242e Qz1c23.
Import Qz242c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).


Theorem creation_guard_tables input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o,
creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\creation_locals en z /\creation_keys en z /\
(forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory en a) /\
reached(creation_body second)h(function_body guestFn_start_child)en /\
Tables z /\Key z ca /\preserves_reservations en z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory en a) /\
reached(function_body guestFn_start_child)en create_guard z /\
create_flow o /\evaluate(create_guard,z)=(o,last).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(creation_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r
D Site Route Eq Layout SK Before After M Loss)
as(entry & ca & e & f & z & last & o & Init & Loc & Keys & Reach & At & Me & Te & Ke & Pass & High & Msg & Arg & (ret & Run) & F & Guard & Flow & Tail).
pose proof(reached_return_time _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(creation_commit_entry input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D (reached_trans _ _ _ _ _ _ Site At) U P Me Te Arg Ke Floor Run (N.le_trans _ _ _ Time Bound))
as(en & fin & v & Visit & Addr & (R & Ix & Order & Links) & Kc & Own & Message & Scratch & Body & End).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(heap & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj1 journal_globals_fixed)) in J.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj2 journal_globals_fixed)) in Cap.
destruct(creation_commit en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit) R Ix Order Links SK K Before After J Cap Addr Kc Body)
as(New & Idx & Fields & All & Keep & Hi & Words).
pose proof(eq_trans F End)as Final.
destruct(creation_frame_tables bs pl rows n bo arr tx log buf msg fence first fin z ca Final
(conj New(conj Idx(conj Fields All))) (created_key_keep en fin _ _ _ _ _ _ Keep Kc))as(Tz & Kz).
exists entry,ca,z,last,o.
split;[exact Init|split;[exact Loc|]].
assert(Sp:forall sp,FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp)).
{ intros sp H;rewrite Keys;[exact H|cbn[frame_keys List.map List.In];auto 8]. }
split.
{ destruct Init as(x & ev & rec & sender & sp & fp & m & fin0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gl & _).
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(apply Sp;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(creation_writer_keys en fin guestFn_modify_state_commit v (proj1(path_mapped _ _ _ _ Me Visit))
(or_intror(or_intror eq_refl)) Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
{ intros sp H q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch sp (Sp sp H))q Low Above);exact(High q Low). }
refine(conj Reach(conj Tz(conj Kz(conj _(conj _(conj Guard(conj Flow Tail))))))).
- intros X H;exact(preserve_reservations_frame fin z _ _ _ _ _ Final X(Keep X(Own X(Pass X H)))).
- intros a In;rewrite(f_equal memory Final:memory z=memory fin),Words,Message,Msg;assumption || reflexivity.
Qed.
End Entry.
End Qz244b.

Module Qz244c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2429 Qz2376 Qz229a Qz242d Qz242e Qz244b Qz242c Qz2448 Qz242b Qz182f Qz1f39 Qz8b7 Qzd4 Qz2c5 Qz1 Qz44f Qz1a9 Qz4a Qz1c23 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qzf5e Qz81 Qz54 Qze3 Qz5 Qz670 Qz12ab Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).


Theorem creation_opening input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o m,
creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
creation_locals en z /\creation_keys en z /\has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
has_word z(strlit "contract_address")ca /\scalar_locals z(strlit "csnap"::resume_args) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\gas_cell z m 32=panSem.Word ca /\
reached frame_dispatch_call d create_guard z /\
Tables z /\Key z ca /\preserves_reservations en z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory en a) /\
state_frame t=state_frame last /\
((exists x,r=o /\o=Some(Exception(strlit "EvmErr")x) /\state_frame last=state_frame z) \/
(exists v depth w,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\gas_cell z m 128=panSem.Word depth /\w2n depth<=1024 /\
reached frame_dispatch_call d open_target z /\evaluate(open_target,z)=(o,last))).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(creation_guard_tables s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & Init & Loc & Keys & Hi & At & T & K & Keep & Words & Guard & Flow & Run).
pose proof Init as(x & ev & rec & sender & sp & fp & m & fin & Back & Out & Result & _ & _ & _ & _ & Cm & Kind & Ca &
_ & _ & _ & _ & Scalars & Low & Start & Room & _ & Gl & _ & Target & _).
assert(Ptr:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(High:forall a,w2n m<=w2n a ->memory z a=memory en a)by(intros;apply(Hi m Ptr);lia).
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Route At) Guard)as G.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Guard)as Mz.
pose proof Loc as(Snap & Names).
exists en,ca,z,last,o,m.
split;[exact Init|split;[exact Loc|split;[exact Keys|]]].
split;[unfold has_word;rewrite Names by auto;exact Cm|].
split;[unfold has_word;rewrite Names by auto;exact Kind|].
split;[unfold has_word;rewrite Names by (right;right;cbn[resume_args List.map List.In];auto 8);exact Ca|].
split.
{ intros key [<-|In];[exact Snap|].
destruct(Scalars key In)as(w & H);exists w;unfold has_word;rewrite Names by auto;exact H. }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
pose proof(w2n_lt sp)as Bound.
split;[lia|split;[lia|split;[exact High|]]].
split.
{ unfold gas_cell;rewrite High;[exact Target|rewrite frame_slot_offset by lia;lia]. }
refine(conj G(conj T(conj K(conj Keep(conj Words _))))).
split;[exact(eq_trans Out Back)|].
destruct(creation_depth en z last m o (proj1 Mz) Loc Cm Flow Run)as[Bad|(v & dep & Ret & Cell & Depth & Next & Tail)].
- destruct Bad as(x0 & Err & Same).
destruct Result as[(v & w & V & _)|(ex & _ & R)];[rewrite Err in V;discriminate|].
left;exists x0;auto.
- destruct Result as[(rv & w & _ & R)|(ex & X & _)];[|rewrite Ret in X;discriminate].
right;exists v,dep,w;split;[exact R|];exact(conj Ret(conj Cell(conj Depth(conj(reached_trans _ _ _ _ _ _ G Next)Tail)))).
Qed.
End Entry.
End Qz244c.

Module Qz244d.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qza1 Qzf3 Qze75 Qz2c5 Qz3 Qz1 Qz7 Qzf5e Qz81 Qz54 Qz5.
Open Scope N_scope.


Local Opaque evaluate guest_table guestAst.

Theorem creation_open_call {F} root(start caller endcall:state 64 F) m rv:
code caller=guest_table ->has_word caller(strlit "cm")m ->has_word caller(strlit "kind")(n2w 2) ->
reached root start open_target caller ->
evaluate(open_target,caller)=(Some(panSem.Return rv),endcall) ->
exists en opened frame ready,reached root start(function_body guestFn_frame_open)en /\
has_word en(strlit "msg")m /\has_word en(strlit "kind")(n2w 2) /\state_frame en=state_frame caller /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start after_open ready /\state_frame ready=state_frame opened /\locals ready=locals caller /\
evaluate(after_open,ready)=(Some(panSem.Return rv),endcall).
Proof.
intros Cc Cm K At Run.
change(evaluate(Seq(discard "frame_open" open_arguments)after_open,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" open_arguments)after_open)caller)in At.
destruct(call_then_return _ _ _ _ _ _ Run)as(vs & p & ls & sh & value & opened & Args & Look & Call & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn [discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:Qz81.entry_call caller(strlit "frame_open")open_arguments p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn [open_arguments extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Cc,frame_open_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in * end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in * end.
exists entry,opened,value,ready.
exact(conj Reach0(conj eq_refl(conj eq_refl(conj eq_refl(conj Call
(conj(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))(conj eq_refl(conj eq_refl Rest)))))))).
Qed.
End Qz244d.

Module Qz244e.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qzd4 Qz2c5 Qz3 Qz1 Qz18 Qz81 Qz55 Qze86 Qz5.
Open Scope N_scope.

(* resume_record_frame with the saved marks at +48/+56 and the untouched link cells. *)
Theorem creation_resume_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:reach_closed R fs_ok)(s t:state 64 F) rec ret:
R after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,R(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "out_start")m ->gas_cell entry rec 72=panSem.Word m) /\
(forall m,has_word s(strlit "out_size")m ->gas_cell entry rec 80=panSem.Word m) /\
(forall m,has_word s(strlit "contract_address")m ->gas_cell entry rec 88=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 \/k=40 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map) as C;unfold after_open in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
unfold resume_setup in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
assert (Fn:FLOOKUP guest_table (strlit "state_snapshot")=Some([],(panLang.Return (Var Global (strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct (_ && _)%bool eqn:Good in E;[|discriminate E];destruct (clock s=?0) eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E.
cbn [globals set_locals dec_clock set_clock] in E.
destruct (FLOOKUP (globals s) (strlit "journal_n")) as [v|] eqn:J in E;try discriminate E.
destruct (size_of_sh_with_ctxt _ _ <=? 32) eqn:Bound in E;try discriminate E.
destruct (bool_decide (shape_of v=One) && bool_decide (shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as [OneV _];apply bool_decide_spec in OneV;destruct v as [[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context [evaluate (fill_resume _,?st)]=>set (u:=st) in E end.
destruct (evaluate(fill_resume resume_fields,u)) as [result last] eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key) resume_fields ->off<104 /\ exists x,has_word u key x).
{
intros off key In;cbn [resume_fields List.In] in In.
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;split;try (vm_compute;reflexivity).
all:try solve [exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,has_word _ ?k _ =>destruct (Keys k ltac:(cbn [resume_args List.map List.In];intuition)) as (x & X);exists x end;
unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume resume_fields)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate]
|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with (body:=panLang.Return (Var Global (strlit "journal_n"))) (rt:=One).
+ exists [];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn [evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl resume_fields u last rec ret Here Map Rec Ks Tail)
as(entry & final & out & At & Me & Ge & Fields & Upper & Body & End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|split;[|split;[|exact(conj Upper(conj Body End))]]]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 72 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 80 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 88 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->|[->| ->]]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))|exact(Fields 40 ltac:(lia))].
Qed.
Theorem creation_resume_marks {F} root (start s t:state 64 F) rec ret:
reached root start after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "out_start")m ->gas_cell entry rec 72=panSem.Word m) /\
(forall m,has_word s(strlit "out_size")m ->gas_cell entry rec 80=panSem.Word m) /\
(forall m,has_word s(strlit "contract_address")m ->gas_cell entry rec 88=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 \/k=40 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof. exact(creation_resume_marks_R(reached root start)(reached_closed root start fs_ok)s t rec ret). Qed.
End Qz244e.

Module Qz244f.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qz244d Qz244e Qzd4 Qz2c5 Qz3 Qz2b5 Qz1 Qzf2 Qz18 Qz610 Qzf5e Qz81 Qz54 Qz55 Qze86 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem creation_start_site {F} root(start z t:state 64 F) m ca ev rec sp ret:
mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")(n2w 2) ->
scalar_locals z(strlit "csnap"::resume_args) ->
has_word z(strlit "child_mark")sp ->has_word z(strlit "out_start")(n2w 0) ->
has_word z(strlit "out_size")(n2w 0) ->has_word z(strlit "contract_address")ca ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
reached root start open_target z ->evaluate(open_target,z)=(Some(panSem.Return ret),t) ->
exists en opened child cr entry final out,
reached root start(function_body guestFn_frame_open)en /\state_frame en=state_frame z /\
has_word en(strlit "msg")m /\has_word en(strlit "kind")(n2w 2) /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals opened /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child /\frame_link entry cr ev rec(n2w 2)m /\
gas_cell entry cr 48=panSem.Word sp /\gas_cell entry cr 72=panSem.Word(n2w 0) /\
gas_cell entry cr 80=panSem.Word(n2w 0) /\gas_cell entry cr 88=panSem.Word ca /\
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final.
Proof.
intros M Cm Kind Sc Mark Off Sz Ca Ev Cur Reach Run.
destruct(creation_open_call root start z t m ret (proj1 M) Cm Kind Reach Run)
as(en & opened & frame & ready & Path & Msg & Tag & E & Open & After & B & L & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(frame_open_saved_link en opened ev rec(n2w 2)m frame (proj1 Me) Ee Ce Tag Msg Open)
as(child & cr & -> & Act & C & (Parent & Prev & K & Ptr)).
destruct(frame_open_record_cells en opened ev(n2w 2)m _ Me Ee (ex_intro _ rec Ce) Tag Msg Open)
as(c & r & [= <-] & _ & Cr & Gap & _).
rewrite C in Cr;injection Cr as <-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite B;exact(mapped_preserved _ _ _ _ Open Me)).
assert(Sr:scalar_locals ready(strlit "csnap"::resume_args))by(unfold scalar_locals,has_word;rewrite L;exact Sc).
destruct(creation_resume_marks root start ready t cr ret After Mr ltac:(rewrite G;exact C) Sr Rest)
as(entry & final & out & Site & Mp & Ge & Sp & O & S & A & Links & Other & Call & End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
split.
{ unfold frame_link.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->gas_cell entry cr j=gas_cell opened cr j).
{ intros j J;rewrite(Links j J);unfold gas_cell;now rewrite W. }
pose proof(Cells 0 (or_introl eq_refl))as Z;unfold gas_cell in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto. }
refine(conj(Sp sp _)(conj(O _ _)(conj(S _ _)(conj(A ca _)(conj _(conj Call End)))))).
- unfold has_word;now rewrite L.
- unfold has_word;now rewrite L.
- unfold has_word;now rewrite L.
- unfold has_word;now rewrite L.
- intros a H;rewrite(Other a H);now rewrite W.
Qed.
End Qz244f.

Module Qz2450.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz2373 Qz229a Qz236e Qz3 Qz17c Qz2b5 Qz4a Qz12a0 Qz18 Qz170f Qz1828 Qz5 Qz12ab Qz159 Qzddd Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).





Lemma creation_entry_tables (pre opened entry:S) child bs pl rows n bo arr tx log builder msg fence first ca:
mapped pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
evaluate(function_body guestFn_frame_open,pre)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->
(forall a,w2n a<scratchStart ->memory entry a=memory pre a) ->
indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first ->
created_key pre bs tx msg fence first ca ->
switch_heap pre entry bs tx msg fence first /\
indexed_transfer_tables entry bs pl rows n bo arr tx log builder msg fence first /\
created_key entry bs tx msg fence first ca /\
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals pre)(strlit "journal").
Proof.
intros M D B Open G Low (R & Ix & Fld & Links) Key.
pose proof R as(hp & old & fresh & warm & Ptr & Al & Lim & _ & _ & _ & Size & High & Bs & _).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[C Check].
rewrite G,(run_keeps_key key _ C (function_body guestFn_frame_open,pre) (proj1 M) Check _ _ Open);reflexivity. }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a)by(intros;apply Low;lia).
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold heap_ptr_at;rewrite (K _ (or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _ (or_intror(or_introl eq_refl))).
- exact(K _ (or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(indexed_table_heap_frame pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(runtime_tables_heap_frame pre entry _ _ _ _ _ _ Rt D B K L)|split].
+ intros i I;apply L;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+ destruct Tables as(_ & _ & _ & Post);split;apply Post;cbn[Qz8c5.tx_rows List.In];tauto.
- split;[exact Tables|split].
+ refine(created_key_keep pre entry _ _ _ _ _ _ _ Key).
intros owns Rt;exact(runtime_tables_heap_frame pre entry _ _ _ _ _ _ Rt D B K L).
+ assert(Check:call_global_check (strlit "journal")(preserves_key (strlit "journal") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite G,(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check pre opened _ (proj1 M) Open);reflexivity.
Qed.
End Qz2450.

Module Qz2451.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz23 Qz1004 Qz5d5 Qz5f7 Qzf5e Qz81 Qz8b8 Qze3 Qz5 Qz1e Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.


Lemma creation_open_arenas input ctxt s0 k lower root d z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start root d ->reached root d open_target z ->
lower<=clock(snd(evaluate(root,d))) ->guest_arenas z.
Proof.
intros D start U P R Site Time.
pose proof(reached_return_time _ _ _ _ Site)as End.
destruct(evaluate(open_target,z))as[o last]eqn:Run;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct open_tables as(T1 & T2 & T3 & _).
refine(paired_source_arena open_call start z open_target lower T1 T2 eq_refl eq_refl T3
_ _ _ (declaration_base guestAst _ s0 D) U P eq_refl (reached_trans _ _ _ _ _ _ R Site) _).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
- lia.
Qed.
End Qz2451.

Module Qz2452.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qzd4 Qz3 Qz1 Qzd7b Qzf2 Qz4a Qz2c2 Qzde Qz18 Qzdbc Qz2c4 Qze91 Qze86 Qz49e Qze43 Qz5 Qz159 Qz63.
Import Qz60f Qz1b62 Qz172f Qz172e Qz4eb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Lemma creation_open_geometry (s opened entry:S) m ca ev rec child cr:
mapped s ->guest_arenas s ->empty_word s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->w2n m<=w2n ev ->gas_cell s m 32=panSem.Word ca ->
has_word s(strlit "msg")m ->has_word s(strlit "kind")(n2w 2) ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) ->
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\
gas_cell entry child 112=panSem.Word m /\gas_cell entry m 32=panSem.Word ca /\
(forall a,w2n m<=w2n a ->memory entry a=memory s a) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a) /\
(forall hp,heap_ptr_at s hp ->heap_ptr_at entry hp) /\
scratch_order(w2n cr)(globals entry) /\fresh_logs_above entry child (cr+n2w 103)%w.
Proof.
intros M (hp & fp & sp & (Hp & Fp & Sp) & Ord) Em Fr Ev Prev Ptr Room Before Target Msg Kind Open G C Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & Floor & Low & _).
assert(P:arena_pointers s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:continuation_word s)by(exists rec;exact Prev).
pose proof(returned_frame_open_length s opened ev m fp m _ _ M Ev Msg Fp Ptr Low (or_intror(N.le_refl _)) Room (load_cell_word s m 120) Open)as CodeRoom.
destruct(frame_open_separation s opened ev fp m _ (proj1 M) Ev Fp Ptr Floor Low Before Fr Open)as(c & [= <-] & Child & _).
pose proof(open_preserves_arenas s opened _ M (ex_intro _ hp(ex_intro _ fp(ex_intro _ m(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(load_cell_word s m 120)CodeRoom Open Post)
as(cc & rc & [= <-] & _ & Cur & Bottom & Gap & _).
rewrite G,Cur in C;injection C as <-.
destruct(frame_open_disjoint_memory s opened ev(n2w 2)m fp m _ _ _ _ M Ev Cont Kind Msg Fp Ptr Low
(or_intror(N.le_refl _))Room(load_cell_word s m 120)CodeRoom(load_cell_word s m 40)(load_cell_word s m 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Cell & _).
destruct(opening_heap_frame s opened ev (n2w 2) m hp fp m _ M Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ev Cont Kind Msg Open)as(Ho & Heap & _).
assert(Above:forall a,w2n child<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i & I & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(High:forall a,w2n m<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite Above by lia;exact(Preserve Em a A). }
refine(conj Child(conj Bottom(conj Gap(conj Cut(conj _(conj _(conj High(conj _ _)))))))).
- unfold gas_cell;rewrite Above;[exact Cell|rewrite frame_slot_offset by lia;lia].
- unfold gas_cell;rewrite High;[exact Target|rewrite frame_slot_offset by lia;lia].
- intros a A;rewrite Keep;[exact(Heap a A)|intros(i & I & ->);rewrite frame_slot_offset in A by lia;lia].
- split.
2:{ split.
- destruct(frame_open_operand_stack s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low
(or_intror(N.le_refl _))Room(load_cell_word s m 120)CodeRoom Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite G;exists fp0,sp0;auto.
- destruct(opened_child_handle_layout s opened ev(n2w 2)m fp m(ValWord child) M Ev Cont Kind Msg Fp Ptr
Floor Low ltac:(destruct Ord as(_ & _ & _ & _ & Ceiling & _);exact Ceiling) Open)
as(ch & cr0 & [= <-] & _ & C0 & _ & _ & Fresh).
rewrite Cur in C0;injection C0 as <-.
apply(fresh_log_fields_memory_frame opened entry child _ Child Fresh).
intros cell Later;apply Keep;intros(i & I & ->);rewrite !frame_slot_offset in Later by lia;lia. }
intros q H;unfold heap_ptr_at in *;rewrite Hp in H;injection H as <-;rewrite G;exact Ho.
Qed.
End Qz2452.

Module Qz2453.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qz1c5b Qz2255 Qz225e Qz182f Qz3 Qz1 Qz44f Qz12a0 Qz1ebf Qz186f Qz5d5 Qz81 Qz55 Qze3 Qz5 Qz670 Qz12ab Qz1e Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem separated_creation_account input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot getter s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
Tables s ->has_word s(strlit "addr")ca ->separated_block_account_key bs ca ->
w2n sponge_frontier<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\preserves_reservations s t bs tx msg fence first /\
forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
pose proof(getter_relocation input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first ca
D Site U P Call Time Floor Addr Key I)as Rel.
enough(Tables t /\forall a,contained_word msg 176 a ->memory t a=memory s a)as(H & W).
{ exact(conj H(conj(fun X V=>proj1(Rel X V))W)). }
set(R:=fun u:S=>Tables u /\
forall a,contained_word msg 176 a ->memory u a=memory s a).
refine(returning_account_frame_k input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I(fun _ _=>eq_refl)) _ _ _ _ Call).
- intros u w Frame (L & Msg).
split;[exact(indexed_transfer_tables_same_data u w bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].

intros q In;rewrite(f_equal memory Frame:memory w=memory u);exact(Msg q In).
- intros u (((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next ((Live & Indexes & Ord & Links) & Msg) F.
split;[exact(indexed_table_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)|].

intros a In;rewrite <-Msg by exact In.
destruct Live as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Fits & Top & _).
destruct F as[Before _ _ _ _ _ _ _ Keep].
unfold heap_ptr_at in Ptr,Before;rewrite Before in Ptr;injection Ptr as <-.
apply Keep;unfold contained_word in In;lia.
- intros en last rv At Fr Ad (L & Msg) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(indexed_optional_key_message input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia) L Floor (Ad ca Addr) Key Opt)as(New & Words).
split;[exact New|].
intros a In;rewrite Words by exact In;exact(Msg a In).
Qed.
End Qz2453.

Module Qz2454.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qz2262 Qz229a Qz2431 Qz2254 Qz182f Qz3 Qz1eb6 Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qz670 Qz12ab Qz8f2 Qz6ac Qz1e69 Qz1eb8.
Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Import Parameters.

Theorem creation_transfer_commit {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_account_commit_key tx sender \/created_key z bs tx msg fence first sender) ->
(separated_account_commit_key tx recipient \/created_key z bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\ preserves_reservations z t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory z a) /\ forall a,contained_word msg 176 a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout & Indexes & Floor & Links).
pose proof(transfer_table_bindings_at_reached en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_account_commit_key tx key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_commit_reads_its_address en z sender recipient (proj1 Map) Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key & Addr & [Sep|Own]).
- destruct(commit_with_message z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)
as(New & NewIndexes & NewFloor & NewLinks & High & Message).
pose proof(covered_account_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
split;[intros owns Rt;exact(proj1(proj2 Step owns Rt))|exact(conj High Message)].
- destruct(creation_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)
as(New & NewIndexes & NewFloor & NewLinks & Keep & High & Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))(conj Keep(conj High Message))).
Qed.
End Qz2454.

Module Qz2455.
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
Import Qz8c3 Qz1c6 Qz3 Qz1 Qz18 Qz185e Qze1c Qz2ac Qz81 Qzf19 Qz54 Qz679 Qz203d Qze3 Qze97 Qz5 Qzf79 Qz6a5 Qz1288 Qz12be.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Local Definition optional_tail_h:=after_account_mark(function_body guestFn_get_account_optional).
Theorem resident_optional_watched {F} root(start en result:state 64 F) target rv addr bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start(function_body guestFn_get_account_optional)en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->table_resident_key_at en tx 8 20 target ->
has_word en(strlit "addr")target ->scratchStart<=w2n addr ->returning_witness_read_cell root start addr ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->
memory result addr=memory en addr.
Proof.
intros Ms Visit R Phase Key Floor Witness Run.
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail_h en result rv eq_refl Run)as(after & Mark & Tail).
destruct(returning_transaction_mark_keeps_resident_key en after bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 target (or_introl eq_refl) ltac:(cbn;lia) M R Phase Key Mark)as(Ra & Next).
pose proof(transaction_read_mark_high en after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark addr Floor)as H1.
pose proof(transaction_read_mark_layout en after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")setter_layout_keys)by(unfold setter_layout_keys;cbn[List.map List.In];tauto).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call en after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Key).
assert(AtTail:reached(function_body guestFn_get_account_optional)en optional_tail_h after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(optional_mark_branches _ _ after result target rv AtTail (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- rewrite <-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(returning_transaction_mark_keeps_resident_key m z bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 target (or_introl eq_refl) ltac:(cbn;lia) M2 Rm
(table_resident_key_frame after m tx 8 20 target Fm Next) K2 Write)as(Rz & _).
pose proof(transaction_read_mark_high m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write addr Floor)as H2.
pose proof(transaction_read_mark_layout m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write)as G2.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(returning_block_lookup_high root start z last target v addr bs pl rows n bo arr tx log builder msg fence first
Ms (Qze3.reached_trans _ _ _ _ _ _ Visit Where) Rz K3 Floor Witness Read)as Hb.
rewrite <-H1;change(memory(state_frame result)addr=memory(state_frame after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qz2455.

Module Qz2456.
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
Import Qz1c5b Qz2ef Qz229a Qz2455 Qz3 Qz1 Qz1ec5 Qz1ebf Qz18 Qz186f Qz185e Qze7 Qze1 Qze3e Qz81 Qz906 Qz203d Qz5 Qz12ab Qzab5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem creation_getter_watched input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall key,separated_block_account_key bs key \/created_key s bs tx msg fence first key ->
has_word s(strlit "addr")key ->scratchStart<=w2n addr ->
returning_witness_read_cell (function_body guestFn_get_account) s addr ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros D start Root M Tbl key Range Ka Floor Witness Run.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Cs.
destruct(reached_optional_return_high input ctxt s0 k s t ret D Root Run)as(args & ls & result & z & A & L & Get & HighK).
pose proof Run as Run1;rewrite get_account_shape in Run1.
assert(R0:reached(function_body guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If empty_sender_test empty_sender_call panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-get_account_shape;exact(reached_root _ _)).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs & b & ls1 & rt & v & mid & last & A1 & L1 & Visit & Get1 & _ & _ & _).
rewrite A in A1;injection A1 as <-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0 & -> & Lm & _).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
assert(Key:has_word en(strlit "addr")key)by(unfold has_word,en;cbn[set_locals locals];exact Lm).
pose proof(indexed_transfer_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tbl)as Ren.
rewrite(HighK addr Floor).
destruct Range as[Sep|Own].
- exact(returning_optional_account_high _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first
M Visit (proj1 Ren) (indexed_account_phase en _ _ _ _ _ _ _ _ _ _ _ _ key Ren Sep) Key Floor Witness Get).
- destruct(created_key_reads s bs tx msg fence first key Own (proj1(proj2 Tbl)))as(Tx & _).
exact(resident_optional_watched _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first
M Visit (proj1 Ren) (table_resident_key_frame s en tx 8 20 key eq_refl Tx) Key Floor Witness Get).
Qed.
End Qz2456.

Module Qz2457.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz229a Qz2434 Qz2453 Qz2454 Qz220e Qz182f Qz3 Qz1eb6 Qz1 Qz150a Qz1386 Qz44f Qz23 Qz12a0 Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz1ec6 Qz2ac Qz5d5 Qz123e Qze1 Qz81 Qze3 Qz5 Qz670 Qz12ab Qz1e Qz8f2 Qz6ac Qzddd Qz173 Qz1ec3.
Import Qz2456 Qz185e.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Theorem creation_move input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start move en ->R en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/created_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
R fin /\preserves_reservations en fin bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->returning_witness_read_cell move en a ->memory fin a=memory en a) /\
forall a,contained_word msg 176 a ->memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\preserves_reservations en x bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->returning_witness_read_cell move en a ->memory x a=memory en a) /\
forall a,contained_word msg 176 a ->memory x a=memory en a).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
apply(returning_transfer_observed en fin P value M (conj Live(conj(fun _ V=>V)(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Own & Hi & Word);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ split;[intros X V;exact(proj1(relocation_data x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
split;[intros a H W;rewrite(f_equal fst Same:memory y=memory x);exact(Hi a H W)|].
intros a Cell;rewrite(f_equal fst Same:memory y=memory x);exact(Word a Cell).
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Floor & Links) & Own & Hi & Word) Frame Upper _ _;split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ split;[intros X V;exact(proj1(relocation_heap x y bs tx msg fence first hp top Frame X(Own X V)))|].
split;[intros a H W;rewrite(Upper a H);exact(Hi a H W)|].
intros a Cell;destruct Tables as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & End & Limit & _).
pose proof(heap_fold x hp h (table_heap_before _ _ _ _ Frame) Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame a);[exact(Word a Cell)|unfold contained_word in Cell;lia].
- intros site args Here x body ls rt r y At (Tables & Own & Hi & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:preserves_reservations en z bs tx msg fence first).
{ intros X V;exact(preserve_reservations_frame x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_block_account_key bs key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\preserves_reservations z y bs tx msg fence first /\
forall a,contained_word msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(separated_creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New & Keep & Words).
split;[exact New|split;[exact(preserve_reservations_trans en z y _ _ _ _ _ Oz Keep)|]].
split.
{ intros a H W.
assert(Wz:returning_witness_read_cell account z a).
{ intros w u val Path Read;exact(W w u val(reached_trans _ _ _ _ _ _ Seen Path) Read). }
refine(eq_trans _ (Hi a H W)).
change(memory y a=memory z a).
pose proof(creation_getter_watched input ctxt initial k z y v a bs pl rows n bo arr tx log builder msg fence first
D Visit (path_mapped _ _ _ _ M Seen) Tz)as Watched.
exact(Watched key Safe Addr H Wz Run). }
intros a Cell;exact(eq_trans(Words a Cell)(Word a Cell)).
- intros u last rv Seen (Ready & Own & Hi & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ Own K)]. }
destruct(creation_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Keep & Upper & Words).
split;[exact New|split;[exact(preserve_reservations_trans en u last _ _ _ _ _ Own Keep)|]].
split;[intros a H W;exact(eq_trans(Upper a H)(Hi a H W))|].
intros a Cell;exact(eq_trans(Words a Cell)(Word a Cell)).
Qed.
End Qz2457.

Module Qz2458.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e51 Qz1f3e Qz2373 Qz229a Qz2457 Qz1f3f Qz182f Qz225b Qz10d5 Qzd54 Qzd4 Qz3 Qz17c Qz450 Qz150a Qz4a Qzde Qze50 Qz32a Qz8b1 Qz23 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz473 Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz3d2 Qz8eb Qz123e Qz3dc Qz1ec8 Qze1 Qz31e Qz1d56 Qz81 Qze3 Qz5 Qz670 Qz12ab Qz1e Qz8f2 Qz6ac Qz8c5.
Import Qz185e.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem creation_transfer_switch input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/created_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder anchor fence first /\
switch_heap en t bs tx anchor fence first /\
(forall a,scratchStart<=w2n a ->returning_witness_read_cell move (set_locals ls(dec_clock s)) a ->memory t a=memory s a).
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f3e.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(buf & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.Qz1f3f.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(prologue_transfer_addresses en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(scalar_frame_access en ev 112 Me Fr ltac:(lia) eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(quiet_call_finishes_as_return s t (strlit "move_ether") args move ls rt outcome (proj1 Ms)
ltac:(vm_compute;reflexivity) Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(indexed_transfer_tables_same_data en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit) Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(transfer_data en m block tx anchor fence first Same Dom (reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,separated_block_account_key block key \/created_key en block tx anchor fence first key ->
separated_block_account_key block key \/created_key m block tx anchor fence first key).
{ intros key [K|K];[now left|right;exact(created_key_keep en m _ _ _ _ _ _ Preserve K)]. }
destruct(creation_move input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient (Lift _ SR)
(Lift _ RR) Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0))as(Tables & Keep & High & Words).
split;[exact Tables|split;[|exact High]].
split;[exact(preserve_reservations_trans en m t _ _ _ _ _ Preserve Keep)|].
split.
- intros i I.
assert(Cell:contained_word anchor 176 (anchor+n2w i)%w).
{ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia. }
unfold gas_cell;rewrite <-(f_equal fst Same:memory m=memory en).
exact(Words _ Cell).
- destruct Tables as(_ & _ & _ & Fields).
split;apply Fields;cbn[Qz8c5.tx_rows List.In];tauto.
Qed.
End Qz2458.

Module Qz2459.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz2373 Qz229a Qz2458 Qz23ec Qz23e6 Qz23e9 Qz23e8 Qz182f Qz8b7 Qzd4 Qz3 Qz60f Qz1218 Qz150a Qz172e Qz4a Qzde Qz8b1 Qz23 Qz1ebf Qz3de Qz18 Qz186f Qz2ac Qz5d5 Qz1ec9 Qze1 Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).




Lemma creation_child_heap input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(function_body guestFn_frame_start)entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
separated_block_account_key bs sender ->created_key entry bs tx msg fence first recipient ->
Ready final.
Proof.
intros D start U P R Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(paid_start_post pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(created_key_keep entry p _ _ _ _ _ _ (preserve_reservations_frame entry p _ _ _ _ _ E) C)as Key.
pose proof(creation_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (or_introl A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
refine(paid_prologue_writers pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ Seed Body Flow Cut _
(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1218.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qz2459.

Module Qz245a.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz229a Qz2458 Qz23e0 Qz182f Qzd4 Qz3 Qz17c Qz60f Qz1218 Qz2ec Qz150a Qz188b Qz188f Qz172e Qz4a Qzde Qz8b1 Qz23 Qz197b Qz1ebf Qz3de Qz473 Qz18 Qz186f Qz197a Qz2ac Qz5d5 Qz616 Qz1973 Qz3dc Qz1ec9 Qze1 Qz81 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz1c71 Qz8b3 Qz18ac Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Even if a precompile has run and marked the new frame done, the
   suspended frames and the links of the active record are observable. *)
Lemma creation_start_links input ctxt s0 k lower (s t:S) child cr msg out
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
unpaired_releases_from Qz1e.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1e.entry_call (set_clock k s0) lower ->
lower<=clock t ->
reached Qz1e.entry_call (set_clock k s0)(function_body guestFn_frame_start)s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell s child 112=panSem.Word msg ->scratch_order(w2n cr)(globals s) ->
fresh_logs_above s child (cr+n2w 103)%w ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
gas_cell s msg 16=panSem.Word sender ->gas_cell s msg 32=panSem.Word recipient ->
separated_block_account_key bs sender ->created_key s bs tx anchor fence first recipient ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return out),t) ->
active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
(forall a,observed_link child cr a ->memory t a=memory s a) /\
(forall i,i=72 \/i=80 ->gas_cell t cr i=gas_cell s cr i) /\
gas_cell t child 112=gas_cell s child 112.
Proof.
intros D U P Time R Ev Cur Fr Lo Gap Ptr Order Fresh Tables Journal From To Sep Key Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D R (or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Protect:forall a,w2n cr<=w2n a ->(w2n a<=w2n cr+103 \/w2n child<=w2n a) ->
precompile_observed_cell_lh child a ->
forall en z r,reached(function_body guestFn_frame_start)s prologue en ->
state_frame en=state_frame s ->evaluate(prologue,en)=(r,z) ->finish_or_error r ->
memory z a=memory en a).
{ intros a Low Band Obs en z r Rp Frame Body Flow.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=reached_trans _ _ _ _ _ _ R Rp).
assert(Ce:code en=guest_table)by exact(path_code _ _ (proj1 M) _ _ Rp).
assert(Even:active_child en child)by(change(active_child(state_frame en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite frame_slot_offset by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z r child (cr+n2w 103)%w a lower D
Site Even Fr _ ltac:(lia) ltac:(lia) Above ltac:(lia) Body Flow ltac:(lia) _ _).
- change(fresh_logs_above(state_frame en)child (cr+n2w 103)%w);rewrite Frame;exact Fresh.
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
assert(G:globals en=globals s)by exact(f_equal globals Frame).
assert(W:forall b i,gas_cell en b i=gas_cell s b i)by(intros;unfold gas_cell;now rewrite(f_equal memory Frame:memory en=memory s)).
pose proof(indexed_transfer_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Frame)(f_equal memaddrs Frame)(f_equal be Frame)Tables)as Te.
pose proof(created_key_keep s en _ _ _ _ _ _ (preserve_reservations_frame s en _ _ _ _ _ Frame) Key)as Ke.
destruct(creation_transfer_switch input ctxt s0 k lower en r z child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient
D U P Site Body ltac:(lia) Even Fr (eq_trans(W _ _)Ptr) Te ltac:(rewrite G;exact Journal)
(eq_trans(W _ _)From) (eq_trans(W _ _)To) (or_introl Sep) (or_intror Ke) site x args b ls rt At Call Entry o y Eval Good)as(_ & _ & Keep).
assert(Hi:w2n cr<=w2n w)by(destruct Later as[->|H];lia).
refine(Keep w ltac:(lia) _).
intros u v rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Call Entry)as Path.
pose proof(path_code _ _ Ce _ _ At)as Cx.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1218.entry_body x _ _ _ _ _ Cx Entry);reflexivity).
rewrite B in Path.
pose proof(reached_trans _ _ _ _ _ _ Path Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k en u v rv w lower D U P
(N.le_trans _ _ _ ltac:(exact(N.le_trans _ _ _ Time T)) (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Site Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=guest_table)by exact(path_code _ _ Ce _ _ AtY).
assert(Target:b=precompile_dispatch)by(rewrite(Qz1218.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(initialized_dispatch_keeps_observed_cell_lh input ctxt s0 k site y args ls rt child a o v D
(Qze3.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(modexp_division_frame a Above)Eval Good). }
assert(Watch:forall a,observed_link child cr a ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
assert(B:w2n cr<=w2n a /\ (w2n a<=w2n cr+103 \/w2n child<=w2n a)).
{ destruct(proj1 A)as[(i & I & ->)|Hi];[rewrite frame_slot_offset by lia|];lia. }
refine(startup_protected_cell s t child cr a out M Em Ev Cur Fr Gap _
(Protect a (proj1 B)(proj2 B)(or_introl(or_introl(observation_outside child cr a Gap (proj1 A))))) Run).
split;[|exact(proj2 A)];intros i I.
apply separated_live_slot;[exact(observation_outside child cr a Gap (proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(startup_active_child s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(startup_protected_cell s t child cr (cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply(f_equal (@w2n 64))in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia.
* intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ apply Protect;[rewrite frame_slot_offset by lia;lia|rewrite frame_slot_offset by lia;lia|].
left;left;left;rewrite frame_slot_offset by lia;lia.
- refine(proj2(startup_protected_cell s t child cr (child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
* intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ apply Protect;[rewrite frame_slot_offset by lia;lia|rewrite frame_slot_offset by lia;lia|].
right;exists 112;auto. }
refine(proj1(Watch (cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz245a.

Module Qz245b.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz236f Qz2353 Qz2352 Qzd4 Qz188f Qzf2 Qz4a Qzde Qz3d1 Qz8b1 Qz378 Qz1374 Qz6f5 Qz5 Qz3b9 Qz1349.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma creation_active (s entry t:S) ev rec tail root stack child cr m sp:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
frame_record ev ->w2n rec+104<=w2n ev ->log_between s ev rec ->
w2n sp<=w2n rec ->w2n cr+104<=w2n child ->
(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->
active_child t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->
frame_link entry cr ev rec(n2w 2)m ->
gas_cell entry cr 48=panSem.Word sp ->gas_cell entry cr 80=panSem.Word(n2w 0) ->
(forall a,observed_link child cr a ->memory t a=memory entry a) ->
(forall i,i=72 \/i=80 ->gas_cell t cr i=gas_cell entry cr i) ->
upper_switch s t ev rec /\current_chain t child cr ((ev,rec)::tail) /\
frame_link t cr ev rec(n2w 2)m /\
(gas_cell s ev 216=panSem.Word(n2w 0) ->holds(suspended_output ev cr)(memory t)).
Proof.
intros Chain Nest Fr Gap Log Cap Fit High Ev Cur (Parent & Prev & Tag & Msg) Mark Zero Seen Extra.
assert(Up:upper_switch s t ev rec).
{ apply(message_upper s t ev rec sp Fr Gap Cap Log);intros;apply High;assumption. }
assert(Watch:forall i,i<64 ->i<>32 ->gas_cell t cr i=gas_cell entry cr i).
{ intros i Small Diff;apply Seen.
split;[left;exists i;auto|].
intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt child);lia);lia. }
assert(Link:frame_link t cr ev rec(n2w 2)m).
{ pose proof(Watch 0 ltac:(lia) ltac:(lia))as Base;unfold gas_cell in Base;rewrite !(proj1 WORD_ADD_0)in Base.
unfold frame_link;rewrite Base,!Watch by lia;auto. }
split;[exact Up|split].
- refine(conj Ev(conj Cur _)).
refine(spill_child _ _ _ ev rec (n2w 2) m _ _ _ (upper_spill s t ev rec tail root stack Chain Nest Up)).
+ discriminate.
+ exact Link.
- split;[exact Link|].
intro Cleared.
split.
+ rewrite High;[exact Cleared|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split.
* rewrite <-(Watch 48 ltac:(lia) ltac:(lia))in Mark.
unfold load_table;unfold gas_cell in Mark;rewrite Mark;change(w2n sp<=w2n ev);lia.
* left;rewrite <-(Extra 80 (or_intror eq_refl))in Zero.
unfold load_table;unfold gas_cell in Zero;rewrite Zero;reflexivity.
Qed.
End Qz245b.

Module Qz245c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2373 Qz182f Qzd4 Qz4a Qze50 Qz81 Qz1828 Qz5 Qz670 Qz12ab Qz1c7.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The scratch allocation ends above the anchor message. The guard
   writes below scratch only through the reserved-table interface. *)
Lemma creation_guard_heap (a en z t:S) root site bs pl rows n bo arr tx log builder msg fence first m (fp sp:word 64):
reached root a site en ->
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first ->
globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory en q=memory a q) ->
preserves_reservations en z bs tx msg fence first ->
(forall q,contained_word msg 176 q ->memory z q=memory en q) ->
switch_heap z t bs tx msg fence first ->
switch_heap a t bs tx msg fence first.
Proof.
intros Path ((hp & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _) & _) Gl Low Outside Keep Words (Pres & Msg & Links).
change(w2n hp<=scratchStart)in Cap.
split.
- intros owns R;apply Pres,Keep.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ Path)
(reached_byte_order _ _ _ _ Path) _ _).
+ intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+ intros q Small;apply Outside;left;lia.
- split;[|exact Links].
intros i I;rewrite Msg by exact I;unfold gas_cell.
assert(Small:i<=160)by(cbn in I;lia).
assert(B:w2n(msg+n2w i)%w=w2n msg+i)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
rewrite Words by(unfold contained_word;lia);apply Outside;left;lia.
Qed.
End Qz245c.

Module Qz245d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz242e Qzd4 Qz1881 Qz188a Qz4a Qz2c2 Qzde Qz8b1 Qz6f5 Qz5.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma guarded_creation_stack (s en t:S) ev rec m fp:
frame_record ev ->w2n rec+104<=w2n ev ->
globals en=globals s |+ (strlit "scratch_ptr",ValWord m) ->
creation_keys en t ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n m ->w2n m<=w2n rec ->
(forall q,w2n rec<=w2n q ->memory t q=memory s q) ->
executing_stack_state s ev rec ->executing_stack_state t ev rec.
Proof.
intros(_ & Roof & _) Gap Gl Keys Mem Low Hi Keep ((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gev:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev"))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gcur:FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont"))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gemp:FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty"))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gsp:FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gfp:FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Mem|cbn;tauto]).
split;[|split].
- split;[unfold active_child;now rewrite Gev|split;[now rewrite Gcur|split;[unfold empty_word in *;now rewrite Gemp|]]].
destruct Stack as(base & h & cap & old & top & A & H & P & R & D & L & Fit & _ & F & Bot & _).
rewrite Mem in F;injection F as <-.
exists base,h,cap,fp,m;rewrite !Upper by lia.
repeat first [assumption|split|lia].
- destruct Bank as(base & cap & top & A & H & _ & _ & Fit).
exists base,cap,m;rewrite !Upper by lia;exact(conj A(conj H(conj Gsp(conj Hi Fit)))).
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold active_child in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold active_child;rewrite Gev,Gcur;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Small;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold load_table in *.
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !K by lia.
Qed.
End Qz245d.

Module Qz245e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2429 Qz2376 Qz229a Qz242d Qz242e Qz244b Qz242c Qz2448 Qz242b Qz182f Qz1f39 Qz8b7 Qzd4 Qz2c5 Qz1 Qz44f Qz1a9 Qz4a Qz1c23 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qzf5e Qz81 Qz54 Qze3 Qz5 Qz670 Qz12ab Qz1e.
Import Qz244c Qz244f Qz3 Qz23 Qzf2 Qze86 Qz188a Qz55.
Import Qz2450 Qz2451 Qz2452 Qz2373 Qzde Qz63 Qz2c2 Qz159 Qz1c7 Qze50.
Import Qz2459 Qz2437 Qz23e6 Qzd54 Qz8b8 Qz172e Qz60f Qz1ebf.
Import Qz245a Qz188f Qz8b1.
Import Qz245b Qz2353 Qz2352 Qz1cf9 Qz1374 Qz3d1 Qz378 Qz1349 Qz2421 Qz23e9.
Import Qz243a Qz2350 Qz245c.
Import Qz245d Qz8c5.
Import Qz22e0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).


Theorem creation_dispatch_start input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o m,
creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
creation_locals en z /\creation_keys en z /\has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
has_word z(strlit "contract_address")ca /\scalar_locals z(strlit "csnap"::resume_args) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\gas_cell z m 32=panSem.Word ca /\
reached frame_dispatch_call d create_guard z /\
Tables z /\Key z ca /\preserves_reservations en z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory en a) /\
state_frame t=state_frame last /\
((exists x,r=Some(Exception(strlit "EvmErr")x) /\state_frame t=state_frame z /\launcher_state bs tx msg fence first t) \/
(exists v depth w ev rec sp,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\
gas_cell z m 128=panSem.Word depth /\w2n depth<=1024 /\
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
has_word z(strlit "child_mark")sp /\
exists open_en opened child cr entry final out,
(paid_heap_at z bs pl rows n bo arr tx log builder msg fence first final /\
Key final ca /\paid_heap_at z bs pl rows n bo arr tx log builder msg fence first t /\Key t ca /\
(exists a,reached(creation_body second)h (nonce_tail false)a /\
executing_stack_state a ev rec /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
(forall q,w2n sp<=w2n q ->memory t q=memory a q) /\
launcher_state bs tx msg fence first a /\switch_heap a t bs tx msg fence first /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
upper_switch a t ev rec /\current_chain t child cr ((ev,rec)::tail) /\
frame_link t cr ev rec(n2w 2)m /\holds(suspended_output ev cr)(memory t) /\
saved_callers bs tx msg fence first t)) /\
active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
gas_cell t child 112=panSem.Word m /\gas_cell t m 32=panSem.Word ca /\
(forall a,observed_link child cr a ->memory t a=memory entry a) /\
(forall i,i=72 \/i=80 ->gas_cell t cr i=gas_cell entry cr i) /\
(forall a,w2n m<=w2n a ->memory t a=memory z a) /\
scratch_order(w2n cr)(globals entry) /\fresh_logs_above entry child (cr+n2w 103)%w) /\
(frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\
gas_cell entry child 112=panSem.Word m /\gas_cell entry m 32=panSem.Word ca /\
(forall a,w2n m<=w2n a ->memory entry a=memory z a) /\
(forall a,w2n a<scratchStart ->memory entry a=memory z a) /\
(forall hp,heap_ptr_at z hp ->heap_ptr_at entry hp) /\
switch_heap z entry bs tx msg fence first /\Tables entry /\Key entry ca /\
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals z)(strlit "journal")) /\
reached frame_dispatch_call d(function_body guestFn_frame_open)open_en /\state_frame open_en=state_frame z /\
has_word open_en(strlit "msg")m /\has_word open_en(strlit "kind")(n2w 2) /\
evaluate(function_body guestFn_frame_open,open_en)=(Some(panSem.Return(ValWord child)),opened) /\
reached frame_dispatch_call d(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals opened /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child /\frame_link entry cr ev rec(n2w 2)m /\
gas_cell entry cr 48=panSem.Word sp /\gas_cell entry cr 72=panSem.Word(n2w 0) /\
gas_cell entry cr 80=panSem.Word(n2w 0) /\gas_cell entry cr 88=panSem.Word ca /\
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final)).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(creation_opening s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & m & Init & Loc & Keys & Cm & Kind & Ca & Sc & Ptr & Low & Bound &
High & Target & Guard & Tbl & K & Keep & Words & Back & Cases).
exists en,ca,z,last,o,m.
refine(conj Init(conj Loc(conj Keys(conj Cm(conj Kind(conj Ca(conj Sc _))))))).
refine(conj Ptr(conj Low(conj Bound(conj High(conj Target(conj Guard _)))))).
refine(conj Tbl(conj K(conj Keep(conj Words(conj Back _))))).
destruct Cases as[(x & R & Err & Same)|(v & depth & w & R & Ret & Cell & Depth & Reach & Eval)].
- left;exists x;refine(conj(eq_trans R Err)(conj(eq_trans Back Same)_)).
refine(launcher_same bs tx msg fence first z t (eq_trans Back Same) _).
destruct Init as(a & ev & rec & sender & sp & fp & m0 & fin & _ & _ & _ & Earlier & ToEn & _ & _ &
Msg0 & _ & _ & _ & _ & _ & _ & _ & FpLow & Ord & Room & Parent & Gl &
_ & _ & _ & _ & Outside & Fr & Sep & Stack & Ta & _ & _ & _ & OldSp & FpAt & Resume & _).
assert(Ptr0:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m0))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
rewrite Keys in Ptr by(cbn[frame_keys List.map List.In];auto 8).
rewrite Ptr in Ptr0;injection Ptr0 as <-.
destruct(executing_scratch_ptr a ev rec Stack)as(top & TopPtr & _ & Cap).
rewrite OldSp in TopPtr;injection TopPtr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite High by lia;apply Outside;right;lia. }
refine(Resume z (guarded_creation_stack a en z ev rec m fp Fr Sep Gl Keys FpAt Ord ltac:(lia) Hi Stack) Hi _).
refine(creation_guard_heap a en z z _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp
ToEn Ta Gl FpLow Outside Keep Words _).
split;[intros owns T;exact T|split;[intros;reflexivity|]].
destruct Tbl as(_ & _ & _ & Fields);split;apply Fields;cbn[Qz8c5.tx_rows List.In];tauto.
- right.
pose proof Init as(a & ev & rec & sender & sp & fp & m0 & fin & _ & _ & _ & Earlier & ToEn & _ & _ &
_ & _ & _ & Mark & _ & Off & Size & _ & FpLow & _ & Room & Parent & Gl &
From & _ & _ & _ & Outside & Fr & Sep & Stack & Ta & Sender & _ & _ & OldSp & FpAt & Family).
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
destruct(executing_scratch_ptr a ev rec Stack)as(top & TopPtr & _ & Cap).
rewrite OldSp in TopPtr;injection TopPtr as <-.
assert(Ez:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev. }
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur. }
assert(Args:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I H;unfold has_word;rewrite(proj2 Loc)by auto;exact H. }
pose proof(Args (strlit "child_mark") _ ltac:(left;reflexivity) Mark)as Sp.
exists v,depth,w,ev,rec,sp.
refine(conj R(conj Ret(conj Cell(conj Depth(conj Ez(conj Cz(conj Sp _))))))).
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Top Site) Reach)as Mz.
rewrite Ret in Eval.
destruct(creation_start_site frame_dispatch_call d z last m ca ev rec sp v Mz Cm Kind Sc Sp
(Args (strlit "out_start") _ ltac:(cbn[resume_args List.map List.In];auto 8) Off)
(Args (strlit "out_size") _ ltac:(cbn[resume_args List.map List.In];auto 8) Size) Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Facts).
exists op,opened,child,cr,entry,final,out.
rewrite <-and_assoc;split.
2: rewrite(f_equal (@memory_globals _) Back:memory_globals t=memory_globals last);exact Facts.
destruct Facts as(Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ & Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Empty:empty_word z).
{ exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em. }
assert(Ident:m=m0).
{ rewrite Keys in Ptr by(cbn[frame_keys List.map List.In];auto 8).
rewrite Gl,FLOOKUP_UPDATE in Ptr;cbn in Ptr;injection Ptr as ->;reflexivity. }
subst m0.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact Target) Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(creation_frame_tables bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:switch_heap z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns (preserve_reservations_frame z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold gas_cell;now rewrite Me. }
split.
2:{ refine(conj Fc(conj Bottom(conj Gap(conj Cut(conj Link(conj To(conj Upper(conj Lower(conj Hp _))))))))).
exact(conj Sw(conj Te(conj Ke J))). }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Guard (proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper,High by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
pose proof(creation_child_heap z bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower entry final child cr m sender ca out
D U P (reached_trans _ _ _ _ _ _ Site At) Call TimeE
(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor)
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To Sender Ke)as Post.
destruct(creation_start_links input ctxt s0 k lower entry final child cr m out
bs pl rows n bo arr tx log builder msg fence first sender ca D U P TimeE
(reached_trans _ _ _ _ _ _ Site At) Act C Fc Bottom Gap Link Order Fresh Te Journal Sent To Sender Ke Call)
as(Active & Continuation & Watch & Extra & ChildMsg).
pose proof(eq_trans (f_equal (@memory_globals _) Back:memory_globals t=memory_globals last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(Above:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite frame_slot_offset in I by lia;lia. }
split;[exact Post|split;[exact(created_key_keep z final _ _ _ _ _ _ (proj1(proj2 Post)) K)|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
assert(Dt:memaddrs t=memaddrs final).
{ rewrite(f_equal memaddrs Back:memaddrs t=memaddrs last),Dl,Df,
(reached_domain _ _ _ _ At),(reached_domain _ _ _ _ Reach);reflexivity. }
assert(Bt:be t=be final).
{ rewrite(f_equal be Back:be t=be last),Bl,Bf,
(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Reach);reflexivity. }
pose proof(paid_heap_data z bs pl rows n bo arr tx log builder msg fence first final t Exit Dt Bt Post)as Pt.
split;[exact Pt|split;[exact(created_key_keep z t _ _ _ _ _ _ (proj1(proj2 Pt)) K)|]].
split.
{ assert(H:forall q,w2n sp<=w2n q ->memory t q=memory a q).
{ intros q I;rewrite Above,High by lia;apply Outside;right;exact I. }
exists a;refine(conj Earlier(conj Stack(conj Room(conj Cap(conj H _))))).
destruct Family as(_ & Launch & Log & Zero & tail & root & stack & Chain & Nest & Save).
split;[exact Launch|].
pose proof(creation_guard_heap a en z t _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp
ToEn Ta Gl FpLow Outside Keep Words (proj2 Pt))as GuardHeap.
split;[exact GuardHeap|].
exists tail,root,stack;split;[exact Chain|split;[exact Nest|]].
enough (Done:upper_switch a t ev rec /\current_chain t child cr ((ev,rec)::tail) /\
frame_link t cr ev rec(n2w 2)m /\
(gas_cell a ev 216=panSem.Word(n2w 0) ->holds(suspended_output ev cr)(memory t))).
{ destruct Done as(Up & Ch & Lk & Out);destruct GuardHeap as(Reserv & MsgKeep & _).
exact(conj Up(conj Ch(conj Lk(conj(Out Zero)(Save t child cr Ch Up Reserv MsgKeep (Out Zero)))))). }
refine(creation_active a entry t ev rec tail root stack child cr m sp Chain Nest Fr Sep Log Cap Gap H
_ _ Record SavedMark Output _ _).
- unfold active_child;rewrite(f_equal snd Exit:globals t=globals final);exact Active.
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- now rewrite Memory.
- unfold gas_cell;rewrite Memory;exact Extra. }
unfold active_child;rewrite(f_equal snd Exit:globals t=globals final).
split;[exact Active|split;[exact Continuation|]].
split;[unfold gas_cell;rewrite Memory;exact(eq_trans ChildMsg Link)|].
split;[unfold gas_cell;rewrite Above;[exact Target|rewrite frame_slot_offset by lia;lia]|].
split;[now rewrite Memory|split;[unfold gas_cell;rewrite Memory;exact Extra|]].
exact(conj Above(conj Order Fresh)).
Qed.
End Entry.
End Qz245e.

Module Qz245f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2373 Qz2429 Qz2376 Qz229a Qz245e Qz23cb Qz2350 Qz2421 Qz1f39 Qz2352 Qz8b7 Qzd4 Qz3 Qz44f Qzf2 Qz1a9 Qz4a Qz1b3 Qz3d1 Qz23 Qz378 Qz1ebf Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qze3 Qz5 Qz12ab Qz1e Qz1349.
Import Qz22e0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).


(* The first failure of the separated target invariant requires a real
   child. Its address remains readable through the owned heap region. *)
Definition created_switch (h t:S) second (r:option(result 64)):Prop:=
exists v a ev rec tail root stack child cr m ca,
r=Some(panSem.Return v) /\
reached(creation_body second)h (nonce_tail false)a /\
launcher_state bs tx msg fence first a /\
current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
upper_switch a t ev rec /\switch_heap a t bs tx msg fence first /\
current_chain t child cr ((ev,rec)::tail) /\
frame_link t cr ev rec(n2w 2)m /\holds(suspended_output ev cr)(memory t) /\
gas_cell t child 112=panSem.Word m /\gas_cell t m 32=panSem.Word ca /\
w2n child+280<=w2n(m+n2w 32)%w /\
Tables t /\Key t ca /\~separated_block_account_key bs ca /\saved_callers bs tx msg fence first t.

Theorem creation_success input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
~launcher_state bs tx msg fence first t ->mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
created_switch h t second r.
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After Lost M Loss.
destruct(creation_dispatch_start s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & m & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound &
_ & _ & _ & _ & _ & _ & _ & _ & [(ex & _ & _ & L)|
(v & depth & w & ev & rec & sp & R & _ & _ & _ & _ & _ & _ &
open_en & opened & child & cr & entry & final & out &
(_ & _ & (Tb & _) & K &
(a & Earlier & _ & _ & _ & _ & Launch & Heap & tail & root & stack & Chain & Nest & Up & Ch & Link & Output & Saved) &
_ & _ & Child & Target & _) & (_ & _ & _ & Room & _) & _)]).
- contradiction.
- exists w,a,ev,rec,tail,root,stack,child,cr,m,ca.
refine(conj R(conj Earlier(conj Launch(conj Chain(conj Nest(conj Up(conj Heap(conj Ch _)))))))).
refine(conj Link(conj Output(conj Child(conj Target(conj _ (conj Tb(conj K _))))))).
+ rewrite frame_slot_offset by lia;lia.
+ exact(conj(created_key_in_heap t bs tx msg fence first ca K) Saved).
Qed.

Definition created_residual op (h t:S) r:Prop:=
after_residual s bs pl rows n bo arr tx log buf address msg fence first lo op h t r /\
((op=240 /\created_switch h t false r) \/ (op=245 /\created_switch h t true r)).

Theorem successful_handler input ctxt s0 k sys lower kb y:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
launch_handler s y (after_residual s bs pl rows n bo arr tx log buf address msg fence first lo) ->
launch_handler s y created_residual.
Proof.
intros D start main Sys Iter U P Time Floor Layout SK Before After
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & Case & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj Case _) End))))))))).
destruct Case as(_ & Lost & Cases).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as Clock.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Path)as Mh.
destruct Cases as[(Op & Loss)|(Op & Loss)];rewrite Op in Path.
- left;exact(conj Op(creation_success input ctxt s0 k _ kb h t false r lower D At Path U P ltac:(lia) Floor eq_refl Layout SK Before After Lost Mh Loss)).
- right;exact(conj Op(creation_success input ctxt s0 k _ kb h t true r lower D At Path U P ltac:(lia) Floor eq_refl Layout SK Before After Lost Mh Loss)).
Qed.
End Entry.
End Qz245f.

Module Qz2460.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qz1b6d Qz21bc Qz2370 Qz2373 Qz2376 Qz229a Qz245f Qz2421 Qz182f Qz2352 Qz1f4d Qzd4 Qz1893 Qz188f Qz3d1 Qz8b1 Qz1374 Qz1b65 Qz81 Qz54 Qz234c Qz3b9 Qz3ca.
Import Qz233a.
Open Scope N_scope.
Local Opaque evaluate.

Lemma payment_key_frame {F}(s t:state 64 F)bs tx msg fence first:
state_frame t=state_frame s ->payment_key_stack bs tx msg fence first s ->payment_key_stack bs tx msg fence first t.
Proof.
intros Frame Keep ev rec tail (A & B & Ch) p r I Tag pm Field.
pose proof(f_equal (@memory _ _)Frame:memory t=memory s)as Mem.
rewrite(f_equal (@globals _ _)Frame:globals t=globals s)in A,B.
pose proof(spill_chain_memory t s _ _ _ (eq_sym Mem) Ch)as Sp.
unfold gas_cell in Tag,Field;rewrite Mem in Tag,Field.
destruct(Keep ev rec tail(conj A(conj B Sp))p r I Tag pm Field)as(key & Cell & Gap & Held).
exists key;split;[unfold gas_cell;now rewrite Mem|].
exact(conj Gap(created_key_keep s t bs tx msg fence first key
(preserve_reservations_frame s t bs tx msg fence first Frame) Held)).
Qed.

Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs tx msg fence first:word 64).
Local Abbreviation Keys:=(payment_key_stack bs tx msg fence first).










Lemma payment_key_return (start s t:S) child top parent prev tail:
banked_buffer_head start s ->current_chain s child top ((parent,prev)::tail) ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
observed_equal s t parent prev ->preserves_regions s t bs tx msg fence first ->
Keys s ->Keys t.
Proof.
intros (ev & r & fs & root & stack & Ex & N & Spill & _) Chain.
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.

intros Act Cur Obs Pass Old.
refine(payment_key_pop bs tx msg fence first s t child top parent prev tail root stack0 Chain Sub _ Obs Pass Old).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest & L);injection L as <- <- <-.
exact(transport_spill_links s t parent prev _ _ More (proj1(nested_link_cells _ _ _ _ _ Sub)) Obs).
Qed.



End Switch.
End Qz2460.

Module Qz2461.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1f3e Qz1f4e Qz1f4d Qz1898 Qz1b3 Qz1b4 Qz127b Qzf46 Qzf Qz1da Qz2e5 Qz5d5 Qz10 Qz1ff6 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz234c Qz1dc1 Qz5 Qz1fc7 Qz1e Qzc.
Import Qz234d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Carry both facts only while this invocation stays above the cut.
   No banked_prefixes assumption about the entire execution is needed. *)
Definition payment_key_steps {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Definition payment_companion_steps {F}(start head:state 64 F) cut bs tx msg fence first (Live I:state 64 F->Prop) :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->I x ->I y.
End Qz2461.

Module Qz2462.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1957 Qz1ff8 Qz1ffb BBPc Qz1f4d Qz450 Qz189e Qz1899 Qz188a Qz1b3 Qz1b4 Qz1b0 Qz23 Qz189a Qzf46 Qzf Qz18 Qz1da Qz1374 Qz15b0 Qz2ac Qz1b65 Qz5d5 Qz5f7 Qz10 Qz15af Qz1afe Qz81 Qz2461 Qz234c Qz2460 Qze3 Qz5 Qz1e Qzc Qz1ffe Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem payment_bank_keys {F}(start s t:state 64 F)bs tx msg fence first hp j:
mapped s ->banked_buffer_head start s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->
payment_key_stack bs tx msg fence first s ->
payment_key_stack bs tx msg fence first t \/unplaced_iteration s t j.
Proof.
intros M (ev & rec & tail & root & stack & Live & Nest & Spill & _) H Max Run W Old.
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(pc & u & b & k & Pc & Fetch & Call & Grade & End & Cost)].
{ right;now left. }
destruct(extended_bank_byte(w2n b))eqn:Cb;[left|right;right;exists pc,b;auto].
set(en:=frame_call_state(before_selection s)pc)in *.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
pose proof(executing_stack_data s en ev rec eq_refl Live)as Entry.
destruct(extended_bank_byte_frame en u ev rec hp (w2n b) Cb Fetch M Fr Low Gap H Max Entry Call)as(Next & Obs).
destruct(priced_dispatch_footprint en u ev rec hp b (or_introl(bank_priced b Cb)) Fetch M Fr Low Gap (proj1 Entry) H Max Call)
as(_ & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Be & _).
pose proof(proj1 Next)as(Et & Ct & _).
pose proof(proj1 Entry)as(E & C & _).
refine(payment_key_frame u t bs tx msg fence first End _).
refine(payment_key_local bs tx msg fence first en u ev rec tail root stack
(conj E(conj C(spill_chain_memory s en ev rec _ eq_refl Spill))) Nest Et Ct Obs _
(payment_key_frame s en bs tx msg fence first eq_refl Old)).
intros owns R;exists owns;split;[|auto].
pose proof R as(h & os & fs & ws & Ptr & Al & _).
assert(He:heap_ptr_at en hp)by exact H.
unfold heap_ptr_at in Ptr,He;rewrite He in Ptr;injection Ptr as <-.
refine(reserved_tables_across_older_frame en u bs tx msg fence first hp hp owns R H _ Al
(conj(N.le_refl _)Max) _ _ D Be Keep).
- unfold heap_ptr_at;rewrite Keys;[exact He|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.

Definition payment_unplaced_steps {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
unplaced_iteration(dec_clock x)y j ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Theorem payment_placed_sound input ctxt s0 k lower head bs tx msg fence first Inv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
payment_unplaced_steps start head lower bs tx msg fence first Inv ->
payment_key_steps start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(classic(unplaced_iteration(dec_clock x)y j))as[Rest|Placed].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
split.
- refine(bb_dispatch_step5 input ctxt s0 k lower head x y j D U P At Past On Run Cut Bank W _ _).
+ intros pc u op a Pc Site Body End Fetch _ Miss Live.
assert(Check:extended_bank_byte(w2n op)=true).
{ destruct(extended_bank_byte _)eqn:E;[reflexivity|exfalso;apply Placed;right;exists pc,op;auto]. }
assert(Ex:w2n op=231 \/w2n op=232).
{ apply(extended_split op Check);intros[Test|Range];apply Miss;[left;left;exact Test|right;exact Range]. }
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
* exact(extended_swap_keeps_buffer false a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
* exact(extended_swap_keeps_buffer true a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
+ intros [[[Cases _] _] _];exfalso;apply Placed.
destruct Cases as[[Cl|[Cases _]] _];[now left|].
destruct Cases as[Done|(pc & b & Pc & Fetch & Bad & _)];[now left|right;exists pc,b;auto].
- pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia))
as(hp & fp & sp & (H & _) & _ & Max & _).
destruct(payment_bank_keys start(dec_clock x)y bs tx msg fence first hp j
(path_mapped _ _ _ _ M Visit)(bb_tick start x Bank) H Max Run W
(payment_key_frame x(dec_clock x)bs tx msg fence first eq_refl Keys))as[End|Fail].
+ exact End.
+ contradiction.
Qed.
End Qz2462.

Module Qz2463.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1af9 Qz2000 BBPc Qz2083 Qz1f4d Qz12d5 Qz1afc Qz189e Qz1899 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8b1 Qz127b Qz23 Qz189a Qz1ffc Qz1ae9 Qzf46 Qzf Qz18 Qz1da Qz1374 Qz46f Qz2e5 Qz2ac Qz1b65 Qz5d5 Qz10 Qz15af Qz1afe Qz81 Qz2462 Qz234c Qz2460 Qz1be6 Qze3 Qz5 Qz1e Qzc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Lemma payment_small_dispatch input ctxt s0 k a u ev rec (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
w2n op=86 \/w2n op=87 \/w2n op=53 ->
mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
placed_frame_buffer a ev ->evaluate(frame_dispatch_call,a)=(None,u) ->
bank_words a u ev rec /\placed_frame_buffer u ev.
Proof.
intros D start Site Fetch Byte M Fr Gap Live Buf Run.
assert(Entry:active_buffered_frame a)by(exists ev,rec;exact(conj Fr(conj Gap(conj(proj1 Live)Buf)))).
assert(Both:bank_words a u ev rec /\active_buffered_frame u).
{ pose proof Fetch as F0;unfold w2w in Fetch.
destruct Byte as[Eq|[Eq|Eq]];rewrite Eq in Fetch.
- exact(conj(jump_frame_banks false a u ev rec Fetch M Fr Gap Live Run)
(jump_keeps_buffer false a u M Fetch Run Entry)).
- exact(conj(jump_frame_banks true a u ev rec Fetch M Fr Gap Live Run)
(jump_keeps_buffer true a u M Fetch Run Entry)).
- exact(conj(calldata_frame_bank input ctxt s0 k a u ev rec D Site Fetch M Fr Gap Live Run)
(arithmetic_family_keeps_buffer input ctxt s0 k a u op D Site F0 ltac:(rewrite Eq;right;now left) M Run Entry)). }
destruct Both as(B & p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold active_child in Act,A;rewrite Act in A;injection A as <-;exact(conj B Out).
Qed.

Definition payment_after_calldata {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
after_calldata_cases(dec_clock x)y j ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Theorem payment_small_steps input ctxt s0 k lower head bs tx msg fence first Inv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
payment_after_calldata start head lower bs tx msg fence first Inv ->
payment_unplaced_steps start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.

intros Bad.
destruct(classic(after_calldata_cases(dec_clock x)y j))as[Rest|Small].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(NC:~cleanup_step(dec_clock x)y j)by(intro H;apply Small;now left).
destruct Bad as[C|(pc & b & Pc & Fetch & Check)];[contradiction|].
assert(Byte:w2n b=86 \/w2n b=87 \/w2n b=53).
{ destruct(classic(w2n b=86 \/w2n b=87 \/w2n b=53))as[Yes|N];[exact Yes|exfalso];apply Small;right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
split.
- refine(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(payment_small_dispatch input ctxt s0 k _ u ev rec b D Site Fetch Byte Ma Fr Gap Live Buf Call).
- pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(Qz2e5.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(iteration_launch_results_pc _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q & u & Q & Site & Call & ->)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(payment_small_dispatch input ctxt s0 k a u ev rec b D Site Fetch Byte Ma Fr Gap Entry Buf Call)
as((End & Obs) & _).
pose proof(proj1 End)as(Et & Ct & _);pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u (leave_dispatch(dec_clock x)u pc) bs tx msg fence first eq_refl _).
refine(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest Et Ct Obs _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
assert(Pr:priced_stack_at a b).
{ left;right;right;right;destruct Byte as[J|[J|J]];[right;left;exists false|right;left;exists true|left];exact J. }
intros owns R;exists owns;split;[|auto].
exact(proj1(placed_runtime a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr
(executing_stack_floor a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End Qz2463.

Module Qz2464.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2000 Qz1af5 Qz1af8 Qz1b72 Qz21bc Qz2083 Qz2090 Qz1f4d Qz1afc Qz189e Qz1899 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz8b1 Qz23 Qz189a Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2ac Qz1b65 Qz5d5 Qz10 Qz1afa Qz81 Qz54 Qz2463 Qz234c Qz2460 Qze3 Qz5 Qz1e Qzc Qz1b70.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Definition payment_read_byte (b:word 8):=read_arithmetic b \/w2n b=64 \/w2n b=92.

Lemma payment_arithmetic_step input ctxt s0 k lower head x y j pc (b:word 8)
bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
payment_read_byte b ->
(forall a u,state_frame a=state_frame x ->reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
preserves_regions a u bs tx msg fence first) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar Pass.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Member:List.In(w2n b)buffer_or_arithmetic_bytes).
{ destruct Ar as[[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]]|[->| ->]];unfold buffer_or_arithmetic_bytes;cbn[List.In];tauto. }
assert(Watch:forall u ev rec,let a:=frame_call_state(before_selection(dec_clock x))pc in
reached Qz1e.entry_call start frame_dispatch_call a ->mapped a ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->evaluate(frame_dispatch_call,a)=(None,u) ->bank_words a u ev rec).
{ intros u ev rec a Caller M0 Fr Gap L Call.
destruct Member as[B|[B|Arith]].
- change(eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch;rewrite <-B in Fetch.
exact(tload_frame_bank input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- change(eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch;rewrite <-B in Fetch.
exact(calldata_frame_bank input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- assert(C:priced_arithmetic_byte(w2w b)=true)by(exact(proj1(forallb_forall _ _) arithmetic_bank_bytes (w2n b) Arith)).
exact(arithmetic_frame_banks input ctxt s0 k _ u ev rec (w2w b) D Caller C Fetch M0 Fr Gap L Call). }
split.
- refine(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
pose proof(Watch u ev rec Site Ma Fr Gap Live Call)as B.
split;[exact B|].
destruct(arithmetic_family_keeps_buffer input ctxt s0 k _ u b D Site Fetch
Member Ma Call
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 Live)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold active_child in Act,A;rewrite Act in A;injection A as <-;exact Out.
- pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(Qz2e5.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(q & u & byte & cost & Q & _ & Call & _ & End & _)];[contradiction|].
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Live)as Entry.
pose proof(executing_stack_floor a ev rec Entry)as Small.
destruct(Watch u ev rec Site Mi Fr Gap Entry Call)
as((Et & More) & Obs).
pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u y bs tx msg fence first End _).
refine(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest (proj1 Et)(proj1(proj2 Et)) Obs _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
exact(Pass a u eq_refl Site Fetch Call).
Qed.

Import HostMemory.
Definition payment_after_arithmetic {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j \/exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
extended_bank_byte(w2n b)=false /\w2n b<>86 /\w2n b<>87 /\w2n b<>53 /\~payment_read_byte b) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Theorem payment_arithmetic_steps input ctxt s0 k lower head bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
(forall x a u (b:word 8),Live x ->payment_read_byte b ->state_frame a=state_frame x ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
preserves_regions a u bs tx msg fence first) ->
payment_after_arithmetic start head lower bs tx msg fence first Live ->
payment_after_calldata start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Pass Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(cleanup_step(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & Bad & J & Ji & Data)];[contradiction|].
destruct(classic(payment_read_byte b))as[Ar|Not].
- exact(payment_arithmetic_step input ctxt s0 k lower head x y j pc b bs tx msg fence first
D U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar (fun a u=>Pass x a u b Lx Ar)).
- apply Other;right;exists pc,b;tauto.
Qed.
End Qz2464.

Module Qz2465.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b6f BBCopy Qz2083 Qz20c4 Qz182f Qz1f4d Qz2009 Qz450 Qz189e Qz1899 Qz188a Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz8b1 Qz127b Qz23 Qz189a Qz200b Qz2065 Qzf46 Qzf Qz18 Qz200a Qz1da Qz1bb2 Qz1b0f Qz1b1b Qz1374 Qz2e5 Qz2007 Qz2ac Qz1b65 Qz5d5 Qz5f7 Qz10 Qz1afa Qz81 Qz2464 Qz234c Qz2460 Qze3 Qzf0d Qz5 Qz1e Qzc Qz1bb6 Qz159 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Lemma payment_memory_bank input ctxt s0 k a u v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
read_memory_code a v ->eval a frame_opcode_fetch=Some(ValWord(n2w v)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->mapped a ->guest_arenas a ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words a u ev rec /\placed_frame_buffer u ev.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap.
pose proof(executing_stack_floor a ev rec L)as Lo.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy & Ready)|[->|[(rev & ->)|(Store & Check)]]]].
- exact(keccak_dispatch_banks input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap Lo L Buf Arena
(keccak_ready_at_dispatch start a M (declaration_base guestAst _ s0 D) Site) Body).
- destruct(copy_cells a ev Buf Arena(Ready ev E))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Copy as[->|[->|[->| ->]]].
+ exact(copy_dispatch_banks input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(copy_dispatch_banks input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(rdc_dispatch_banks input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(mcopy_dispatch_banks input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap Lo L Buf Arena Lc Gc Gc2 Alc Rfc Body).
- pose proof(mload_dispatch_bank a u ev rec Fetch Ma Fr Gap L Buf Arena Body)as B.
split;[exact B|].
destruct(mload_keeps_buffer a u Ma Arena Fetch Body
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold active_child in Act,A;rewrite Act in A;injection A as <-;exact Out.
- exact(output_dispatch_banks input ctxt s0 k a u rev ev rec D Site Fetch Ma Fr Gap L Buf Arena Body).
- destruct(checked_store_fields a ev rec Fr(proj1 L)Buf(Check ev E))as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Store as[->| ->].
+ exact(store_op_dispatch_bank_in_range true a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas (or_introl Cap) Align Roof Body).
+ exact(store_op_dispatch_bank_in_range false a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas (or_introl Cap) Align Roof Body).
Qed.

Lemma payment_memory_step input ctxt s0 k lower head x y j pc (b:word 8)
bs tx msg fence first (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
read_memory_code (frame_call_state(before_selection(dec_clock x))pc)(w2n b) ->
w2n sponge_frontier<=w2n bs ->runtime_tables_owning x bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge R Prefix.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
split.
- refine(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(payment_memory_bank input ctxt s0 k _ u (w2n b) ev rec D M Site Test Fetch Call Ma Arena Live Buf Fr Gap).
- pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(Qz2e5.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(q & u & byte & cost & Q & _ & Call & _ & End & _)];[contradiction|].
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Live)as Entry.
pose proof(executing_stack_floor a ev rec Entry)as Small.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:guest_arenas a)by exact(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(proj1(payment_memory_bank input ctxt s0 k a u (w2n b) ev rec D M Site Test Fetch Call Mi Arena Entry Buf Fr Gap))
as((Et & More) & Obs).
pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u y bs tx msg fence first End _).
refine(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest (proj1 Et)(proj1(proj2 Et)) Obs _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
pose proof(preserve_reservations_frame x a bs tx msg fence first eq_refl owns R)as Ra.
pose proof Ra as(hp & old & fresh & warm & Hp & Al & Max & _).
destruct(memory_read_interval input ctxt s0 k a u (w2n b) ev rec hp D Site Test
(keccak_ready_at_dispatch start a M (declaration_base guestAst _ s0 D) Site) Mi Arena Entry Buf Fetch Fr Small Gap Hp Max Call)
as(_ & Ks & Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
intros extra T;exists extra;split;[|auto].
refine(arith_runtime a u bs tx msg fence first extra owns(w2n bs)T Ra Prefix (N.le_refl _) _ _ _ Dom Be _).
+ apply Ks;cbn;tauto.
+ apply Ks;cbn;tauto.
+ apply Ks;cbn;tauto.
+ intros h H addr Low Bound;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;apply Keep;lia.
Qed.

Import HostMemory.
Definition payment_after_memory {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j \/exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
extended_bank_byte(w2n b)=false /\w2n b<>86 /\w2n b<>87 /\w2n b<>53 /\~payment_read_byte b /\
~read_memory_code (frame_call_state(before_selection(dec_clock x))pc)(w2n b)) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Theorem payment_memory_steps input ctxt s0 k lower head bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop) (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
w2n sponge_frontier<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns) ->
payment_after_memory start head lower bs tx msg fence first Live ->
payment_after_arithmetic start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Sponge Prefix Tables Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(cleanup_step(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & Bad & J & Ji & Data & Ar)];[contradiction|].
destruct(classic(read_memory_code (frame_call_state(before_selection(dec_clock x))pc)(w2n b)))as[Test|Not].
- exact(payment_memory_step input ctxt s0 k lower head x y j pc b bs tx msg fence first owns
D U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge (Tables x Lx) Prefix).
- apply Other;right;exists pc,b;tauto.
Qed.
End Qz2465.

Module Qz2466.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1af9 Qze6b BBPc Qz2083 Qz20c4 Qz1cfd Qz2090 Qz1f4d Qz189e Qz1899 Qz188a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz8b1 Qz127b Qz23 Qz189a Qzf46 Qzf Qz18 Qz1da Qz1374 Qz46f Qz2e5 Qze6a Qz2ac Qz1b65 Qz5d5 Qz10 Qzf0a Qz15af Qz1afe Qz81 Qz234c Qz2460 Qz2465 Qze3 Qz5 Qz2002 Qz1fc5 Qz15ac Qz1e Qzc Qzf2e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Lemma payment_rejected {F}(a u:state 64 F) ev rec (b:word 8):
early_dispatch_exit a b \/short_stack_at a b ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->
mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
placed_frame_buffer a ev ->evaluate(frame_dispatch_call,a)=(None,u) ->
bank_words a u ev rec /\placed_frame_buffer u ev.
Proof.
intros [Early|Short] Fetch M Fr Gap L Buf Call.
- exact(conj(early_bank a u ev rec b Early Fetch M Fr Gap L Call)
(early_buffer a u ev rec b Early Fetch M Fr Gap L Buf Call)).
- pose proof Short as(other & Active & Test).
pose proof(proj1(proj1 L))as Ev;unfold active_child in Active,Ev;rewrite Ev in Active;injection Active as <-.
pose proof(short_operand_dispatch_bank a u ev rec b M Fr Gap L Test Fetch Call)as B.
split;[exact B|].
destruct(short_keeps_buffer a u b M Short Fetch Call
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold active_child in Act,A;rewrite Act in A;injection A as <-;exact Out.
Qed.

Lemma payment_unpriced_byte (b:word 8):
extended_bank_byte(w2n b)=false ->w2n b<>86 ->w2n b<>87 ->w2n b<>53 ->~priced_stack_opcode b.
Proof.
intros Bad J Ji Data.
unfold extended_bank_byte,swap_byte_check,placed_byte_check in Bad.
repeat rewrite orb_false_iff in Bad.
repeat rewrite N.eqb_neq in Bad.
destruct Bad as((Ex & Sw) & NotSwap & Push & Effect).
intros [C|[P|[S|[D|[([] & Jump)|([] & X)]]]]].
- change(opcode_effect_check stack_effect 3(w2w b)=false)in Effect;congruence.
- apply andb_false_iff in Push;destruct Push as[H|H];apply N.leb_gt in H;lia.
- apply andb_false_iff in NotSwap;destruct NotSwap as[H|H];apply N.leb_gt in H;lia.
- contradiction.
- exact(Ji Jump).
- exact(J Jump).
- exact(Sw X).
- exact(Ex X).
Qed.

Import HostMemory.
Definition payment_after_rejection {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j \/exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
let a:=frame_call_state(before_selection(dec_clock x))pc in
~priced_stack_at a b /\read_writer a(w2n b) /\~read_memory_code a(w2n b) /\
reached driver head frame_dispatch_call a /\
exists u,evaluate(frame_dispatch_call,a)=(None,u) /\y=leave_dispatch(dec_clock x)u pc) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
Theorem payment_rejected_steps input ctxt s0 k lower head bs tx msg fence first Inv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
payment_after_rejection start head lower bs tx msg fence first Inv ->
payment_after_memory start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.

intros Cases;specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(cleanup_step(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & Bad & J & Ji & Data & Ar & Read)];[contradiction|].
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(buffer_prefix_reached head x Past)as Visit.
destruct(Qz2e5.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Inside))as Mi.
destruct(iteration_launch_results_pc _ head(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q & u & Q & Site & Call & End)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
destruct(classic(early_dispatch_exit a b \/short_stack_at a b))as[Reject|OK].
2:{ assert(No:~priced_stack_at a b)by(intros [Price|R];[exact(payment_unpriced_byte b Bad J Ji Data Price)|contradiction]).
pose proof(pending_read_byte a b (fun H=>Ar(or_introl H)) (fun H=>Ar(or_intror(or_introl H)))
(fun H=>Ar(or_intror(or_intror H))) No)as K.
apply Other;right;exists pc,b.
exact(conj Pc(conj Fetch(conj No(conj(memory_partition a _ Read K)(conj Read(conj Site(ex_intro _ u(conj Call End)))))))). }
split.
- refine(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros v Here E Ma Arena ev rec Live Buf Fr Gap.
exact(payment_rejected a v ev rec b Reject Fetch Ma Fr Gap Live Buf E).
- subst y.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Site))as Ma.
destruct(payment_rejected a u ev rec b Reject Fetch Ma Fr Gap Entry Buf Call)
as((End & Obs) & _).
pose proof(proj1 End)as(Et & Ct & _);pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u (leave_dispatch(dec_clock x)u pc) bs tx msg fence first eq_refl _).
refine(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest Et Ct Obs _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
assert(Pr:priced_stack_at a b)by(now right).
intros owns R;exists owns;split;[|auto].
exact(proj1(placed_runtime a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr
(executing_stack_floor a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End Qz2466.

Module Qz2467.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20c4 Qz208f Qz2090 Qz1f4d Qzd4 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz15aa Qzf46 Qzf Qz1da Qz46f Qz10 Qz15af Qz81 Qz54 Qz55 Qz234e Qz234c Qz234d Qz2466 Qz5 Qzc Qz3b9 Qz1bb6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Definition payment_history {F}(Live:state 64 F->Prop) head x:=Live x /\live_history Live head x.

Lemma payment_history_lift {F}(Live:state 64 F->Prop) head x:
live_history Live head x ->live_history (payment_history Live head) head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run (conj La H) _).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.

Definition payment_writer_keys {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j \/exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
let a:=frame_call_state(before_selection(dec_clock x))pc in
~priced_stack_at a b /\List.In(w2n b)packet_writers /\~read_memory_code a(w2n b) /\
reached driver head frame_dispatch_call a /\
exists u,evaluate(frame_dispatch_call,a)=(None,u) /\y=leave_dispatch(dec_clock x)u pc) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
End Qz2467.

Module Qz2468.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1c28 Qz1c15 Qz1bf9 Qz1c10 Qz1c16 Qz1c11 Qz1c24 Qz3 Qz2b5 Qz1c2c Qz1899 Qz1388 Qz1531 Qzde Qz1c23 Qz1c2d Qz11ff Qz473 Qz1019 Qz1bef Qzf21 Qz18 Qzdf7 Qze89 Qz36e Qz123e Qz81 Qz5 Qz1010 Qz8f2 Qz6ac Qz4f.
Import Qz2ac Qz1c2b Qz4a Qzd4 Qz4f5 Qze6b Qz1c48 Qz60c Qz1483 Qz1d06 Qz1895 Qz1d07 Qz55 Qz127b Qz477 Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.
Import Qz31e Qz189e Qz1d08 Qz22ea Qz2300 Qz1ef4.
Local Lemma storage_lookup_body:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Definition recipient_read_sites {F}(h:state 64 F)(rec:word 64) bs pl rows n bo arr tx log builder msg fence first ev:=
forall site x args b ls rt z v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
sinv bs pl rows n bo arr tx log builder msg fence first ev x ->
bank_words h x ev rec ->
world_read_recipient(set_locals ls(dec_clock x))msg.

Theorem sload_recipient {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
recipient_read_sites h rec bs pl rows n bo arr tx log builder msg fence first ev ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
qbb h ev rec t /\gas_cell t msg 32=gas_cell h msg 32.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames World Live Run Good.
pose proof(All _ _ (reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(block_key_address bs)+52<=scratchStart)by(destruct Order;lia).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Low:w2n(msg+n2w 32)%w+8<=scratchStart)by lia.
set(Q:=fun y:state 64 F=>qbb h ev rec y /\gas_cell y msg 32=gas_cell h msg 32).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y _ Eq _ _ (B & Ptr);split;[exact(qbb_data h x y ev rec Eq B)|unfold gas_cell;rewrite(f_equal (@fst _ _) Eq:memory y=memory x);exact Ptr]).
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move load_allowed _ M load_allowed_ok r t (conj Live eq_refl) Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold load_allowed in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply lexical_invocation_from_reached;intros x b ls rt o z At (W & Ptr) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(below_slot x ev rec _ Fr Gap (proj1(proj1 W)) Low)as(Clear & _ & Sx).
exact(eq_trans(proj2(proj2(packet_stack_writer _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W). }
unfold load_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (W & Keep) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
destruct(storage_key_around guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
split;[|rewrite <-Keep;apply Words;right;lia].
refine(high_keys_banks h x z ev rec Fr Gap _ _ (proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At (W & Keep) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
split;[|rewrite <-Keep;apply Words;right;destruct Order;lia].
refine(high_keys_banks h x z ev rec Fr Gap _ _ (proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ Floor A)))).
+ destruct(sload_site h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
split.
2:{ exact(eq_trans(storage_warm_root (set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev v
Mx Fr E K Links Order R' Body)Keep). }
refine(high_keys_banks h x z ev rec Fr Gap _ _ (proj1 W)(proj2 W)).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- intros addr A;exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body addr (N.le_trans _ _ _ Floor A)).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(World site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as Wsite.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(storage_returns_scratch (set_locals ls(dec_clock x))z top v Mx Ptr Body). }
split.
2:{ exact(eq_trans(storage_read_recipient (set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first v
Mx R' K Order Wsite Body)Keep). }
refine(high_keys_banks h x z ev rec Fr Gap _ _ (proj1 W)(proj2 W)).
-- exact(read_frame_keys (set_locals ls(dec_clock x)) z _ C Body Scratch).
-- exact(storage_read_high (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first (w2n rec) v
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W)))
(read_frames_from_world (set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first (w2n rec)
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W))) H) Body).
Qed.
End Qz2468.

Module Qz2469.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz133c Qzd4 Qz3 Qz17c Qz1d10 Qz1899 Qz188a Qz44f Qz1a9 Qzde Qz8b1 Qz127b Qz23 Qz6ad Qz1aac Qz1aad Qz1bef Qz1c2b Qz21e3 Qzf21 Qz18 Qz2ac Qz8eb Qz81 Qz54 Qz55 Qz1ef4 Qz2468 Qz21e2 Qze3 Qz5 Qz1e Qz8f2 Qz6ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sload_dispatch_recipient input ctxt s0 k (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n bs ->
storage_read_frames s ev rec ->(forall h,reached frame_dispatch_call s(function_body guestFn_op_sload)h ->state_frame h=state_frame s ->
recipient_read_sites h rec bs pl rows n bo arr tx log builder msg fence first ev) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap (e & rr & a & b & _ & _ & _ & (E0 & _) & L) Sponge Frames World.
pose proof St as((A0 & _) & _).
unfold active_child in E0,A0;rewrite A0 in E0;injection E0 as <-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(receipt_root_low s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(below_slot s ev rec _ Fr Gap St Below)as(_ & Hand & _).
refine(simple_target_cell frame_dispatch_call s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
assert(All:forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u A;pose proof(reached_trans _ _ _ _ _ _ At A)as R.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal (@globals _ _) E:globals h=globals s);exact Key. }
pose proof(sload_recipient h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh
(proj1(proj1(proj1(proj1 Live)))) Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia) Space All Order
(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh) (World h At E)
(conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live)) Body Flow)as(((Stack & Obs) & Bz) & Slot).
refine(below_cell z ev rec _ _ Below Stack _).
unfold gas_cell in Slot;rewrite(f_equal memory E:memory h=memory s)in Slot.
exact Slot.
Qed.
End Qz2469.

Module Qz246a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c12 Qz1c13 Qz1c14 Qz1c15 Qz2101 Qz1c11 Qz3 Qz1d10 Qz1eef Qz21e5 Qz188a Qz1a9 Qzde Qz23 Qz1aac Qz1aad Qz11ff Qzf21 Qz18 Qz2ac Qz5d5 Qz1067 Qz31e Qz81 Qz54 Qz55 Qz2468 Qz2302 Qze3 Qze97 Qz5 Qzc08 Qz1010 Qz1e Qz159 Qzc0d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Definition recipient_cache_gap {F}(s:state 64 F)msg:=
forall hp ws item,witness_storage_cache s hp ws item ->
w2n ws<=w2n msg /\apart_from(recipient_region msg)item.

Theorem dispatch_recipient_sites input ctxt s0 k lower sys ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
executing_stack_state sys ev rec ->frame_record ev ->load_cache_head start sys ev rec ->
recipient_cache_gap (state_frame sys) msg ->
forall h,reached frame_dispatch_call sys(function_body guestFn_op_sload)h ->state_frame h=state_frame sys ->
forall bs pl rows n bo arr tx log builder fence first,
runtime_message_tables h bs pl rows n bo arr tx log builder msg fence first ->
recipient_read_sites h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start Site U P Cut St Fr (bs & pl & rows & n & bo & arr & tx & log & builder & other & fence & first & a & b & L & Head)
Gap h At E b1 p1 r1 n1 o1 a1 t1 l1 g1 f1 i1 R1 site x args bd ls rt z v Lex Call En Run _ _.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k sys D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(linked_driver_same_data sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
destruct(initialized_dispatch_storage_key input ctxt s0 k sys _ _ D Site At)as(block & B & Sk).
rewrite(dispatch_block_same sys h _ (proj1 Ms) At),Bs in B;injection B as <-.
assert(G:globals h=globals sys)by exact(f_equal (@globals _ _) E).

pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(lreach_code _ _ _ _ (proj1 Mh) Lex)as C.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(function_body guestFn_op_sload)h read_storage_body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
refine(dispatch_world_recipient input ctxt s0 k lower sys _ msg D Site (reached_trans _ _ _ _ _ _ At Enter) U P Cut _).
intros y Inside.
pose proof(reached_trans _ _ _ _ _ _ Enter(lreach_reached _ _ _ _ Inside))as ToY.
destruct R1 as(h0 & _ & _ & _ & Ptr & _ & Bound & _ & _ & _ & Size0 & First0 & _).
destruct(sload_witness_floor h y h0 (proj1 Mh) Ptr Bound ToY)as(top & Htop & Grow & Max).
destruct(Head kb Key)as(ws & item & Work & _ & Prefix).
destruct(proj1 Prefix)as(oldhp & _ & _ & _ & _ & Ready0).
destruct(Gap oldhp ws item Ready0)as(Low & Sep).
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite <-E in Prefix.
pose proof(cache_prefix_frame (state_frame h) h ws item kb bs pl rows n bo arr tx log builder other fence first Prefix ltac:(lia) Space Order eq_refl eq_refl eq_refl (fun _ _ _ _=>eq_refl))as Input.
pose proof(linked_cold h bs pl rows n bo arr tx log builder other fence first ev kb a b Rh ltac:(lia) Space)as Ready.
destruct(Qz1c14.sload_calls_cached h bs pl rows n bo arr tx log builder other fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))
Kb ltac:(lia) Space Sk Order Ready x site (strlit "get_storage") args Lex Call (or_intror eq_refl))as((_ & _ & (_ & Skx) & _) & Out).
pose proof(proj1(proj2 Input))as Apart.
pose proof(cached_key_frame x (set_locals ls(dec_clock x)) ws item bs pl rows n bo arr tx log builder other fence first
(Out eq_refl ws item Input) Apart Order eq_refl eq_refl eq_refl (fun _ _=>eq_refl))as Layout.
destruct(cache_at_world_call (set_locals ls(dec_clock x)) y ws item bs pl rows n bo arr tx log builder other fence first
after_storage_mark [Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter) Apart Layout Skx Order Inside (conj eq_refl eq_refl))
as(last & Heap & _ & Limit & _ & Cache).
unfold heap_ptr_at in Htop,Heap;rewrite Htop in Heap;injection Heap as <-.
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj Low(conj _ Sep))))));lia.
Qed.

Import Qzd4 Qz8b1 Qz44f Qz21e4 Qz2469 Qz127b Qz133c.
Theorem sload_cache_recipient input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->load_cache_head start s ev rec ->recipient_cache_gap (state_frame s)msg ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap Warm Sponge U P Time Head Apart.
pose proof(dispatch_cache_of_head input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
refine(sload_dispatch_recipient input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first
D Site Fetch Run St Buf Fr Gap Warm Sponge
(dispatch_cache_frames input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache) _).
intros h At E.
refine(dispatch_recipient_sites input ctxt s0 k lower s ev rec msg D Site U P _ St Fr Head Apart
h At E bs pl rows n bo arr tx log builder fence first _).
- rewrite Run;exact Time.
- destruct Warm as(e & r & aa & ak & _ & _ & _ & _ & L).
exact(proj1(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)).
Qed.
End Qz246a.

Module Qz246b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz21bc Qz21be Qz1c32 Qz22d7 Qz1c44 Qz8b7 Qz1 Qz1384 Qz1531 Qz184e Qz11ff Qzd52 Qz18 Qz1024 Qze1 Qz31e Qz1c3b Qz81 Qz5 Qz1e Qz8f2 Qz8f Qz14fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem transient_tail_regions {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz1e.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word u(strlit "k")(block_key_address bs) ->
floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->preserves_regions u t bs tx msg fence first.
Proof.
intros args site builder M At Kind Before After Key Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz81.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(regions_frame u z (empty_locals(set_locals(locals u)z)) _ _ _ _ _ eq_refl _).
refine(regions_compose u en z _ _ _ _ _ _ _).
{ intros owns R;exists owns;split;[exact(beacon_runtime_frame_only u en _ _ _ _ _ owns eq_refl R)|auto]. }
refine(transient_journal_regions start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _).
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qz1024.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;exact(conj Visit Body).
Qed.
End Qz246b.

Module Qz246c.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qz6aa Qz6a8 Qz1321 Qze99 Qzf0d Qz670 Qz159 Qzd60 Qz8c5 Qz4f.
Open Scope N_scope.

Theorem reserved_tables_across_buffer {F}(s t:state 64 F)bs tx msg fence first hp stop owns (buf:word 64) bytes:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->(w2n bs+80<=w2n buf \/ w2n buf+bytes<=w2n bs) ->w2n buf+bytes<=w2n tx ->
(exists q len,owns q len /\ w2n q<=w2n buf /\ w2n buf+bytes<=w2n q+len) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+bytes<=w2n a ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span Before After (q & size & Own & Bot & End) BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a [B|[T|[Msg| (r & b & n & I & Seg & Cell)]]];apply Write;unfold contained_word in *;try lia.
pose proof(proj2(proj1 Gr r I)q size b n Own Seg)as Ext;unfold segment_apart in Ext;lia. }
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
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Qz246c.

Module Qz246d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd65 Qz2ef Qz4f5 Qz1c6 Qz21bc Qz21be Qz1c32 Qz1c46 Qz1c25 Qz1c0f Qz246b Qz101e Qz8b7 Qzd4 Qz3 Qz1b0b Qz1 Qz1262 Qz16a Qz1386 Qz184e Qz1270 Qz11ff Qzd52 Qz18 Qzdf7 Qz67 Qz1c51 Qz2ac Qzd5d Qz102a Qz1024 Qz81 Qz54 Qz246c Qze3 Qzf0d Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1530 Qz159 Qz4f.
Import Qz137b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Theorem transient_regions {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->preserves_regions e t bs tx msg fence first.
Proof.
intros builder P M0 At (Early & _) KeyGap After Sk So Rows Run.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz11ff.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
pose proof(returning_storage_key_is_buffer (set_locals ls1(dec_clock e)) z1 (block_key_address bs) v1 C Sk ltac:(pose proof(w2n_lt tx);lia) Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(key_buffer_rows e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W Rows). }
assert(Pair2:preserves_regions e x2 bs tx msg fence first).
{ intros extra Rt.
set(owns:=fun b len=>extra b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning e bs tx msg fence first owns)by exact(combine_runtime_regions e bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(G:globals x2=globals e)by exact(eq_trans G2 G1).
refine(reserved_tables_across_buffer e x2 bs tx msg fence first h h owns (block_key_address bs) 64 RO Hp _ Al
(conj(N.le_refl _)Hi) (or_introl Early) ltac:(lia) _ _ _ (eq_trans Dom2 D1) (eq_trans B2 B1) _).
- unfold heap_ptr_at;now rewrite G.
- exists (block_key_address bs),64;split;[|lia]. right;left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity.
- now rewrite G.
- now rewrite G.
- intros;apply W;lia. }
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
assert(Move:forall x y,state_frame y=state_frame x ->preserves_regions e x bs tx msg fence first ->preserves_regions e y bs tx msg fence first)
by(intros x y;apply regions_frame).
eapply(Move t2);[reflexivity|].
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(regions_compose e x2 t2 _ _ _ _ _ Pair2 _).
exact(transient_tail_regions start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) Before After K2 R2 Ey).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(store_eval_frame _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(heap_next h(n2w 32)));lia. }
set(stop:=heap_next h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(rows_heap_step x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,heap_next;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
refine(regions_compose e x2 t4 _ _ _ _ _ Pair2 _).
refine(regions_compose x2 x5 t4 _ _ _ _ _ _ _).
+ intros owns R0;exists owns;split;[|auto].
refine(owning_heap_frame x2 x5 _ _ _ _ _ owns h stop R0 _).
constructor.
* unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
* unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
* unfold stop,heap_next;apply aligned_align.
* lia.
* apply RestG;discriminate.
* apply RestG;discriminate.
* exact(eq_trans D5 D4').
* exact(eq_trans B5 B4).
* exact Keep.
+ exact(transient_tail_regions start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before After K5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qz246d.

Module Qz246e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd65 Qze71 Qze6b Qz4f5 Qz21bc Qz1d06 Qz21bf Qz1f13 Qz1bf8 Qz1cfe Qz1c48 Qz1c32 Qz1c24 Qz22d7 Qz246d Qz1c47 Qz1c27 Qz1f2c Qz1c26 Qz8b7 Qzd4 Qz3 Qz1b0b Qz2b5 Qz1387 Qz184e Qz4a Qzde Qz1c23 Qz11ff Qzd52 Qz473 Qz1aff Qz1019 Qz18 Qzdf7 Qz1aee Qze89 Qz1c51 Qz2ac Qzd5d Qz123e Qz1024 Qz81 Qz55 Qz1483 Qz246c Qz1701 Qze3 Qz1828 Qzf0d Qz5 Qz670 Qz1238 Qz1010 Qz1e Qz1577 Qz1895 Qz8f2 Qz6ac Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem tstore_watch {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
scratchStart<=w2n rec ->copy_clear ev rec addr ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
copy_watch h t bs tx msg fence first ev rec addr.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
assert(Adr:contained_word tx 72 (tx+n2w 64)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a (_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell;change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\preserves_regions h x bs tx msg fence first /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & PairX & Slot & Current).
split;[|split].
2:{ refine(regions_compose h x y _ _ _ _ _ PairX _).
intros owns Rt;exists owns;split;[|auto].
apply(runtime_tables_heap_frame x y _ _ _ _ _ owns Rt D B);intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
assert(Id:preserves_regions h h bs tx msg fence first)by(intros owns Rt;exists owns;auto).
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj Rows(conj Id(conj (fun _ _=>eq_refl) Live))) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj (proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ refine(regions_compose h x z _ _ _ _ _ PairX _).
intros owns Rt;exists owns;split;[|auto].
pose proof Rt as(top & _ & _ & _ & Ptr & A & Lim & _).
refine(owning_heap_frame x z _ _ _ _ _ owns top top Rt _).
constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(packet_stack_writer _ h ev rec addr _ M Fr Gap (proj1 Clear) site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- intros x b ls rt o z At W (vs & A & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(evm_buffer_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ refine(regions_compose h x z _ _ _ _ _ PairX _).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
intros extra Rt.
set(owns:=fun b len=>extra b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning x bs tx msg fence first owns)by exact(combine_runtime_regions x bs tx msg fence first extra _ Rt RM).
exists owns;split;[|intros;now left].
pose proof RO as(top & _ & _ & _ & Ptr & A & Lim & _).
refine(reserved_tables_across_buffer x z bs tx msg fence first top top owns kb 32 RO Ptr _ A
(conj(N.le_refl _)Lim) (or_intror Kgap) ltac:(lia) _ _ _ D B Words).
* unfold heap_ptr_at;now rewrite G.
* exists(n2w 88),(w2n bs+80-88);split;[right;left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
* now rewrite G.
* now rewrite G.
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(high_cell_step x z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) Current
(executing_stack_high_keys x z ev rec Fr Gap ltac:(intros;now rewrite G) High (proj1 Current)) High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(high_cell_step x z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) Current
(executing_stack_high_keys x z ev rec Fr Gap (transient_frame_keys x z args b ls rt o C En Body) High (proj1 Current)) High)as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(Qz1238.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1024.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ refine(regions_compose h x z _ _ _ _ _ PairX _).
refine(regions_compose x en z _ _ _ _ _ _ _).
{ intros owns Rt;exists owns;split;[exact(beacon_runtime_frame_only x en _ _ _ _ _ owns eq_refl Rt)|auto]. }
exact(transient_regions start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1024.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qz246e.

Module Qz246f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qz21bc Qz21be Qz1ef9 Qz1c09 Qz1f0d Qz1f0c Qz1c13 Qz21bf Qz1f38 Qz20f7 Qz1f0e Qz1c32 Qz1f39 Qz216e Qz1f2c Qz246e Qz8b7 Qzd4 Qz3 Qz17c Qz1 Qz138d Qz2ee Qz3c9 Qz138b Qz152d Qz1529 Qz1527 Qz1387 Qz1528 Qz184e Qz1a9 Qzde Qz152c Qz1aac Qzd52 Qz138f Qz473 Qz1aff Qz18 Qz2c Qz1c51 Qz2ac Qz5d5 Qz10 Qze93 Qze1 Qz8c7 Qz81 Qz54 Qz55 Qz1576 Qz165f Qze3 Qz138e Qz5 Qz1c5c Qzdde Qz1e Qzc Qz6a5 Qze63 Qz159 Qz129f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
copy_clear ev rec addr ->handler_outside ev rec addr ->cellP s ev rec addr(memory s addr) ->
(exists w q,live_cache s w q /\live_cache t w q) /\
preserves_regions s t bs tx msg fence first /\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields K0s Kpl PL
(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows) Fetch Call Clear Hand Cell.
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(sys_journal_globals input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as <-;rename K0s into Key.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
split.
{ exists ws,cache;split;[exact(proj1 Prefix)|].
set(Post:=cache_placed t ws bs /\cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(_ & Qt & _);exact(proj1(proj2(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl)))). }
refine(placed_rows_dispatch Q KeepQ main sys s t ev rec 93 bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch (path_mapped _ _ _ _ M Site) Fr Gap Lo Before After _ Call).
intros h y r Hit Eq Body Good.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
destruct(tstore_rows start h y bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ev rec kb r
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)
as(Ry & Py & Saved & St).
split;[exact Ry|split;[|exact St]].
destruct(tstore_cache start h y bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ev rec kb r ws cache
ltac:(lia) ltac:(lia) Sep (conj (cache_placed_eq s h ws bs Eq Placed) (cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix))
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)as(Py0 & Cy).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs cache kb pl rows n bo arr tx log builder msg fence first Cy Py0).
intros;apply Words;assert(LimHp:w2n hp<=scratchStart)by exact Top;lia.
-
exact(cache_prefix_data ws cache kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}
set(op:=93).
rename Key into Kbuf.
assert(Byte:List.In op simple_ops)by(unfold op;cbn;auto 9).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry _ sys s t _(proj1 Ms)Path Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys (function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
copy_watch s y bs tx msg fence first ev rec addr).
{
intros h y r Hit Eq Body Good.
change(reached main sys (function_body guestFn_op_tstore)h)in Hit.
change(evaluate(function_body guestFn_op_tstore,h)=(r,y))in Body.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _)Eq) Cell)).
destruct(tstore_watch start h y bs pl rows n bo arr tx first log (n2w 0) address buf msg fence first lo items ev rec kb r addr
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Kbuf) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Lo Clear Ch H Body Good)
as(Reg & Cy).
split;[|now rewrite Mem in Cy].
refine(regions_compose s h y _ _ _ _ _ (regions_frame s s h _ _ _ _ _ Eq _) Reg).
intros owns Q;exists owns;auto. }
clear - en op main BodyCell Ms Dispatch Fetch Call Byte Fr Gap Lo Hand.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->copy_watch s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main sys en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin (BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main sys en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin (BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).

destruct(frame_call_execution s t (n2w op) kk(proj1 Ms)Fetch Call W)as(z & j & WorkDispatch & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Action z _ Run Logic.I)as(Reg & _ & _ & Keep).
split;[exact(regions_frame s z (set_locals(locals s)z) _ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg & Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
split.
+ refine(regions_frame s u t _ _ _ _ _ End _).
refine(regions_compose s z u _ _ _ _ _ Reg _).
destruct(exception_catalog_footprint entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(owning_heap_frame z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+ rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qz246f.

Module Qz2470.
Import Qz8f2.
Import Qz1765.
Import Qz670.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qz1f0e Qz1c32 Qz1f2c Qzd4 Qz3 Qz17c Qz138d Qz138b Qz152d Qz1529 Qz1527 Qz1387 Qz1528 Qz1684 Qz184e Qz1a9 Qz4a Qzde Qz152c Qz1aac Qzd52 Qz138f Qz18 Qz2c Qz2ac Qz5d5 Qz15af Qze93 Qze1 Qz8c7 Qz81 Qz55 Qze3 Qz138e Qz5 Qz1e Qz6a5 Qz129f Qz16b1.
Import Qz1c48 Qz1c47.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.


Definition tstore_saved_words (start s t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log builder fence first:Prop:=
exists kb,FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord kb) /\
w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n log /\
(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory s a).

Theorem tstore_dispatch_rows input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
(forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t /\tstore_saved_words start s t bs pl rows n bo arr tx log builder fence first /\(forall a,contained_word tx 72 a \/contained_word fence (w2n first-w2n fence) a ->memory t a=memory s a) /\startup_stack t ev rec.
Proof.
intros D start main M Base Sys Path Time U P After Fr Gap Lim Live Floor Rows Fetch Run.
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(sys_journal_globals input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Q:=fun y:state 64 HostMemory.HostMemory=>beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s y /\forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory y a=memory s a).
assert(KeepTx:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame LowWords (Pair & Old);split.
- refine(beacon_pair_then s x y bs pl rows n bo arr tx log builder msg fence first Pair _).
destruct Frame as[Eq|(Mx & Dm & Byte & Keys & Idx)].
+ exact(beacon_pair_frame x y bs pl rows n bo arr tx log builder msg fence first Eq).
+ exact(beacon_pair_low x y bs pl rows n bo arr tx log builder msg fence first Mx Before After Dm Byte Keys Idx LowWords).
- intros i Offset;rewrite LowWords;[exact(Old i Offset)|].
destruct Offset as(_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell.
change scratchStart with 2952790016;change(w2n hp<=2952790016)in Top;lia. }
assert(Result:floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & (Pt & Same) & StackT).
split;[exact Rt|split;[exact Pt|]].
split;[exists kb;exact(conj Init(conj (proj1 Order)(conj KeyGap Same)))|split;[|exact StackT]].
intros a W;apply Same;exact(tstore_record_word bs pl rows n bo arr tx log builder fence first kb a ltac:(lia) Before KeyGap After TF W). }
refine(placed_rows_dispatch Q KeepTx main sys s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch (path_mapped _ _ _ _ M Site) Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
destruct(tstore_rows start h y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ev rec kb r
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Lo ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)
as(Ry & Py & Fields & St).
split;[exact Ry|split;[|exact St]].
split;[exact(beacon_pair_then s h y bs pl rows n bo arr tx log builder msg fence first (beacon_pair_frame s h bs pl rows n bo arr tx log builder msg fence first Eq) Py)|].
intros i Offset;rewrite Fields by exact Offset;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory s).
Qed.

Theorem tstore_dispatch_live input ctxt s0 k sys s t bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->driver_stack_placed s ->transaction_fields_after_record s tx ->message_warm_order s msg ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t /\tstore_saved_words start s t bs pl rows n bo arr tx log builder fence first /\driver_stack_placed t /\transaction_fields_after_record t tx /\message_warm_order t msg.
Proof.
intros D start main M Base Sys Path Time U P After (ev & rec & Fr & Lim & Gap & Stack) Fields Warm
(prior & (rn & L & Facts) & Bound) Fetch Run.
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot.
pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
destruct(tstore_dispatch_rows input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo L
D M Base Sys Path Time U P After Fr Gap Lim Stack Floor
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) Fetch Run)
as((next & (c & Post) & End) & Pair & Saved & Same & Final).
split.
2:{ split;[exact Pair|split;[exact Saved|]].
split;[exists ev,rec;exact(conj Fr(conj Lim(conj Gap Final)))|].
pose proof Post as(_ & _ & _ & _ & (hp & _ & _ & _ & _ & _ & _ & _ & TF & FM & MF & FH & _) & _).
pose proof(w2n_lt hp).
split.
- apply(transaction_field_floor_frame s t tx Fields);intros spec In;apply Same;left.
pose proof(tx_row_offset_fit spec In);unfold contained_word;rewrite frame_slot_offset by lia;lia.
- refine(message_warm_order_frame s t msg ltac:(lia) _ Warm).
intros a In;apply Same;right;unfold contained_word in *;lia. }
exists next;split;[exists c,L;exact Post|exact End].
Qed.
End Qz2470.

Module Qz2471.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz21bc Qz1c35 Qz1839 Qz8b7 Qzd4 Qz3 Qz1b0b Qz1 Qz1664 Qz1386 Qz184e Qz4a Qzd52 Qzdcd Qz1ba Qz18 Qzdf2 Qz2ac Qzd5d Qz81 Qz54 Qzed2 Qz1c2f Qz1834 Qz1c36 Qzdd3 Qz11ab Qz12cb Qz1828 Qzf0d Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz6a5 Qz159 Qzeed Qzebc Qz4f.
Import Qz21be Qz22d7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition protected_regions {F}(s t:state 64 F)bs tx msg fence first:Prop:=
preserves_regions s t bs tx msg fence first /\
forall extra,runtime_tables_owning s bs tx msg fence first extra ->
forall b len x,extra b len ->w2n msg+176<=w2n b ->contained_word b len x ->memory t x=memory s x.

Lemma protected_compose {F}(s u t:state 64 F)bs tx msg fence first:
protected_regions s u bs tx msg fence first ->protected_regions u t bs tx msg fence first ->
protected_regions s t bs tx msg fence first.
Proof.
intros(A & K)(B & L);split;[exact(regions_compose s u t _ _ _ _ _ A B)|].
intros extra Rt b len x O Low Cell;destruct(A extra Rt)as(more & Ru & Inc).
exact(eq_trans (L more Ru b len x (Inc b len O) Low Cell) (K extra Rt b len x O Low Cell)).
Qed.

Lemma protected_frame {F}(s u t:state 64 F)bs tx msg fence first:
state_frame t=state_frame u ->protected_regions s u bs tx msg fence first ->
protected_regions s t bs tx msg fence first.
Proof.
intros E (A & K);split;[exact(regions_frame s u t _ _ _ _ _ E A)|].
intros;rewrite(f_equal (@memory _ _) E:memory t=memory u);eapply K;eassumption.
Qed.

Theorem transient_journal_owned {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->floored_rows s bs pl rows n bo arr tx rowfloor log kbuf address (BuilderKeyBuffer buf) msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 64=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
((exists value,has_word s(strlit "value")value /\reached Qz1e.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached Qz1e.entry_call start(function_body guestFn_jdel)s /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->protected_regions s t bs tx msg fence first.
Proof.
intros Ms Facts Before After Slot T K Cases;split.
{ exact(transient_journal_regions start s t bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret Ms Facts Before After Slot T K Cases). }
intros extra Rt base len x Item Low Cell.
destruct Facts as(prior & (rn & N & _ & D & _ & R & O & _) & _).
set(owns:=fun b len=>extra b len \/message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len).
assert(Pair:runtime_tables_owning s bs tx msg fence first owns)by exact(combine_runtime_regions s bs tx msg fence first extra _ Rt R).
assert(Old:owns base len)by now left.
assert(Outside:forall hp,heap_ptr_at s hp ->w2n x+8<=w2n hp /\~(w2n log<=w2n x<w2n log+journal_bytes)).
{ intros hp H;destruct Pair as(top & old & fresh & warm & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Bounds base len Old);unfold contained_word in Cell;lia. }
assert(Own:owns log journal_bytes)by(right;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz1e.entry_call start s t hp log tab (block_key_address bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
assert(Buf:owns (block_key_address bs) 64)by(right;left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity).
destruct(undo_tables en fin bs tx msg fence first (Build_record_table 64 52 56 8) tab (block_key_address bs) value rv owns
ltac:(right;left;left;left;auto) ltac:(right;left;right;auto) ltac:(right;right;auto)
(path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10) (transient_undo_key en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)
Se Te Ke Ve Ev)as(_ & Words & _).
rewrite(f_equal (@memory _ _) Ft:memory t=memory fin), (Words base len x Old Cell).
destruct(Outside hp H);apply Jf;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jdel_writer_frame Qz1e.entry_call start s t hp log tab (block_key_address bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ injection Same as Mem Glob.
now rewrite Mem.
+ destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
rewrite(f_equal (@memory _ _) Ft:memory t=memory fin).
refine(eq_trans _ (Jf x (or_introl(proj1(Outside hp H))) (proj2(Outside hp H)))).
refine(proj1(proj2(reserved_linked_delete en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields
(Build_record_table 64 52 56 8) tab rv owns ltac:(intros;now right) Pen ltac:(cbn;auto 10) Se (path_mapped _ _ _ _ Ms AtE) Te Ev _)) base len x Old Cell).
intros _ h q _ ((_ & Field) & _) Ready;change(gas_cell en tx 64=Word(table_address q))in Field;rewrite Se in Field.
assert(q=r)by(apply(reusable_address_unique en h next q r Ready(proj1 Tr));congruence).
subst q;exact(proj2 Tr).
Qed.
End Qz2471.

Module Qz2472.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qz1af8 Qz20c4 Qz1bf7 Qz20a6 Qz20c5 Qz8b7 Qz1afc Qz3 Qz1c1f Qzed Qz189e Qz44f Qzfb0 Qz1a9 Qz1305 Qz20c6 Qz12bc Qz473 Qz1582 Qz1b51 Qz18 Qz186f Qz1374 Qz2c Qz2ac Qz5d5 Qz10 Qz476 Qz81 Qz165f Qze3 Qz5 Qz1cf9 Qz1e Qzc Qz3c3 Qz1595 Qz4f.
Open Scope N_scope.
Import ListNotations.

Import Qz1646 Qz319 Qz318 Qz2db Qz5be Qz7c1 Qz3ab.

Lemma dispatch_allocated {F}(s t:state 64 F):
mapped s ->evaluate(frame_dispatch_call,s)=(None,t) ->
forall low,allocated_through low(globals s) ->allocated_through low(globals t).
Proof.
intros M Run low A.
refine(resuming_marked_heap_floor frame_dispatch_call s t low None (proj1 M) _ _ _ A Run Logic.I);
vm_compute;reflexivity.
Qed.
End Qz2472.

Module Qz2473.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qz21bc Qz1c09 Qz20b0 Qz20fe Qz2233 Qz21ab Qz21ad Qz20f8 Qz2084 Qz2228 Qz1f39 Qz246f Qz2470 Qz8b7 Qz1b08 Qzd4 Qz3 Qz138d Qz44f Qz200f Qz1f4a Qz1a9 Qz4a Qz1376 Qz8b1 Qzd52 Qz133e Qz18 Qz1da Qz1374 Qz2c Qz136c Qz5d5 Qz81 Qze3 Qzf0d Qz5 Qz1e Qz6a5 Qz129f.
Import Qz1f4b.
Import Qz20fa.
Import Qzde Qz670 Qz1899 Qz2471 Qz2472 Qz1b51 Qz189f Qz1377 Qz1981 Qz188c Qz136f Qz1375 Qz1aff Qz189e Qz1893 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import Qz21bc.
Theorem protected_chain_dispatch {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:
mapped s ->evaluate(frame_dispatch_call,s)=(None,t) ->
nested_frames root stack ((ev,rec)::tail) ->heap_ptr_at s hp ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
preserves_regions s t bs tx msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment s p b len ->
forall x,contained_word b len x ->memory t x=memory s x) ->
placeP t ev rec l ->observed_equal s t ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M Run N Hp (Stack & Pack & _) (owns & R & Own) Pass Heap (Exec & Place) Obs Hot.
pose proof Pack as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _).
assert(High:forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
{ intros x H;apply Obs;split;[now right|intro E;rewrite E in H;rewrite frame_slot_offset in H by(pose proof(w2n_lt ev);lia);lia]. }
assert(Keep:forall p r,List.In(p,r)((ev,rec)::tail) ->forall x,owned_packet_cell s p x ->memory t x=memory s x).
{ intros p r I x Cell.
assert(Full:full_packet s p r)by exact(tail_full_push s ev rec tail Act Tl p r I).
assert(Pr:frame_record p).
{ destruct I as[E|I];[injection E as <- <-;exact Fr|exact(proj2(nested_records_above _ _ _ _ _ N p r I))]. }
destruct(pair_cells_above s p r hp (full_pair s p r Full) Hp Pr x Cell)as[H|H].
- destruct(packet_heap_reserved s p r hp x (full_pair s p r Full) Pr Hp Cell H)as(b & len & Seg & C).
exact(Heap p r I b len Seg x C).
- destruct I as[E|I].
+ injection E as <- <-;apply Hot;[exact Cell|pose proof(executing_stack_floor s ev rec Stack);lia].
+ destruct(nested_records_above _ _ _ _ _ N p r I)as(A & _);apply High;lia. }
split.
- split;[exact Exec|split;[|exact Place]].
exact(packet_state_precise s t root stack ev rec tail hp N Pack Hp D (dispatch_allocated s t M Run)
(Keep ev rec (or_introl eq_refl)) High (fun p r b len I=>Heap p r (or_intror I) b len)).
- split;[|exact Obs].
destruct(Pass owns R)as(more & T & Add).
exists more;split;[exact T|].
intros p r I b len Seg.
pose proof(relocated_back s t p r b len (tail_full_push s ev rec tail Act Tl p r I)(Keep p r I)Seg)as Old.
destruct(Own p r I b len Old)as(O & B);exact(conj(Add b len O)B).
Qed.

Theorem protected_packet_dispatch {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:
mapped s ->evaluate(frame_dispatch_call,s)=(None,t) ->
nested_frames root stack ((ev,rec)::tail) ->heap_ptr_at s hp ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
protected_regions s t bs tx msg fence first ->
placeP t ev rec l ->observed_equal s t ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M Run N Hp Inv Chain (Pass & Safe) Place Obs Hot.
refine(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp
M Run N Hp Inv Chain Pass _ Place Obs Hot).
destruct Chain as(owns & R & Own);intros p r I b len Seg x Cell.
destruct(Own p r I b len Seg)as(A & B).
exact(Safe owns R b len x A B Cell).
Qed.
End Qz2473.

Module Qz2474.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1c0d Qz1386 Qz1010 Qz31e Qz123e Qze89 Qz473 Qz8f2 Qz6ac Qzdf7 Qz1024 Qz81 Qz3 Qz18 Qze97 Qz6a5 Qz5 Qzd52.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1c25 Qz1387 Qzde Qz11ff Qz1238.


Import Qz1c24 Qz1c26 Qz1bf7 Qz1bf8 Qz1bf4 Qz60c Qz1483 Qz1aa4 Qz4f5 Qz1aee Qz1019 Qz55 Qz477.

Import Qz1af7 Qz189e Qz1893 Qz1899 Qze6b Qz4a Qz1c23.


Import Qz2ac Qzd4 Qze3 Qz1c27 Qz1aff Qz1895 Qz127b Qz12c1 Qz12d2 Qze68 Qze6a Qz173 Qz8b1 Qz4c0 Qze6f.
Import ListNotations.
Lemma tstore_place_data {F}(x y:state 64 F) ev rec l:
memory_globals y=memory_globals x ->
placeP x ev rec l /\placed_frame_buffer x ev ->placeP y ev rec l /\placed_frame_buffer y ev.
Proof. intros E (A & B);exact(conj(placeP_data x y ev rec l E A)(buffer_data_transfer x y ev E B)). Qed.

Lemma tstore_place_high {F}(x z:state 64 F) ev rec l:
frame_record ev ->w2n rec+104<=w2n ev ->placeP x ev rec l /\placed_frame_buffer x ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
placeP z ev rec l /\placed_frame_buffer z ev.
Proof.
intros Fr Gap ((Live & Pl & Cell) & Buf) Keys Words.
pose proof(executing_stack_floor x ev rec Live)as Lo.
assert(Same:forall i,i<=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;unfold gas_cell;apply Words;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[exact(executing_stack_high_keys x z ev rec Fr Gap Keys (fun a K=>Words a ltac:(lia)) Live)|split].
+ intros base cap E D;rewrite Same in E,D by lia;exact(Pl base cap E D).
+ now rewrite Same by lia.
- apply(buffer_fields_transfer x z ev);[apply Keys;cbn;tauto|intros i I;apply Same;unfold buffer_offset in I;lia|exact Buf].
Qed.

Theorem tstore_placement {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb l r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
placeP h ev rec l /\placed_frame_buffer h ev ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
placeP t ev rec l /\placed_frame_buffer t ev.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(checked_lexical_exit (function_body guestFn_op_tstore) h (fun x=>placeP x ev rec l /\placed_frame_buffer x ev)
(fun x y H _ _ W=>tstore_place_data x y ev rec l H W) tstore_allowed _ M tstore_checked r t
Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Bank & Meter) En Body Flow.
split;[exact(placement_stack_writer _ h ev rec l M Fr Gap site f args Stack Here x b ls rt o z At Bank En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Bank))as(Ex & Cur & Empty & Sx).
unfold stack_effect in Stack;repeat rewrite orb_true_iff in Stack;destruct Stack as[[Slot|Pop]|Push].
+ exact(slot_buffer x z f args b ls rt ev o Slot Mx Ex En Body Meter).
+ apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
exact(pop_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Body Flow (buffer_data_transfer x _ ev eq_refl Meter)).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args b ls rt (proj1 Mx) En)as(-> & Width).
exact(push_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Sx Width Body Flow (buffer_data_transfer x _ ev eq_refl Meter)).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(tstore_place_data x z ev rec l D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(tstore_place_high x z ev rec l Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(tstore_place_high x z ev rec l Fr Gap W).
+ exact(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End Qz2474.

Module Qz2475.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qze6b Qz4f5 Qz1bf8 Qz1bf7 Qz1bf4 Qz1bf9 Qz1c15 Qz1c10 Qz1c16 Qz1c11 Qz1c24 Qz1c27 Qz1af7 Qz1aa4 Qzd4 Qz3 Qz17c Qz2b5 Qz189e Qz1899 Qz1388 Qz1c03 Qz1531 Qz4a Qzde Qz1c23 Qz11ff Qz473 Qz1019 Qzf21 Qz18 Qzdf7 Qz1aee Qze89 Qz36e Qz123e Qz31e Qz81 Qz60c Qz1483 Qz5 Qz1010 Qz8f2 Qz6ac Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1c0d Qz1386 Qz1010 Qz31e Qz123e Qze89 Qz473 Qz8f2 Qz6ac Qzdf7 Qz1024 Qz81 Qz3 Qz18 Qze97 Qz6a5 Qz5 Qzd52.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1c25 Qz1387 Qzde Qz11ff Qz1238.


Import Qz1c24 Qz1c26 Qz1bf7 Qz1bf8 Qz1bf4 Qz60c Qz1483 Qz1aa4 Qz4f5 Qz1aee Qz1019 Qz55 Qz477.

Import Qz1af7 Qz189e Qz1893 Qz1899 Qze6b Qz4a Qz1c23.


Import Qz2ac Qzd4 Qze3 Qz1c27 Qz1aff Qz1895 Qz127b Qz12c1 Qz12d2 Qze68 Qze6a Qz173 Qz8b1 Qz4c0 Qze6f.
Import ListNotations.
Import Qz1c28 Qz2474.
Lemma sload_place_record {F}(x z:state 64 F) ev rec l:
frame_record ev ->w2n rec+104<=w2n ev ->placeP x ev rec l /\placed_frame_buffer x ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,w2n rec<=w2n a ->memory z a=memory x a) ->
placeP z ev rec l /\placed_frame_buffer z ev.
Proof.
intros Fr Gap ((Live & Pl & Cell) & Buf) Keys Words.
pose proof(executing_stack_floor x ev rec Live)as Lo.
assert(Same:forall i,i<=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;unfold gas_cell;apply Words;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[exact(executing_stack_high_keys x z ev rec Fr Gap Keys (fun a K=>Words a ltac:(lia)) Live)|split].
+ intros base cap E D;rewrite Same in E,D by lia;exact(Pl base cap E D).
+ now rewrite Same by lia.
- apply(buffer_fields_transfer x z ev);[apply Keys;cbn;tauto|intros i I;apply Same;unfold buffer_offset in I;lia|exact Buf].
Qed.

Local Transparent guest_table.
Local Lemma storage_lookup_body:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Theorem sload_placement {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 l r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
aligned_stack h ev rec ->placeP h ev rec l /\placed_frame_buffer h ev ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
placeP t ev rec l /\placed_frame_buffer t ev.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Align Live Run Good.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames Align Run Good)as(_ & _ & Sites).
pose proof(All _ _ (reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(block_key_address bs)+52<=scratchStart)by(destruct Order;lia).
refine(checked_lexical_exit (function_body guestFn_op_sload) h (fun x=>placeP x ev rec l /\placed_frame_buffer x ev)
(fun x y H _ _ W=>tstore_place_data x y ev rec l H W) sload_allowed _ M sload_checked r t
Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Bank & Meter) En Body Flow.
split;[exact(placement_stack_writer _ h ev rec l M Fr Gap site f args Stack Here x b ls rt o z At Bank En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Bank))as(Ex & Cur & Empty & Sx).
unfold stack_effect in Stack;repeat rewrite orb_true_iff in Stack;destruct Stack as[[Slot|Pop]|Push].
+ exact(slot_buffer x z f args b ls rt ev o Slot Mx Ex En Body Meter).
+ apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
exact(pop_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Body Flow (buffer_data_transfer x _ ev eq_refl Meter)).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args b ls rt (proj1 Mx) En)as(-> & Width).
exact(push_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Sx Width Body Flow (buffer_data_transfer x _ ev eq_refl Meter)).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(tstore_place_data x z ev rec l D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(tstore_place_high x z ev rec l Fr Gap W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
apply(tstore_place_high x z ev rec l Fr Gap W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+ destruct(sload_site h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
apply(tstore_place_high x z ev rec l Fr Gap W).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(Sites site x At))as H.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(storage_returns_scratch (set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(sload_place_record x z ev rec l Fr Gap W).
-- exact(read_frame_keys (set_locals ls(dec_clock x)) z _ C Body Scratch).
-- exact(storage_read_high (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first (w2n rec) v
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W)))
(read_frames_from_world (set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first (w2n rec)
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W))) H) Body).
Qed.
End Qz2475.

Module Qz2476.
Import Qz47f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qzd4 Qz3 Qz1 Qz2ee Qz188a Qz1a9 Qz4a Qzde Qz473 Qz1aff Qz18 Qz2c Qz10 Qz81 Qz54 Qz55 Qz165f Qz5 Qz1c5c Qzc Qze63.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Theorem routed_place_dispatch {F}(s t:state 64 F) ev rec l op name body:
(exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP guest_table name=Some([], (body,One)) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y o,reached frame_dispatch_call s(body)h ->
state_frame h=state_frame s ->evaluate(body,h)=(o,y) ->
finish_or_error o ->placeP y ev rec l) ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Route Fn Fetch M Fr Gap WW Call.
pose proof(reached_dispatch_entry _ s s t(n2w op)(proj1 M)(reached_root frame_dispatch_call s) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }

assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(n2w op))=(r,z) ->finish_or_error r ->
placeP z ev rec l).
{ intros z r Run Fl.
assert(Done:forall h t' o,reached frame_dispatch_call s(body)h ->
state_frame h=state_frame s ->evaluate(body,h)=(o,t') ->
state_frame z=state_frame t' ->Qz473.finish_or_error o ->placeP z ev rec l).
{ intros h t' o At En Exec End Flow.
exact(placeP_data t' z ev rec l (f_equal (@memory_globals _) End) (WW h t' o At En Exec Flow)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(handler_return_gen _ s (dispatch_entry s(n2w op)) z op _ _ rv Route Fn (proj1 M)Hop DL Run)
as(h & t' & value & At & En & Exec & End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(handler_exception_gen _ s (dispatch_entry s(n2w op)) z op _ _ exn Route Fn (proj1 M)Hop DL Run)
as(h & t' & At & En & Exec & End).
exact(Done h t' _ At En Exec End eq_refl).
}
set(en:=dispatch_entry s(n2w op)).
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t (n2w op) kk(proj1 M)Fetch Call W)as(z & j & Cost & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Theorem simple_place_dispatch {F}(s t:state 64 F) ev rec l op:
List.In op simple_ops ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y o,reached frame_dispatch_call s(function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(o,y) ->
finish_or_error o ->placeP y ev rec l) ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Byte.
exact(routed_place_dispatch s t ev rec l op (simple_name op) (function_body(simple_decl op))
(simple_route op Byte)(simple_fn op Byte)).
Qed.
End Qz2476.

Module Qz2477.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz21bc Qz1862 Qz2228 Qz2473 Qz2235 Qz2475 Qz3 Qz17c Qz1d10 Qz21e5 Qz21e4 Qz1893 Qz1899 Qz189f Qz1a9 Qzde Qz127b Qz23 Qz6ad Qz1aac Qz1aad Qz473 Qz1aff Qz1bef Qz1c2b Qz21e3 Qz1d08 Qzf21 Qz18 Qz186f Qz1374 Qz136c Qz2ac Qz5d5 Qz8eb Qz31e Qz81 Qz54 Qz55 Qz1d0f Qz1ef4 Qz2476 Qz21e2 Qz1981 Qz1377 Qze3 Qz5 Qz670 Qz1010 Qz1e Qz1895 Qz8f2 Qz6ac.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Definition load_packet_reads (s:S) lower bs tx msg fence first ev rec tail:=
let sel:=fun b len=>exists p r,List.In(p,r)((ev,rec)::tail) /\relocated_segment s p b len in
let Pass:=fun x y=>packet_reservations x y bs tx msg fence first sel in
forall g,reached frame_dispatch_call s(function_body guestFn_op_sload)g ->state_frame g=state_frame s ->
forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)g site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lower<=clock z ->qbb g ev rec x ->Pass g x ->load_words x z bs tx msg fence first sel.

Theorem packet_sload input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->load_cache_head start s ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
load_packet_reads s lower bs tx msg fence first ev rec tail ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Head Nest Buf C Move Get.
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(dispatch_cache_of_head input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(dispatch_cache_frames input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached frame_dispatch_call s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u R.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }

assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
destruct(storage_load_target input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Fetch Run St Buf Fr Gap L Frames)as(((_ & Obs) & _) & _).
set(sel:=fun base len=>exists p r,List.In(p,r)((ev,rec)::tail) /\relocated_segment s p base len).
set(I:=fun x:S=>placeP x ev rec l /\
forall p,kept_class ev rec p ->w2n rec<=w2n p ->cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p)).
assert(Handler:forall g y r,reached frame_dispatch_call s(function_body guestFn_op_sload)g ->
state_frame g=state_frame s ->evaluate(function_body guestFn_op_sload,g)=(r,y) ->finish_or_error r ->load_words g y bs tx msg fence first sel /\I y).
{ intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(linked_driver_same_data s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(qbb_frame s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg & _) & Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))
by(rewrite(f_equal (@globals _ _) E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(function_body guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(intros p u At;exact(Sk p u(reached_trans _ _ _ _ _ _ Hit At))).
split.
{ refine(packet_load_body sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg (proj1(proj1(proj1(proj1 Q)))) Fr Gap Kg LoK Space Sg Order
(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg) _ Q Act Flow).
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(function_body guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit Enter) Run Body)). }
refine(proj2(sload_frame I g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg (proj1(proj1(proj1(proj1 Q)))) Fr Gap Kg LoK Space Sg Order
(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg) _ _ _ _ Q Act Flow)).
- intros x z Eq (B & W);split;[exact(placeP_data x z ev rec l Eq B)|].
intros p Cl Hi Cell;exact(cellP_data x z ev rec p _ Eq(W p Cl Hi Cell)).
- intros site f args Stack Here x body ls rt o z At (Banks & B & W) En Body Good.
split;[exact(stack_inv_q _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Banks En Body Good)|].
split;[exact(placement_stack_writer _ g ev rec l Mg Fr Gap site f args Stack Here x body ls rt o z At B En Body Good)|].
intros p Cl Hi Cell;exact(packet_stack_writer _ g ev rec p _ Mg Fr Gap Cl site f args Stack Here
x body ls rt o z At (W p Cl Hi Cell) En Body Good).
- intros x z Banks (B & W) Keys Words.
split;[exact(proj1(sload_place_record x z ev rec l Fr Gap (conj B(proj2 Banks)) Keys Words))|].
intros p Cl Hi Cell;exact(read_cell_high x z ev rec p _ Fr Gap Hi (W p Cl Hi Cell) Keys Words).
- split;[exact(placeP_data s g ev rec l (f_equal (@memory_globals _) E)(conj St Place))|].
intros p _ _ Cell;exact(cellP_data s g ev rec p _ (f_equal (@memory_globals _) E) Cell). }
pose proof(simple_place_dispatch s t ev rec l 84 ltac:(cbn;tauto) Fetch Ms Fr Gap
(fun g y r Hit E Act Flow=>proj1(proj2(Handler g y r Hit E Act Flow))) Run)as Post.
pose proof(executing_stack_floor s ev rec St)as Low.
assert(Keep:forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
refine(simple_target_cell frame_dispatch_call s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _) Fetch Ms Fr Gap Low Hand _ Run).

intros g y r Hit E Act Flow;exact(proj2(proj2(Handler g y r Hit E Act Flow))addr Clear Above Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,relocated_segment s p base len ->
forall addr,contained_word base len addr ->memory t addr=memory s addr).
{ intros p rr Member base len Seg addr Cell.
destruct C as(owns & Rt & All).
destruct(All p rr Member base len Seg)as(Own & Floor).
assert(Below:w2n addr+8<=scratchStart).
{ destruct Rt as(top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold contained_word in Cell;lia. }
destruct(below_slot s ev rec addr Fr Gap St Below)as(_ & Hand & _).
refine(simple_target_cell frame_dispatch_call s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _) Fetch Ms Fr Gap Low Hand _ Run).
intros g y r Hit E Act Flow.
destruct(Handler g y r Hit E Act Flow)as(Pass & (Sy & _) & _).
refine(below_cell y ev rec addr _ Below Sy _).
destruct(packet_reservations_frame s g bs tx msg fence first sel E owns Rt)as(Rg & Frame).
rewrite(Pass owns Rg base len addr Own (ex_intro _ p(ex_intro _ rr(conj Member Seg))) Floor Cell).
exact(Frame base len addr Own (ex_intro _ p(ex_intro _ rr(conj Member Seg))) Floor Cell). }
pose proof(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End Qz2477.

Module Qz2478.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c12 Qz1c13 Qz182f Qz1c14 Qz20c8 Qz1c15 Qz2101 Qz1c11 Qz3 Qz1d10 Qz1eef Qz188a Qz1388 Qz1a9 Qzde Qz23 Qz1aac Qz1aad Qz11ff Qzf21 Qz18 Qz2ac Qz5d5 Qz1067 Qz31e Qz81 Qz54 Qz55 Qz246a Qz1d0f Qz2477 Qz2300 Qz2302 Qz1981 Qz1377 Qze3 Qz5 Qzc08 Qz1010 Qz1e Qz159 Qzc0d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Definition load_packet_gap {F}(s:state 64 F)(frames:list(word 64*word 64)) :=
forall hp ws item,witness_storage_cache (state_frame s) hp ws item ->
apart_from (fun base len=>exists p r,List.In(p,r)frames /\relocated_segment s p base len)item.

Theorem dispatch_packet_reads input ctxt s0 k lower sys ev rec tail bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
executing_stack_state sys ev rec ->frame_record ev ->
linked_driver_memory sys bs pl rows n bo arr tx log builder msg fence first ev a b ->
sload_head_cache start (state_frame sys) bs pl rows n bo arr tx log builder msg fence first ->
recipient_cache_gap (state_frame sys)msg ->
reserved_chain sys bs tx msg fence first ((ev,rec)::tail) ->load_packet_gap sys ((ev,rec)::tail) ->
load_packet_reads sys lower bs tx msg fence first ev rec tail.
Proof.
intros D start Site U P Cut St Fr L Head Gap (owns & R0 & All) Disjoint. unfold load_packet_reads. intros h At E
x z site args bd ls rt v Lex Call En Run _ _ _. unfold load_words. intros X RX base len watch Own Pick High Cell.
pose proof Pick as(p & r & Member & Seg).
destruct(All p r Member base len Seg)as(Old & _).
pose proof R0 as(h0 & _ & _ & _ & Ptr & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Old)as(_ & SizeB & TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k sys D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(linked_driver_same_data sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
destruct(initialized_dispatch_storage_key input ctxt s0 k sys _ _ D Site At)as(block & B & Sk).
rewrite(dispatch_block_same sys h _ (proj1 Ms) At),Bs in B;injection B as <-.
assert(G:globals h=globals sys)by exact(f_equal (@globals _ _) E).

pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(lreach_code _ _ _ _ (proj1 Mh) Lex)as C.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(function_body guestFn_op_sload)h read_storage_body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }

destruct(Head kb Key)as(ws & item & Work & _ & Prefix).
destruct(proj1 Prefix)as(oldhp & _ & _ & _ & _ & Ready0).
destruct(Gap oldhp ws item Ready0)as(Low & _).
pose proof(Disjoint oldhp ws item Ready0)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite <-E in Prefix.
pose proof(cache_prefix_frame (state_frame h) h ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix ltac:(lia) Space Order eq_refl eq_refl eq_refl (fun _ _ _ _=>eq_refl))as Input.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia) Space)as Ready.
destruct(Qz1c14.sload_calls_cached h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))
Kb ltac:(lia) Space Sk Order Ready x site (strlit "get_storage") args Lex Call (or_intror eq_refl))as((Mx & Rx & (_ & Skx) & _) & Out).

pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
refine(storage_read_packet_word (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first watch v
Mx Rx' Skx Order ltac:(lia) _ _ Run).
- exists X,base,len;exact(conj (preserve_reservations_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ eq_refl X RX)
(conj Own(conj High Cell))).
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site (reached_trans _ _ _ _ _ _ At Enter) U P Cut _).
intros y Inside.
pose proof(reached_trans _ _ _ _ _ _ Enter(lreach_reached _ _ _ _ Inside))as ToY.
assert(Ph:heap_ptr_at h h0)by(unfold heap_ptr_at;rewrite G;exact Ptr).
destruct(sload_witness_floor h y h0 (proj1 Mh) Ph Bound ToY)as(top & Htop & Grow & Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(cached_key_frame x (set_locals ls(dec_clock x)) ws item bs pl rows n bo arr tx log builder msg fence first
(Out eq_refl ws item Input) Apart Order eq_refl eq_refl eq_refl (fun _ _=>eq_refl))as Layout.
destruct(cache_at_world_call (set_locals ls(dec_clock x)) y ws item bs pl rows n bo arr tx log builder msg fence first
after_storage_mark [Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter) Apart Layout Skx Order Inside (conj eq_refl eq_refl))
as(last & Heap & _ & Limit & _ & Cache).
unfold heap_ptr_at in Htop,Heap;rewrite Htop in Heap;injection Heap as <-.

split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _ (conj _ _))))));try lia.
intros u m c l (-> & ->) Hit;exact(Sep base len c l Pick Hit).
Qed.

Import Qz1b4 Qz8b1 Qzf46 Qzf Qz3d1 Qz22f1.
Definition load_packet_site {F}(start head:state 64 F) lower bs pl rows n bo arr tx log builder msg fence first (Live:state 64 F->Prop):=
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a u,state_frame a=state_frame x ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
forall ev rec tail,current_chain x ev rec tail ->reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
receipt_cache_owner a bs pl rows n bo arr tx log builder msg fence first /\load_packet_gap a ((ev,rec)::tail).
End Qz2478.

Module Qz2479.
Import Qz185f Qz185e Qz22fd Qzf0d Qzc08 Qz670.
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
Import Qz1c5b Qz2258 Qz229a Qz227b Qz228a Qzd4 Qz44f Qz184e Qzde Qz1ebf Qzd52 Qz18 Qz186f Qz81 Qz129a Qz54 Qz2333 Qze97 Qz5 Qz1010 Qz4f Qz3 Qz1 Qz31e.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* The table membership and the watched interval are needed only at
   entry. The account read preserves the same storage directory rows. *)
Definition setter_region {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb watch:=
exists X base len prior address lo items,
runtime_tables_owning s bs tx msg fence first X /\X base len /\w2n msg+176<=w2n base /\contained_word base len watch /\
(forall q,List.In q items ->apart_from X q) /\
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Definition setter_rows {F} lower (s:state 64 F)bs pl rows n bo arr tx log builder msg fence first target kb:=
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
read_indexes s bs tx /\
(exists prior address lo items,floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) /\
forall account after v,reached (function_body guestFn_set_storage) s(function_body guestFn_get_account_optional)account ->
state_frame account=state_frame s ->has_word account(strlit "addr")target ->
evaluate(function_body guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->lower<=clock after ->
forall prior address lo items,floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
floored_rows after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.


Theorem receipt_write_entry {F}(h x:state 64 F) ev cm target kb site args p ls rt v z lower
bs pl rows n bo arr tx log builder msg fence first:
let s:=set_locals ls(dec_clock x)in
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
Qz81.entry_call x(strlit "set_storage")args p ls rt ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(separated_block_account_key bs target \/created_key s bs tx msg fence first target) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
setter_rows lower s bs pl rows n bo arr tx log builder msg fence first target kb ->
receipt_write_layout s msg /\
(forall watch,setter_region s bs pl rows n bo arr tx log builder msg fence first kb watch ->
receipt_write_packet_layout s msg watch).
Proof.
intros s Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Query Run Time (Tables & Ix & Initial & Post).
destruct(located_write_entry h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
assert(ModeKey:(created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qz12bc.lookup_key s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(key_facts_of_lookup s bs tx target Ix Mode)as(T & Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb.
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
destruct Initial as(prior & address & lo & items & Rows).
exists prior,address,lo,items.
exact(Post account after rv Reach Same Arg Read (N.le_trans _ _ _ Time
(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run Read)) prior address lo items Rows).
- intros watch (X & base & len & prior & address & lo & items & RT & Own & High & CellW & Away & Rows).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb,X,base,len.
refine(conj RT(conj Own(conj High(conj CellW _)))).
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
exists prior,address,lo,items;refine(conj Away _).
exact(Post account after rv Reach Same Arg Read (N.le_trans _ _ _ Time
(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run Read)) prior address lo items Rows).
Qed.
End Qz2479.

Module Qz247a.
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
Import Qz1c5b Qz2258 Qz229a Qz2126 Qz182f Qz2402 Qz1c32 Qz105f Qz3 Qz44f Qz184e Qz1ebf Qzd52 Qz12bc Qz5d5 Qz31e Qz81 Qz129a Qz2479 Qze3 Qz1010 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* Use the same journal and storage rows at entry and after the optional
   account lookup. The key may live in the heap of a newly created frame. *)
Theorem setter_rows_from_entry input ctxt s0 k lower s bs pl rows n bo arr tx log builder msg fence first target kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_set_storage)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(separated_block_account_key bs target \/created_key s bs tx msg fence first target) ->
read_indexes s bs tx ->
(exists prior address lo items,floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) ->
setter_rows lower s bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Query Ix Initial.
pose proof Initial as(p0 & a0 & l0 & i0 & Rows).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
refine(conj Tables(conj Ix(conj Initial _))).
clear Rows.
intros account after v At Entry Arg Run Time prior address lo items Rows.
pose proof(rows_frame_step s account bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Entry Rows)as Ra.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Site At)as Hit.
pose proof(read_indexes_state_frame s account bs tx Entry Ix)as Ia.
destruct Query as[Sep|Created].
- assert(Mode:Qz12bc.lookup_key account bs tx target).
{ destruct Sep as[Early|High];[|now left].
pose proof Ra as(_ & (_ & _ & _ & _ & _ & Ta & _) & _).
exact(transfer_low_key account bs pl rows n bo arr tx log builder msg fence first target Ta Ia Early). }
destruct(key_facts_of_lookup account bs tx target Ia Mode)as(T & Bl).
exact(optional_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
D Hit U P Run Time Low B L target T Bl Arg Ra).
- pose proof(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)as Ca.
destruct(created_key_reads account bs tx msg fence first target Ca Ia)as(T & Bl).
exact(resident_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
D Hit U P Run Time Low B L target T Bl Arg Ra).
Qed.

Definition setter_input {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb :=
read_indexes x bs tx /\
exists prior address lo items,floored_rows x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Theorem setter_at_call input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_op_sstore)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
Qz81.entry_call x(strlit "set_storage")args body ls rt ->
body=function_body guestFn_set_storage ->
(separated_block_account_key bs target \/created_key x bs tx msg fence first target) ->
setter_input x bs pl rows n bo arr tx log builder msg fence first kb ->
let en:=set_locals ls(dec_clock x)in
(separated_block_account_key bs target \/created_key en bs tx msg fence first target) /\
setter_rows lower en bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Lex Here En -> Q (Ix & prior & address & lo & items & Rows) en.
assert(Query:separated_block_account_key bs target \/created_key en bs tx msg fence first target).
{ destruct Q as[A|A];[now left|right].
exact(created_key_keep x en bs tx msg fence first target (preserve_reservations_frame x en bs tx msg fence first eq_refl) A). }
split;[exact Query|].
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Visit.
refine(setter_rows_from_entry input ctxt s0 k lower en bs pl rows n bo arr tx log builder msg fence first target kb
D (Qze3.reached_trans _ _ _ _ _ _ Site Visit) U P Low B L Query (read_indexes_state_frame x en bs tx eq_refl Ix) _).
exists prior,address,lo,items.
exact(rows_frame_step x en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L eq_refl Rows).
Qed.
End Qz247a.

Module Qz247b.
Import Qzc08.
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
Import Qz1c5b Qz2258 Qz229a Qz2126 Qz182f Qz2402 Qz1c32 Qz105f Qz3 Qz44f Qz184e Qz1ebf Qzd52 Qz12bc Qz5d5 Qz31e Qz81 Qz129a Qz2479 Qze3 Qz1010 Qz1e.
Import Qz8b7 Qz2141 Qz1d09 Qz1f13 Qz1cfe Qz1c46 Qzdf7 Qz9d Qz247a Qz8f2 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* A created address and the packet reservations travel along the
   same execution. Keep the whole frame rule for later clients. *)
Definition row_guard:=word 64 ->list table_instance ->Prop.
Definition guarded_input {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb (Gd:row_guard) :=
read_indexes x bs tx /\
exists prior address lo items,Gd address items /\
floored_rows x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Definition setter_origin (F:Type):= ((state 64 F * word 64) * row_guard)%type.
Definition setter_mode {F}(x:state 64 F)bs tx msg fence first (origin:setter_origin F):=
preserves_reservations (fst(fst origin)) x bs tx msg fence first /\
(separated_block_account_key bs (snd(fst origin)) \/created_key x bs tx msg fence first (snd(fst origin))).

Lemma setter_mode_keep {F}(x y:state 64 F)bs tx msg fence first origin:
preserves_reservations x y bs tx msg fence first ->
setter_mode x bs tx msg fence first origin ->setter_mode y bs tx msg fence first origin.
Proof.
intros Pass (Before & Key).
split;[exact(preserve_reservations_trans _ _ _ _ _ _ _ _ Before Pass)|].
destruct Key as[Old|New];[now left|right].
exact(created_key_keep x y bs tx msg fence first _ Pass New).
Qed.

Section Step.
Context {F:Type}(bs pl rows:word 64)(n:word 64)(bo arr tx log:word 64)
(builder:Qz8b7.builder_region)(msg fence first kb:word 64)(origin:setter_origin F).
Local Abbreviation Input:=(fun x:state 64 F=>guarded_input x bs pl rows n bo arr tx log builder msg fence first kb (snd origin)).
Local Abbreviation Mode:=(fun x:state 64 F=>setter_mode x bs tx msg fence first origin).

Lemma setter_buffer_step (x y:state 64 F):
88<=w2n kb ->w2n kb+128<=w2n bs ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n heap_limit ->memory y a=memory x a) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52) ->
Input x ->Mode x ->Input y /\Mode y.
Proof.
intros Low Fit Order Gap After G D B W (Ix & prior & address & lo & items & OK & Rows) Query.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split;[exact(storage_buffer_indexes x y bs pl rows n bo arr tx log builder msg fence first kb
Tables Ix ltac:(lia) Order G D B W)|].
exists prior,address,lo,items;split;[exact OK|].
destruct Order as(Before & _).
destruct W as[Heap|[Early|Key]].
+ exact(operand_rows x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
ltac:(lia) After (conj G(conj D(conj B Heap))) Rows).
+ exact(evm_buffer_rows x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb
Low ltac:(lia) ltac:(lia) After G D B Early Rows).
+ exact(key_buffer_rows x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before Gap After G D B Key Rows).
- refine(setter_mode_keep x y bs tx msg fence first origin
(buffer_reservations x y kb bs pl rows n bo arr tx log builder msg fence first Tables Low Fit Order G D B _) Query).
intros a End Away Clear;destruct W as[Heap|[Early|Key]];[exact(Heap a End)|exact(Early a Away)|exact(Key a Clear)].
Qed.
End Step.
End Qz247b.

Module Qz247c.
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
Import Qz1c09 Qz1f38 Qz22f1 Qze97 Qz1850 Qzc0d Qz170d Qzc08 Qz670 Qzdf7 Qzc09 Qzc06.
Open Scope N_scope.

(* Before relocation, all cache segments end before the block record.
   The runtime group already reserves the entire band below this record. *)
Lemma receipt_cache_initial {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->cache_placed s ws bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Low Placed (hp & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & Bs & Ts &
Bl & Tx & W & Group & ND & Bounds).
pose proof(cache_regions_fit s bs ws item Low C)as Fit.
exists ws,item;split.
{ intros c len Seg;destruct(Fit c len (or_intror Seg))as(_ & _ & End);unfold segment_apart;lia. }
split;[exact Placed|];split.
{ exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(cache_regions_frame s s bs hp ws item C ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _ (proj2 Group))(conj ND _))))))))))))))).
- intros r I;destruct(proj1 Group r I)as(R & Sep);split;[exact R|].
intros b len c k [Old|Cache] Seg;[exact(Sep b len c k Old Seg)|].
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r c k Group I Seg).
specialize(Fit b len Cache);left;lia.
- intros b len [Old|Cache];[exact(Bounds b len Old)|].
specialize(Fit b len Cache);lia.
Qed.




(* Earlier growth stays valid for a subsequent freshly allocated tx. *)
Lemma receipt_cache_fresh_tx {F}(s:state 64 F)hp bs tx msg tx' msg' item:
cache_record_gaps bs tx msg item ->instance_ready s hp item ->
w2n hp<=w2n tx' ->w2n tx'+72<=w2n msg' ->cache_record_gaps bs tx' msg' item.
Proof.
intros Old Ready Floor Gap b len Seg.
split;[exact(proj1(Old b len Seg))|].
pose proof(instance_span s hp item b len Ready Seg);unfold segment_apart;lia.
Qed.
End Qz247c.

Module Qz247d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz6aa Qzd4 Qz3 Qz1 Qz4a Qzeb3 Qz18 Qzed2 Qze9a Qze9f Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz129f Qzd60 Qz8c5 Qzeed Qzebc Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem payment_runtime_delete {F}(s t:state 64 F)bs tx msg fence first (extra:word 64->N->Prop) row tab ret:
runtime_tables_owning s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->caller_table_links s ->
List.In row tx_rows ->gas_cell s tx(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
caller_table_links t.
Proof.
intros (hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Links Member Slot M T Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Group:reusable_instance_group s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
destruct(Fields row Member)as(hr & item & Hi & Si & Live).
unfold heap_ptr_at in Hi;rewrite H in Hi;injection Hi as <-.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
assert(InItem:List.In item(old++fresh)).
{ destruct(row_binding_member s tx _ _ row Tx Member)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 Live)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
now subst q. }
pose proof(runtime_delete_writes s t item hp ret (proj1 Live)(proj1 M) Arg Run)as Keep.
assert(W:forall b len x,extra b len ->contained_word b len x ->memory t x=memory s x).
{ intros b len x O C;apply Keep;intros(addr & size & Target & CellIn).
pose proof(proj2(proj1 Group item InItem)b len addr size O Target)as D.
unfold segment_apart in D;unfold contained_word in *;lia. }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(fun k I=>delete_global_read s t k ret I (proj1 M) Run)as Gl.
assert(P:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl by(cbn;auto);exact H).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;auto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;auto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
assert(Next:forall r,List.In r(old++fresh) ->truncate_row s hp r ->
exists q,table_address q=table_address r /\table_bytes q=table_bytes r /\truncate_row t hp q).
{ intros r I Tr;exists r;split;[reflexivity|split;[reflexivity|]].
destruct(classic(table_address r=table_address item))as[Eq|Ne].
- assert(E:r=item)by(exact(reusable_address_unique s hp hp r item (proj1 Tr)(proj1 Live)Eq)).
subst r;destruct(linked_member_delete s t hp item ret (proj1 Live)(proj2 Live)(proj1 M) Arg Run)as(Deleted & New).
destruct(proj1 Live)as(Base & Width & Wide & _);exact(conj(conj Base(conj Width(conj Wide Deleted)))New).
- apply(truncate_row_segments s t hp r Tr Dom Byte).
intros b len x Seg C;apply Keep;intros(addr & size & Target & CellIn).
pose proof(proj2 Group item r InItem I (not_eq_sym Ne)b len addr size Seg Target)as D.
unfold segment_apart in D;unfold contained_word in *;lia. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as <-;rewrite Tt in Tg;injection Tg as <-.
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(proj2 Tframe);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z & A & _ & Z).
exists hp,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold gas_cell in *;rewrite(proj2 Tframe);[exact Sr|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block Bin)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(reusable_address_unique s hp hp br q(proj1 Rb)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(gas_cell s bs 72=Word(table_address q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z & A & Wz & Z).
exists hp,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D & WordS);split;[now rewrite Dom|].
unfold gas_cell in *;rewrite(proj2 Bframe);[exact WordS|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz247d.

Module Qz247e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz6aa Qzd4 Qzef0 Qz4a Qzc0c Qzed2 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz129f Qzd60 Qz8c5 Qzeed Qzebc Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

(* Protect the block and transaction rows while replay mutates an inner
   storage table. The callee may grow the heap. *)
Definition payment_peer_words {F}(s t:state 64 F)bs tx (extra:word 64->N->Prop):=
forall hp old fresh,heap_ptr_at s hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
reusable_instance_group s hp extra(old++fresh) ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop /\
forall b len x,other_segments extra (old++fresh) b len ->contained_word b len x ->memory t x=memory s x.

Theorem payment_peer_links {F}(s t:state 64 F)bs tx msg fence first (extra:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->caller_table_links s ->
runtime_tables_owning t bs tx msg fence first extra ->
memaddrs t=memaddrs s ->be t=be s ->payment_peer_words s t bs tx extra ->caller_table_links t.
Proof.
intros (hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Links
(h2 & o2 & f2 & w2 & _ & _ & _ & _ & _ & _ & _ & _ & Bt & Tt & _) Dom Byte Frame.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Group:reusable_instance_group s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
destruct(Frame hp old fresh H Block Tx Group)as(stop & P & Span & Keep).
assert(W:forall b len x,extra b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

assert(Next:forall r,List.In r(old++fresh) ->truncate_row s hp r ->
exists q,table_address q=table_address r /\table_bytes q=table_bytes r /\truncate_row t stop q).
{ intros r I Tr;exists r;split;[reflexivity|split;[reflexivity|]].
apply(widen_truncate_row t hp stop r Span);apply(truncate_row_segments s t hp r Tr Dom Byte).
intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj I Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as <-;rewrite Tt in Tg;injection Tg as <-.
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(proj2 Tframe);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z & A & _ & Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold gas_cell in *;rewrite(proj2 Tframe);[exact Sr|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block Bin)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(reusable_address_unique s hp hp br q(proj1 Rb)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(gas_cell s bs 72=Word(table_address q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z & A & Wz & Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D & WordS);split;[now rewrite Dom|].
unfold gas_cell in *;rewrite(proj2 Bframe);[exact WordS|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz247e.

Module Qz247f.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd65 Qz3 Qz1 Qz156b Qz18 Qz247e Qz1432 Qze9a Qzefe Qz675 Qze9f Qze97 Qz1828 Qzf0d Qz5 Qz670 Qzc08 Qz64c Qz159 Qzc06.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation insert:=(function_body guestFn_htab_set).
Local Abbreviation del:=(function_body guestFn_htab_del).

Local Lemma ready_payment_range {F}(s:state 64 F)hp r c k:
reusable_instance_ready s hp r ->instance_segments r c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(ready_segments_below s hp r c k Row Seg)as B.
destruct Row as(Base & _ & Wide & (Min & _ & _ & _ & End & pos & next & live & slots & Lay & _)).
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold instance_segments,array_segments,table_segment in Seg;unfold sourceBase in Base;
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity,Qzc08.table_stride in *;nia.
Qed.

Definition payment_inner_operand {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first (body:prog 64):=
exists items r,inner_extended s bs pl rows n bo arr tx log builder msg fence first items /\
List.In r items /\has_word s(strlit "t")(table_address r) /\
(body=insert ->exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value).

Theorem payment_peer_write {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first body ret:
let extra:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_tables_owning s bs tx msg fence first extra ->mapped s ->
(body=insert \/body=del) ->payment_inner_operand s bs pl rows n bo arr tx log builder msg fence first body ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->payment_peer_words s t bs tx extra.
Proof.
intros extra (h & os & fs & ws & Lay) M Kind (items & r & Ext & InR & T & Args) Run hp old fresh Hp Block Tx Rows.
pose proof Lay as(H & Al & Lim & _ & _ & _ & _ & _ & _ & _ & Bo & To & _ & Group & _ & Range).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Ob:old=os).
{ apply(bound_reusable_rows_unique s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(bound_reusable_rows_unique s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
destruct(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first items r Ext InR hp old fresh ws Lay)as(Ready & Sep).
assert(Apart:apart_from(other_segments extra(old++fresh))r).
{ intros b len c k Own Seg;apply(Sep b len c k);[|exact Seg].
destruct Own as[O|(q & Q & I)];[now left|right;exists q;split;[apply in_or_app;now left|exact I]]. }
destruct Kind as[->| ->].
- destruct(Args eq_refl)as(key & value & K & V).
destruct(setter_keeps_frontier (w2n hp)s t _ M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Lim)))Run Logic.I)
as(stop & P & Span & Max).
exists stop;split;[exact P|split;[exact Span|]].
intros b len x O C.
assert(Fit:88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct O as[Own|(q & Q & Seg)];[exact(Range b len Own)|].
exact(ready_payment_range s hp q b len (proj1(proj1 Rows q Q)) Seg). }
destruct Fit as(Low & Width & Bound).
exact(reusable_set_segment s t hp r key value ret Ready Hp Lim M T K V Run b len x Low Width Bound
(proj1(apart_as_segments _ r)Apart b len O) C).
- exists hp;split.
+ unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr") ret ltac:(cbn;auto) (proj1 M) Run);exact Hp.
+ split;[lia|]. intros b len x O C;apply(runtime_delete_writes s t r hp ret Ready (proj1 M) T Run).
intros(addr & size & Target & CellIn).
pose proof(Apart b len addr size O Target)as D.
unfold segment_apart in D;unfold contained_word in *;lia.
Qed.
End Qz247f.
