From Candidate Require Import ProofBatch0126 ProofBatch0011 ProofBatch0016 ProofBatch0023 ProofBatch0097 ProofBatch0096 ProofBatch0080 ProofBatch0054 ProofBatch0000 ProofBatch0084 ProofBatch0121 ProofBatch0074 ProofBatch0035 ProofBatch0009 ProofBatch0018 ProofBatch0001 ProofBatch0062 ProofBatch0036 ProofBatch0089 ProofBatch0045 ProofBatch0055 ProofBatch0042 ProofBatch0027 ProofBatch0072 ProofBatch0014 ProofBatch0024 ProofBatch0065 ProofBatch0005 ProofBatch0124 ProofBatch0123 ProofBatch0041 ProofBatch0063 ProofBatch0051 ProofBatch0091 ProofBatch0015 ProofBatch0086 ProofBatch0059 ProofBatch0044 ProofBatch0047 ProofBatch0120 ProofBatch0102 ProofBatch0103 ProofBatch0093 ProofBatch0099 ProofBatch0094 ProofBatch0043 ProofBatch0046 ProofBatch0020 ProofBatch0013 ProofBatch0004 ProofBatch0090 ProofBatch0070 ProofBatch0087 ProofBatch0077 ProofBatch0078 ProofBatch0022 ProofBatch0088 ProofBatch0081 ProofBatch0125 ProofBatch0082 ProofBatch0073 ProofBatch0057 ProofBatch0071 ProofBatch0069 ProofBatch0092 ProofBatch0066 ProofBatch0058 ProofBatch0007 ProofBatch0053 ProofBatch0056 ProofBatch0083 ProofBatch0019 ProofBatch0006 ProofBatch0003 ProofBatch0026 ProofBatch0101 ProofBatch0116 ProofBatch0122 ProofBatch0076 ProofBatch0095 ProofBatch0100 ProofBatch0060 ProofBatch0028 ProofBatch0079 ProofBatch0037 ProofBatch0113 ProofBatch0067 ProofBatch0064 ProofBatch0085 ProofBatch0118 ProofBatch0068 ProofBatch0075 ProofBatch0052 ProofBatch0108 ProofBatch0105 ProofBatch0012 ProofBatch0061 ProofBatch0038 ProofBatch0033 ProofBatch0098 ProofBatch0049 ProofBatch0114 ProofBatch0110 ProofBatch0030 ProofBatch0034 ProofBatch0039.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module QaRZ.
Import QaoU QQ3 Qgk Qbag.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbP QaNs QaP2 Q1W Qjw QaUP Qc1 Qas QT QU Qm6 QbqR QaSR QaAp QaBd QaFE QavE Qtk Qap QdR QaT Qaq Q33 Qbu QaK Qak QaE Qi5 Qa4 QNH QwW QQ QcP Qa6 QeT Qab Qai Qbz QlH Qaf Qan QJ Qc9 Qac QbYR QbEI QbEK QafQ Qbb1 QarX QaOv QuX Qrl QbE QlY Qey Qpa QkA Qaa QN QpO Qa7 QG.
Import QcJ Qcc QZM.
Open Scope N_scope.
Import QFN QxE Qar.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_snapshot sel ws kb main sys input ctxt s0 k (en z:S) sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qgk.account_snapshot en z bs tx.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(created_key_keep en e bs tx msg fence first target
(preserve_reservations_frame en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(creator_getter_cells input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P (lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl (or_intror CeKey) Sponge Order Get ltac:(lia))as(Pass & Im & Cells & _).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:has_word x(strlit "addr")target)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(lookup_indexes_frame mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(created_key_keep e mid bs tx msg fence first target Pass CeKey)as(Al & _ & Owned).
pose proof(proj2(address_queries mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(get_account_returns_scratch e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(created_key_reads e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx & Bl).
destruct(pinned_frame cacheTag en e bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
destruct(root_getter_rows_placed input ctxt s0 k lower main sys e mid bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items target value ws item kb
D Origin Map Sys (reached_trans _ _ _ _ _ _ Sub ReadSite) U P (conj Place Rows) Before After Sponge Work (or_intror(conj Tx Bl)) eq_refl Get ltac:(lia))as(Placed & Next).
pose proof(receipt_getter_packet sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge target (or_intror(conj Tx Bl)) eq_refl Ie)as P1.
assert(Px:pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(checks_bundle cacheTag sel ws kb main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys (reached_trans _ _ _ _ _ _ Sub Post) Work Before After U P Tail ltac:(lia) Sx Floor Sponge Key
(table_resident_key_frame mid x _ _ _ _ eq_refl Bk) Ixx Px)as(Last & Snap).
split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Last)|].
pose proof(get_account_snapshot_mode input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge (proj1 Ie) target (or_intror(conj Tx Bl)) eq_refl)as Read.
exact(account_snapshot_frame en last z bs tx Frame(account_snapshot_trans en x last bs tx
(account_snapshot_frame en mid x bs tx eq_refl(account_snapshot_trans en e mid bs tx
(account_snapshot_frame en en e bs tx eq_refl(account_snapshot_start en bs tx)) Read)) Snap)). }
apply(pinned_frame cacheTag mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl).
split;[exact(proj1(P1 sel RT))|].
exists item,address,items;exact(conj Placed(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.

Theorem deploy_bundle sel ws kb main sys input ctxt s0 k (en z:S) sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
exact(proj1(deploy_snapshot sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed)).
Qed.

Lemma creation_deploy_registered sel ws kb input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Bundle & Snap) Enter Body Fl.
split;[exact(creation_deploy_live input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Q1W.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite warm_shape,alive_shape in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw & CreatedW & Iw & _).
assert(Kw:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Nw;exact K0).
assert(Aw:active_child w ev).
{ destruct(creation_setter_view s w ev (load_table(memory s)ev 168) ca M K0 Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Warm)
as(en & endw & rv & Entry & Exit & _ & _ & _ & _ & RunW).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
unfold active_child;rewrite(f_equal globals Exit:globals w=globals endw),
(htab_set_frame_keys en endw _ (proj1 Me) RunW _ (or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(creation_key_after_alive input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P (reached_trans _ _ _ _ _ _ Site Hit)(mapped_preserved _ _ _ _ Warm M) Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active & Iq & Cq & Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Call (mapped_preserved _ _ _ _ Warm M)).
destruct(deploy_after_alive ev q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(creation_gas_key q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created & K).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Q1W.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in *.
pose proof(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep x en bs tx msg fence first ca (preserve_reservations_frame x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(deploy_snapshot sel ws kb frame_dispatch_call a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D (fun p u=>dispatch_nibble_origin input ctxt s0 k a p u D Site) Site Rp Work Before After U P Body Lz Sp Lo Floor Order Addr Cx Index
(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin & Step).
exact(conj Pin(account_snapshot_trans a x z bs tx Snap
(account_snapshot_trans x en z bs tx (account_snapshot_frame x x en bs tx eq_refl(account_snapshot_start x bs tx)) Step))).
Qed.

Lemma registered_to_nonce_sites sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _).
refine(registered_to_deploy_sites cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D Work Before After U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(creation_deploy_registered sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low (path_mapped _ _ _ _ M At) Fr Gap Seed Here).
Qed.
End TrackCache.
End QaRZ.

Module QaZu.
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
Import ListNotations.
Import Qjw QatB QbSb QacD Qcn7 Qvb QaDa Q5n QE7 Qas QT QU QbbS Qal6 QaT Qak QaE QQ Qab QJ Qrl Qaa QN Qam Qha QG Qaz.
Open Scope N_scope.
Import QFN QxE Qar.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_mark_bundle (s t:S) bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->created_key s bs tx msg fence first addr ->
evaluate(function_body guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run (R & item & address & L & (Placed & Cache) & Gap & J & High & Rows & Sep).
destruct(resident_mark_created s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run)as(_ & Move & _).
split;[exact(Move sel R)|].
destruct(mark_created_layout s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(pin_floor tx cacheTag)L ws item kb addr ret
M Before After I A K Rows Cache Run)as(Next & Post).
exists item,address,L;refine(conj(conj _ Post)(conj Gap(conj J(conj High(conj Next Sep))))).
pose proof(proj1(cache_slot_below_block s ws bs item(proj1 Cache)Placed))as Base.
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;exact(resident_mark_early s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run cell ltac:(lia) Top).
Qed.



End TrackCache.
End QaZu.

Module QMW.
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
Import Qjw QiY Qas QT QU Qap Qbb QaE Qi5 QcJ QiL QQ Qa6 Qcc Qai QJ Qc9 QaRY QaRZ QaZu QxE Qrl QEF QN Qha QG Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma ordinary_world_bundle (x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem Seed.
exact(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb X x z Seed
(fun stamp=>world_bundle stamp x z hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X P T Al Span D B0 Keys Before After Mem))).
Qed.

Lemma ordinary_creation_mark_bundle (s t:S) bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->created_key s bs tx msg fence first addr ->
evaluate(function_body guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run Seed.
exact(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed
(fun stamp=>creation_mark_bundle stamp s t bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel M Before After I A K Run))).
Qed.

Lemma ordinary_attempt_nonce_bundle sel ws kb input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached QG.entry_call boot initialized_attempt_tail d ->reached initialized_attempt_tail d (function_body guestFn_increment_nonce) s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(function_body guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key R T U P Map Tbl Addr Ke Jo Sp Run End Seed.
exact(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed
(fun stamp=>attempt_nonce_bundle stamp sel ws kb input ctxt initial k d s t ca lower bs pl rows n bo arr tx log buf msg fence first ret D R T U P Map Tbl Addr Ke Jo Sp Run End))).
Qed.

Lemma ordinary_deploy_bundle sel ws kb main sys input ctxt s0 k (en z:S) sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
store_bundle en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look Seed.
exact(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb sel en z Seed
(fun stamp=>deploy_bundle stamp sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look))).
Qed.
End QMW.

Module Qao9.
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
Import Q2B QT Qdl QaE QiL QQ QdF QJR QfA Qac QuX QaPn QIC QpP Qrl QEF QBS QeB QN Qbk.
Import QMW.
Import QxE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Lemma root_bundle_head (head:T) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_structure(initial_frames head) ->beacon_packet_fields head ->
store_bundle head bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall ev rec tail,current_chain (initial_frames head) ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head) ((ev,rec)::tail).
Proof.
intros Before After Root Fields B ev rec tail Chain.
refine(store_bundle_exit (initial_frames head) bs pl rows n bo arr tx log buf msg fence first ((ev,rec)::tail) ws kb X (store_bundle_frame head (initial_frames head) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl B) _).
intros p r I b len Alloc.
pose proof(receipt_packet_start head b Root Fields ev rec tail Chain p r I b len Alloc);lia.
Qed.

Lemma snapshot_bundle (post launch en:T) hp bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
table_heap_frame post launch hp hp ->snapshot_cells post launch ->
state_frame en=state_frame launch ->
store_bundle post bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle en bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Frame (Gl & _) In Old.
apply(store_bundle_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After In).
refine(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb X post launch Old _)).
intros tag Seed.
exact(bundle_heap_frame tag post launch bs pl rows n bo arr tx log buf msg fence first ws kb X hp hp
Before After Frame (fun k _=>f_equal (fun g=>FLOOKUP g k) Gl) Seed).
Qed.
End Qao9.

Module QW3.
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
Import ListNotations.

Import Qaw Qj2 Qcx QkM QhU QhY Qas Qre QbHH QaE QaR QdF Qai Qahd Qjg Qjy QhA QJ QSd Qkf Qb5U QJJ Qqi QpP Qcp3 QaH Q4c Qam Qar QG Qad Qdo.
Import Qao9 Qrl.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Theorem storage_head_empty {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first address ws item frames:
active_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
launch_rollback_seed s tx log address ->
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->cache_placed s ws bs ->
w2n bs+80<=w2n log ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames.
Proof.
intros Active Seed W Low Place Before.
pose proof(cache_regions_fit s bs ws item Low W)as Fit.
pose proof(Fit ws 40 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Bound).
destruct(seed_rollback_live_w s bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first Active ltac:(lia) (N.le_refl _) Seed)
as(hp & os & fs & ws0 & J & Cap & Dir & Targets & Layout & Owners & Ext & Reg).
assert(Rt:runtime_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)
by(exists hp,os,fs,ws0;exact Layout).
pose proof(receipt_cache_initial s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws item W Low Place Rt)as Cache.
split;[exact Cache|].
assert(Old:forall u r,live_cache s u r ->forall c k,instance_segments r c k ->w2n c+k<=w2n bs).
{ intros u r C c k Seg.
pose proof Layout as(H & Al & Max & BT & TF & FM & MF & FH & _).
assert(Live:live_cache s ws item).
{ exists hp;refine(conj H(conj Al(conj Max(conj Low _)))).
exact(cache_regions_frame s s bs hp ws item W ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
pose proof(proj2(live_cache_unique s ws item u r Live C))as E.
subst r;exact(proj2(proj2(Fit c k (or_intror Seg)))). }
split;[intros u r C c k Seg;right;specialize(Old u r C c k Seg);lia|split].
- intros _ u r C p v I b len Rel c k Seg High.
pose proof Layout as(_ & _ & _ & BT & TF & FM & _).
specialize(Old u r C c k Seg);lia.
- exists address,(w2n tx),nil;split;[lia|split].
+ exists(n2w 0),nil;exact(conj J(conj Cap(conj Dir(conj Targets(conj Rt(conj Owners(conj Ext Reg))))))).
+ split;[apply pointer_floor_nil|intros h r H R (src & [] & _)].
Qed.

 
Definition storage_entry {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
let s:=initial_frames head in
(exists address ws item,
active_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
launch_rollback_seed s tx log address /\
witness_storage_cache s bs ws item /\sourceBase<=w2n ws /\cache_placed s ws bs) \/
(exists (old:state 64 F) ws item kb hp oldTx oldMsg address,
live_cache old ws item /\heap_ptr_at old hp /\w2n hp<=w2n tx /\
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_placed s ws bs /\cache_record_gaps bs oldTx oldMsg item /\
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) /\
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)) \/
(exists ws kb X,store_bundle head bs pl rows n bo arr tx log buf msg fence first ws kb X) \/
storage_chains bs pl rows n bo arr tx log buf msg fence first s.
End QW3.

Module QcE6.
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
Import QMt QaSE QbnD Qik QaeF QmB QE7 Qas QY Qah QnR QaT Qaq Qtm QaE Qdh QQ Qab Qct QJ QpP QaEw Qhf Qi0 QaQ QN Qam QG Qad.
Import Qyb.
Import Qcx.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem blockhash_storage_step input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 64)) ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
(exists ws item,live_cache s ws item /\live_cache t ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_ & _ & _ & ad & low & prior & _ & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key & _).
change(w2n hp<=scratchStart)in Max.
destruct(ancestor_sparse_dispatch start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia) Call)
as(St & G & Mem).
pose proof(dispatch_counter_frame s t _ M Fetch ancestor_counter Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B Below;apply Mem;[exact B|lia]).
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H).

assert(Keep:forall h os fs hot,runtime_lookup_layout s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first h os fs hot ->
runtime_lookup_layout t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first h os fs hot).
{ intros h os fs hot R;pose proof(heap_fold s hp h H(proj1 R))as Eq;subst h.
exact(ancestor_lookup_layout s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp os fs hot
R Pt A (conj(N.le_refl _)Max) ltac:(apply G;cbn;tauto) ltac:(apply G;cbn;tauto) Dom Byte W). }
refine(storage_rows_step s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ Keep _ Step).
- intros ws item Cache Place Gaps.
pose proof(cache_slot_below_block s ws bs item Cache Place)as(_ & Span).
destruct Cache as(h & H0 & A0 & Cap & L0 & R).
pose proof(heap_fold s hp h H H0)as Eq;subst h.
split.
+ exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(cache_regions_frame s t hp hp ws item R (N.le_refl _) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s) (proj1 M) eq_refl _ _ Call).
* intros c len q Seg Fit;apply W.
-- unfold contained_word,outside_ancestor in *;destruct Seg as[(-> & ->)|Seg];[lia|].
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(cache_regions_fit s hp ws item L0 R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ destruct Place as(l & u & Min & P).
pose proof P as(tab & b & i & v & c & S & Bound & _).
pose proof R as(_ & (_ & Slot) & _ & Room & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
intros;apply W;[left|];lia.
- intros address lo inner Rows.
exact(ancestor_rows s t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo inner hp old fresh warm
Before After G J Dom Byte W Lay (Keep hp old fresh warm Lay) Rows).
Qed.
End QcE6.

Module QcE7.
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
Import Q51 Qcx QmB QhY Qas QY QcQU QaH0 Qv6 Qa1J QnR Qre QoW QaE QiL QjS QbL QpP Qhf Qi0 Qnq Qbh QaH QaQ Qar Qad Qae.
Import Qyb.
Open Scope N_scope.

 
Theorem interval_registry {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first address prior hp stop:
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
memaddrs t=memaddrs s ->be t=be s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
rollback_live_p t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\
forall h r,heap_ptr_at t h ->reusable_instance_ready t h r ->registered_storage_table prior(table_address r) ->
reusable_instance_ready s hp r.
Proof.
intros (rn & L & N & Cap & Dir & Targets & (h & old & fresh & warm & Lay) & Hist & Ext & Cover)
Ptr Top Al Span Bs Ts J Log C Dom Byte Before After Keep.
pose proof(heap_fold s hp h Ptr(proj1 Lay))as E;subst h.
assert(W:rollback_live_w s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first rn prior L hp old fresh warm)
by exact(conj N(conj Cap(conj Dir(conj Targets(conj Lay(conj Hist(conj Ext Cover))))))).
assert(Post:rollback_live_w t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first rn prior L stop old fresh warm).
{ apply(rollback_w_keep s t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first rn prior L hp old fresh warm stop
Before After W Top Al Span Bs Ts J Log C Dom Byte).
intros b len x R (Low & End).
destruct(witness_regions_bounds s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first rn prior L hp old fresh warm W b len R)as(_ & _ & Bound).
apply Keep;[|lia].
pose proof Lay as(_ & _ & _ & BT & TF & _).
destruct R as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & S)]]]];try lia.
pose proof(extended_row_above_block s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm L q b len Lay Ext I S);lia. }
destruct Post as(Nt & Ct & Dt & Tt & Lt & Ht & Et & Vt).
split.
- exists rn,L;refine(conj Nt(conj Ct(conj Dt(conj Tt(conj _(conj Ht(conj Et Vt))))))).
exists stop,old,fresh,warm;exact Lt.
- intros h r P R Reg.
destruct(Cover _ Reg)as(q & I & Eq).
destruct(inner_extended_sep t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L q Et I stop old fresh warm Lt)as(Q & _).
assert(q=r)by exact(reusable_address_unique t stop h q r Q R Eq);subst q.
exact(proj1(inner_extended_sep s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L r Ext I hp old fresh warm Lay)).
Qed.

Theorem storage_interval_step {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp base:
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
heap_ptr_at s hp ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
base<=w2n bs ->(forall ws item,live_cache s ws item ->base<=w2n ws) ->
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
(reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) \/
w2n hp<=w2n b) ->
(exists ws item,live_cache s ws item /\live_cache t ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros ((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
Ptr Kh Bs Ts Dom Byte Front Work Words Ws J L C Before After Step.
pose proof Cache as(h & H & Al & Max & BaseWs & W).
pose proof(heap_fold s hp h Ptr H)as Same;subst h.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Kh;exact Ptr).
pose proof(Work ws item Cache)as Bottom.
assert(Runtime:forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
{ intros owns Own.
apply(arith_runtime s t bs tx msg fence first owns _ base Own Tables
(or_introl(message_prefix_region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)) Front Kh Bs Ts Dom Byte).
intros q P;pose proof(heap_fold s hp q Ptr P)as Eq;subst q;exact Words. }
pose proof(cache_regions_fit s hp ws item BaseWs W)as Fit.
assert(Live:live_cache t ws item).
{ exists hp;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(cache_regions_frame s t hp hp ws item W (N.le_refl _) Ws Dom Byte).
intros b len a Seg (Begin & End);specialize(Fit b len Seg);apply Words;[|lia].
destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof W as(_ & _ & _ & Span & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia. }
split;[exists ws,item;auto|split;[|exact Runtime]].
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(Runtime _ Tables)))).
destruct Place as(l & u & Min & P).
pose proof P as(tab & b & k & v & c & S & Bound & _).
pose proof W as(_ & (_ & Slot) & _ & Span & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
subst tab;destruct(Fit (table_address item) 88 (or_intror (or_introl (conj eq_refl eq_refl))))as(_ & _ & End).
intros;apply Words;lia. }
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel c k Seg New.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old & u & v & Hit & Prev)|Above].
- exact(High Old ws item Cache u v Hit b len Prev c k Seg New).
- right;pose proof(Fit c k (or_intror Seg));lia. }
destruct(interval_registry s t bs pl rows n bo arr tx log buf msg fence first address prior hp hp
R Ptr Top Al (conj(N.le_refl _)Max) Bs Ts J L C Dom Byte Before After ltac:(intros;apply Words;lia))as(Rt & Back).
exists address,lo,prior;refine(conj Low(conj Rt(conj Fl _))).
intros h r Ht Ready Registered b len c k Alloc Seg.
pose proof(Back h r Ht Ready Registered)as Rq.
pose proof Rq as(Base & Width & Wide & Contents).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide)as Bounds.
destruct Alloc as[(Res & p0 & v & Hit & Rel)|(Above & w & it & Curr & S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+ exact(Apart hp r Ptr Rq Registered b len c k (or_introl Old) Seg).
+ right;destruct(Bounds c k Seg)as(_ & _ & Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End QcE7.

Module QcE8.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa0v Qik Qcx QaeF QbDR QhY Qr8 QsA QY Qah Qav Qh3 Qdm QnR QaT Qaq Qcq Qasv QFr QQ QbO QJ QbNx QpP QN QjX QeH QG Qad Qay Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.

Theorem workspace_frame input ctxt s0 k (s t:state 64 HostMemory.HostMemory) (op:word 8) ev rec hp
bs pl rows n bo arr tx log buf msg fence first frames:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
(read_arithmetic op \/read_memory_code s (w2n op)) ->
mapped s ->guest_arenas s ->executing_stack_state s ev rec ->(read_memory_code s (w2n op) ->placed_frame_buffer s ev) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(frame_dispatch_call,s)=(None,t) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall key,List.In key table_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") /\
(forall key,List.In key QaeF.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
exists base,base<=w2n bs /\(forall ws item,live_cache s ws item ->base<=w2n ws) /\
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros D start Ms Site Kind M Arena X Buffer Fetch Fr Gap Ptr Lim Call ((ws & item & _ & (lo & hi & _ & tab & b & i & v & c & Gas & Bound & _) & Cache & _) & _).
pose proof Cache as(_ & _ & _ & _ & _ & Name & (_ & Slot) & _ & Span & _).
unfold gas_cell in Slot;rewrite Gas in Slot;injection Slot as Eq;subst tab.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(block & kb & _ & _ & Key & _).
destruct(dispatch_witness_workspace input ctxt s0 k s ws kb D Site Name Key)as((Front & _ & (digits & Origin & Room) & _) & _).
assert(Each:forall w q,live_cache s w q ->w2n ws<=w2n w).
{ intros w q Curr;destruct(live_cache_unique s ws item w q Cache Curr)as(-> & ->);lia. }
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s) (proj1 M) eq_refl _ _ Call)as Ws.
assert(Small:w2n ws<=w2n bs)by lia.
pose proof(executing_stack_floor s ev rec X)as Floor.
destruct Kind as[Ar|Mem].
- assert(Low:digit_workspace_before start ws).
{ intros d H;pose proof(heap_fold _ digits d Origin H)as Eq;subst d;exact Room. }
destruct(arithmetic_interval input ctxt s0 k s t op ws D Ms Site Ar Fetch Call Low
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Floor(conj Gap(proj1 X)))))))as(_ & Keys & _ & J & W).
split;[intros key I;apply Keys,in_or_app;now left|].
refine(conj Ws(conj J(ex_intro _ (w2n ws)(conj Small(conj Each _))))).
change(w2n heap_limit)with scratchStart in Lim;intros;apply W;lia.
- pose proof(keccak_ready_at_dispatch start s Ms (declaration_base guestAst _ s0 D) Site)as Rdy.
destruct(memory_read_interval input ctxt s0 k s t _ ev rec hp D Site Mem Rdy M Arena X (Buffer Mem) Fetch Fr Floor Gap Ptr Lim Call)as(_ & Keys & W).
pose proof(dispatch_counter_frame s t _ M Fetch (memory_route_counter s _ Mem) Call)as J.
refine(conj Keys(conj Ws(conj J(ex_intro _ (w2n ws)(conj Small(conj Each _)))))).
intros;apply W;lia.
Qed.
End QcE8.

Module Q8R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QqO Qj2 Qr8 QsA Qas Qav QhB QiZ Qh3 Qiy Qap QaT QZ Qfm Qbf QbF QcY Qih Qaj Qdl QaK Qcq Qak Qeq QaE QiL Qb1 QbA QQ QaR QcQ Qab QsZ Qai Qdv QaN Qer QFz Qjg Qjy QhA QJ Qac Qag QSd Qags QcE6 QaIY Q4j QJJ QUD QFm QtK Qqi QW3 QpP QcE7 QcE8 Qhf Qi0 Qaa QaQ QN QG QaF QbD Ql7 Qay.
Import QmD.
Import QacE Qyb.
Import Qcx.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem protected_memory input ctxt s0 k (x a u y:S) bs pl rows n bo arr tx log buf msg fence first (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
((read_arithmetic op \/read_memory_code a (w2n op)) \/w2n op=64 \/w2n op=92) ->w2n sponge_frontier<=w2n bs ->
guest_arenas a ->(forall ev,active_child a ev ->read_memory_code a (w2n op) ->placed_frame_buffer a ev) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
(exists ws item,live_cache x ws item /\live_cache y ws item) /\
storage_chains bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Kind Front Arena Buffer Fetch Call Before After (Full & Old & Owned & Order & Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _) & Pack).
pose proof(proj1 Exec)as(E & Cur & _).
assert(Cx:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l & X) & _).
assert(Ca:current_chain a ev rec tail).
{ pose proof(f_equal (@globals 64 _) Entry:globals a=globals x)as G.
unfold current_chain;rewrite G;exact(conj E(conj Cur(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Entry) Spill))). }
pose proof(xinv_data x a root stack ev rec tail l Nest (f_equal(@memory_globals _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(reserved_chain_mg x a bs tx msg fence first _ (f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry) R)as Ra.
destruct(packet_owner_frame x a bs tx msg fence first Entry Owned)as(owns & Rt & _).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & _).
pose proof(receipt_order_frame x a Entry Order)as Ord.
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
pose proof(proj1 Xa)as Sx.
specialize(Buffer ev (proj1 Ca)).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Entry (Store ev rec tail Cx))as Sa.
assert(Class:(((read_arithmetic op \/w2n op=64) \/w2n op=92) \/read_memory_code a (w2n op)))by tauto.
pose proof(packet_stack_frame x a msg Entry Old)as Floor.
pose proof(fun Q=>packet_arithmetic_keeps input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns Q
D Site Class Front Buffer Arena Fetch Ma Nest Xa Ca Rt Call Floor)as Step.
destruct(Step _ (conj(chain_regions_seed a ev rec tail Ca) Ord))as(Keep & Xu & Obs & Backward & _).
pose proof(chain_regions_exit a u ev rec tail root stack Ca Nest (proj1(proj1 Xu)) Obs)as Cu.
assert(Back:reserved_chain u bs tx msg fence first ((ev,rec)::tail) ->
forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,packet_allocations u p b len ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) /\
exists x0 y0,List.In(x0,y0)((ev,rec)::tail) /\packet_allocations a x0 b len).
{ intros _ p r I b len Rs;exact(conj Ra(Backward ev rec tail Cu p r I b len Rs)). }
assert(Both:(exists ws item,live_cache a ws item /\live_cache u ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) /\
(forall region,runtime_tables_owning a bs tx msg fence first region ->runtime_tables_owning u bs tx msg fence first region)).
{ destruct Kind as[Kind|[Block|Transient]].
2:{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Block in Fetch.
exact(blockhash_storage_step input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _
D M Site Fetch Fe (executing_stack_floor a ev rec Sx) Gap (proj1 Sx) Call Before After Sa Back). }
2:{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Transient in Fetch.
exact(tload_storage_step input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _
D M Site Fetch Fe (executing_stack_floor a ev rec Sx) Gap (proj1 Sx) Call Before After Sa Back). }
destruct(workspace_frame input ctxt s0 k a u op ev rec hp bs pl rows n bo arr tx log buf msg fence first _ D M Site Kind Ma Arena Sx Buffer Fetch Fe Gap Hp Hi Call Sa)
as(Keys & Ws & J & base & Low & Work & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(storage_interval_step a u bs pl rows n bo arr tx log buf msg fence first _ _ hp base Sa Hp
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto))
Dom Byte Low Work Words Ws
(J journal_key ltac:(cbn;tauto)) (J (strlit "journal") ltac:(cbn;tauto)) (J (strlit "journal_cap") ltac:(cbn;tauto))
Before After _).
intros C p r I b len Rs;left;exact(Back C p r I b len Rs). }
destruct Both as((ws & item & LiveA & LiveU) & Both).
split.
{ exists ws,item;change(live_cache(state_frame x)ws item /\live_cache(state_frame y)ws item).
rewrite <-Entry,End;exact(conj LiveA LiveU). }
exact(stationary_chains start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Time Nest Spill Launch Xu Obs (proj1 Both)).
Qed.

Lemma protected_same start (x y:S) bs pl rows n bo arr tx log buf msg fence first:
state_frame y=state_frame x ->clock y<=clock x ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Same Time (Full & Old & Owned & Order & Store).
intros e r rest (A & B & Ch).
rewrite(f_equal(@globals 64 _)Same:globals y=globals x)in A,B.
exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x y _ Same
(Store e r rest (conj A(conj B(spill_chain_memory y x e r _ (eq_sym(f_equal(@memory 64 _)Same))Ch))))).
Qed.

Definition placed_workspace (a:S)(op:word 8):=
read_arithmetic op \/w2n op=64 \/w2n op=92 \/
(read_memory_code a (w2n op) /\forall ev,active_child a ev ->placed_frame_buffer a ev).

Lemma workspace_cases a op:placed_workspace a op ->
((read_arithmetic op \/read_memory_code a (w2n op)) \/w2n op=64 \/w2n op=92) /\
(forall ev,active_child a ev ->read_memory_code a (w2n op) ->placed_frame_buffer a ev).
Proof.
unfold placed_workspace;intro H;split;[tauto|].
intros ev Act Mem.
destruct H as[Ar|[B|[T|(_ & Ready)]]];[| | |exact(Ready ev Act)].
- assert(Fit:w2n op<=9 \/w2n op=74).
{ destruct Ar as[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];lia. }
destruct Mem as[Eq|[(Eq & _)|[Eq|[([|] & Eq)|(Eq & _)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq & _)|[Eq|[([|] & Eq)|(Eq & _)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq & _)|[Eq|[([|] & Eq)|(Eq & _)]]]];cbn in Eq;lia.
Qed.

Section Prefix.
Context (start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=protected_driver start bs pl rows n bo arr tx log buf msg fence first.
Definition storage_remaining (Live:S->Prop):=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->state_frame y<>state_frame x ->
(cleanup_step(dec_clock x)y j ->storage_chains bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->~placed_workspace a op ->storage_chains bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

Theorem memory_transitions input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_remaining start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
storage_transitions start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At U P Front Before After Rest x y j Past On Run Next Low W Lx History Ly Old.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(classic(state_frame y=state_frame x))as[Same|Diff].
{ pose proof(protected_same start x y bs pl rows n bo arr tx log buf msg fence first Same ltac:(lia) Old)as Done.
split;intros;exact Done. }
destruct(Rest x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No.
destruct(classic(placed_workspace a op))as[Placed|R].
- destruct(workspace_cases a op Placed)as(Kind & Buffer).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(consumer_arenas start x frame_loop lower M (declaration_base _ _ _ D) U P eq_refl Visit ltac:(lia))as Arena.
exact(proj2(protected_memory input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op
D Site eq_refl End ltac:(lia) Kind Front Arena Buffer Fetch Call Before After Old)).
- exact(Other pc u op NC Pc Site Fetch Call End No R).
Qed.
End Q8R.

Module QQD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj2 Qr8 QmQ Qas Qap QaT Qfm Qbf QbF QcY Qaj QaK Qcq Qak QaO Qeq QaE Qb1 QbA QQ QaR QdF Qab Qai QaN Qer Qjg Qjy QhA QrD QJ Qac QSd QBa QmD QJJ QUD Qqi QW3 Q8R Qdx QN QG QaF.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=protected_driver start bs pl rows n bo arr tx log buf msg fence first.
Definition storage_writer_steps (Live:state 64 F->Prop):=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->state_frame y<>state_frame x ->
(cleanup_step(dec_clock x)y j ->storage_chains bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->reached driver head frame_dispatch_call a ->List.In(w2n op)packet_writers ->storage_chains bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

 
Definition storage_buffers (head:S) lower (Live:S->Prop):=
forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
lower<=clock x ->Live x ->live_history Live head x ->
forall a(op:word 8),state_frame a=state_frame x ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->read_memory_code a (w2n op) ->
forall ev,active_child a ev ->placed_frame_buffer a ev.

Theorem remaining_from_writers (start head:S) cut bs pl rows n bo arr tx log buf msg fence first Live:
mapped start ->payment_meter_origin head cut Live ->
storage_buffers head (cut+1+1) Live ->
storage_writer_steps start head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live ->
storage_remaining start head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros M Fuel Buff Writers x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(Writers x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No Rest.
assert(Time:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(QdF.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
assert(LocalSite:reached driver head frame_dispatch_call a)
by exact(reached_iteration_dispatch _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
apply(Other pc u op NC Pc Site Fetch Call End No LocalSite).
apply(packet_remaining_byte a op);[|exact No|].
- intros[[[Ar|B]|T]|Mem];apply Rest;unfold placed_workspace.
+ now left.
+ right;now left.
+ right;right;now left.
+ right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia) Lx History a op eq_refl LocalSite Fetch No Mem)].
- intros Range;exact(payment_dispatch_ranges start a x (proj1 M) Site eq_refl
(Fuel x Past On Time History a op eq_refl LocalSite Fetch (or_introl Range))).
Qed.




 
End QQD.

Module QbqY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qmi Qao8 QsF Qblb Qc5 QY Qa4f Qtk QdR QbF QaK QaO Q4w Qeq Q9H Qb1 QbA QaR Qab QJ Qaa QaH QN QAW QG QarU Qa5z.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma receipt_warm_root (head:S) bs pl rows n bo arr tx log builder msg fence first :
runtime_message_tables head bs pl rows n bo arr tx log builder msg fence first ->
(forall child,active_child head child ->child_message_links head child msg) ->
forall bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
active_warm_driver bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first head.
Proof.
intros R Links bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(ev & rec & a & b & Fr & Lo & Gap & Stack & _ & Rows & _).
exists ev,rec,a,b;exact(conj Fr(conj Lo(conj Gap(conj Stack(conj R(conj Rows(Links ev(proj1 Stack)))))))).
Qed.

Theorem receipt_warm_driver input ctxt s0 k lower head bs pl rows n bo arr tx log builder msg fence first :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
bb_aw_head start lower ->startup_cb start lower ->reached QG.entry_call start driver head ->
runtime_message_tables head bs pl rows n bo arr tx log builder msg fence first ->
(forall child,active_child head child ->child_message_links head child msg) ->
forall pre,Qb1.driver_prefix head pre ->enters_loop frame_guard pre=true ->lower<=clock pre ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first pre.
Proof.
intros D start Awh CB At R Links pre Past On Time.
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head pre Past));lia).
destruct(Awh head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & _).
pose proof(receipt_warm_root head _ _ _ _ _ _ _ _ _ _ _ _ R Links _ _ _ _ _ _ _ _ _ _ _ _ Seed)as Root.
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_driver_startup_frame start head C0 At)as(x & y & _ & Cy & Rx & Sy & Fr).
pose proof(active_warm_frame bs pl rows n bo arr tx log builder msg fence first head y (eq_sym Fr) Root)as Ly.
destruct(CB x y Rx Sy ltac:(lia) bs pl rows n bo arr tx log builder msg fence first Ly head At Fr Th)as(Fin & Oth).
apply(active_warm_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock pre) pre eq_refl).
refine(active_warm_prefix_t bs pl rows n bo arr tx log builder msg fence first head lower Mh Root Fin _ pre Past On Time).
intros s t op At' Fetch Res Run Low L.
pose proof(reached_trans _ _ _ _ _ _ At At')as Site.
destruct(classic(w2n op=231 \/w2n op=232))as[Sw|Nsw].
{ exact(extended_swap_active_warm s t(w2n op)_ _ _ _ _ _ _ _ _ _ _ _ Sw Fetch(path_mapped _ _ _ _ Mh At')L Run). }
destruct(classic(List.In(w2n op)arithmetic_warm_bytes))as[Ar|Nar].
{ exact(initialized_arithmetic_warm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site Ar Fetch L Run). }
destruct(N.eq_dec(w2n op)92)as[E|N92].
{ exact(initialized_tload_warm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)64)as[E|N64].
{ exact(leaf64 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)74)as[E|N74].
{ exact(leaf74 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)8)as[E|N8].
{ exact(leaf8 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
apply(Oth s t op At' Fetch);[|exact Res|exact Run|exact Low|exact L].
pose proof(warm_residual_member s op Res)as R0.
apply in_after_addmod;[exact R0| | |rewrite N2Nat.id;exact Nar|rewrite N2Nat.id;exact N92|rewrite N2Nat.id;exact N64|rewrite N2Nat.id;exact N74|rewrite N2Nat.id;exact N8];
intro E;apply Nsw;apply(f_equal N.of_nat)in E;rewrite N2Nat.id in E;cbn in E;tauto.
Qed.
End QbqY.

Module QWY.
Import Qrz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qaw Qmi Qao8 QsF QlA Qr8 QmQ QiY Qim Qgu QY Qav Qdm QaT Qfm Qbf QbF QcY Qaj Qak QaO Qeq QNH Qb1 QbA QQ QaR QcQ QiR Qai Qdv QaN Qer QJ QaRW QaB8 Qra QNQ QNy QLx Qaa QaH QaQ QN Qha QG QaF Qaz Qbhg Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbWY QbqY QAW Qc5 Qd5 Qjw Qq1.
Import QMx Qqa Qdl.
Definition receipt_creation_bindings {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
cleanup_step(dec_clock x)y j ->suspended_creation x ->preserves_regions x y bs tx msg fence first.
End QWY.

Module Qa8D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlA Qbe6 Qc1 QY Qiy Qyb Qdl QqL QcQ QsZ Qul Qac Qag Q4j QUD QFm QtK QIC QaQ QN Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma join_active_log (s t:S) ev rec tail l bs tx msg fence first hp more:
current_chain s ev rec tail ->packet_segments s more ->
runtime_tables_owning t bs tx msg fence first more ->
xinv ev rec tail l t ->
destruct_headers s t bs tx msg fence first ev hp ->
exists X,runtime_tables_owning t bs tx msg fence first X /\
(forall b len,more b len ->X b len) /\
forall h d c,gas_cell t ev 88=panSem.Word h ->gas_cell t h 0=panSem.Word d ->
gas_cell t h 16=panSem.Word(n2w c) ->c<dimword 64 ->w2n d<scratchStart ->X d (8*c).
Proof.
intros C Old Rt (_ & ((tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(q & data & n & cap & Slot & (Data & _ & Cap) & _ & _ & _ & _ & Room & _) & _) & _) & _)
(_ & Vector).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt q);lia).
destruct(Vector q data cap Slot Data Cap Small)as[(A & D & K)|(_ & _ & fresh & Post & Yes)].
- exists more;split;[exact Rt|split;[auto|]].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as <-;rewrite Data in Word;injection Word as <-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
apply(Old ev rec tail C ev rec (or_introl eq_refl));right;exists q,cap;auto 8.
- exists(fun b len=>more b len \/fresh b len);split.
+ exact(join_reservations t bs tx msg fence first more fresh Rt Post).
+ split;[auto|].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as <-;rewrite Data in Word;injection Word as <-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
now right.
Qed.

Theorem destruct_packet_post (s t:S) ev rec tail l root stack bs tx msg fence first hp:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->heap_ptr_at s hp ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->receipt_order s ->
preserves_regions s t bs tx msg fence first ->
destruct_headers s t bs tx msg fence first ev hp ->
rj_inv s ev rec tail l bs tx msg fence first t ->
receipt_packet_stack t msg /\packet_owner t bs tx msg fence first /\receipt_order t.
Proof.
intros C N (_ & (_ & Tl & _) & _) Ptr Floor (owns & R & Old) Order Move Headers
(Xt & (del & Dt & DC) & Obs).
pose proof Headers as(Del & Log).
pose proof R as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Back:forall b len,packet_allocations t ev b len ->
packet_allocations s ev b len \/w2n hp<=w2n b).
{ intros b len [D|(q & c & S0 & Data & Size & Small & Heap & Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A & V & Z)|(Above & _)];[left;right;exists q,c;auto 8|now right]. }
pose proof(proj1(proj1 Xt))as St.
split.
- refine(packet_survivor s t ev rec tail root stack (above_message msg) C N Tl Floor St Obs _).
intros b len Item;destruct(Back b len Item)as[A|Fresh].
+ exact(Floor ev rec tail C ev rec (or_introl eq_refl) b len A).
+ unfold above_message;lia.
- split.
+ destruct(Move owns R)as(more & Rt & Sub).
assert(P:packet_segments s more).
{ intros e c rest K p r I b len Item;exact(Sub b len (Old e c rest K p r I b len Item)). }
destruct(join_active_log s t ev rec tail l bs tx msg fence first hp more C P Rt Xt Headers)
as(X & RX & InX & Vec).
exists(fun b len=>X b len \/del b len);split.
* exact(join_reservations t bs tx msg fence first X del RX Dt).
* refine(packet_survivor s t ev rec tail root stack (fun b len=>X b len \/del b len) C N Tl _ St Obs _).
-- intros e c rest K p r I b len Item;left;exact(InX b len(P e c rest K p r I b len Item)).
-- intros b len [D|(q & c & S0 & Data & Cap & Small & Low & ->)].
++ right;exact(proj1(DC ev rec (or_introl eq_refl) b len D)).
++ left;exact(Vec q b c S0 Data Cap Small Low).
+ refine(receipt_order_advance s t ev rec tail root stack C N Tl Order St Obs _ _).
* intros Big q d A D Cap.
destruct(Log q d 1 A D Cap ltac:(reflexivity))as[(A0 & D0 & C0)|(_ & Size & _)];[exact(Big q d A0 D0 C0)|lia].
* intros b len Item;destruct(Back b len Item)as[A|Fresh];[now left|right].
intros p r I a n W;pose proof(Bounds a n (Old ev rec tail C p r (or_intror I) a n W));lia.
Qed.

Theorem destruct_packet_return (start x a u y:S) root stack ev rec tail l bs tx msg fence first hp:
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
xinv ev rec tail l a ->heap_ptr_at a hp ->
preserves_regions a u bs tx msg fence first ->
destruct_headers a u bs tx msg fence first ev hp ->
rj_inv a ev rec tail l bs tx msg fence first u ->
packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Ptr Move Headers J.
assert(C:current_chain a ev rec tail).
{ destruct Chain as(E & R & Ch).
rewrite <-(f_equal (@globals 64 _) Begin:globals a=globals x)in E,R.
exact(conj E(conj R(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Begin) Ch))). }
destruct(destruct_packet_post a u ev rec tail l root stack bs tx msg fence first hp C Nest Xa Ptr
(packet_stack_frame x a msg Begin Floor)(packet_owner_frame x a bs tx msg fence first Begin Own)
(receipt_order_frame x a Begin Order) Move Headers J)as(New & Owned & Ord).
destruct J as(Xu & _ & Obs).
split.
- refine(packet_unchanged_chain start x y ev rec tail l Full Chain Time _
(xinv_data u y root stack ev rec tail l Nest (f_equal(@memory_globals _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(state_frame y)p=memory(state_frame x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(packet_stack_frame u y msg End New)(conj(packet_owner_frame u y bs tx msg fence first End Owned)
(receipt_order_frame u y End Ord))).
Qed.
End Qa8D.

Module Qdyw.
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
Import Qpu Qa0x Qa0y QaRI QcT1 Qacl Qa8k QaSF QaBa QaLm Qb4M QbID QaAj QaFA QaNt QiY Qc1 QGm Qa5Q QjU QY QT Qah Qcm Qap QaT QZ Qih QaK Qak QaX6 QaE QQ Qa6 QcQ Qab Qai Qan QJ QaY Qac QFm Qaa Qqy QN Qha Qa7 QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem transfer_emit_vector input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reserved_log s bs tx msg fence first ev ->ample_log s ev ->
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_ptr_at s hp ->vector_post s z ev l hp bs tx msg fence first.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(lreach_reached _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

pose proof(emit_relocation_step input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.

destruct(Prefix _ (or_introl(or_introl eq_refl)))as(Tables & Cov & _).
destruct(Cov hp Hp)as(cursor & Ptr & Grow & _).
assert(Big:gas_cell s l 16<>panSem.Word(n2w 1)).
{ pose proof Packet as(tab & keys & nodes & ord & oc & size & stride & _ & _ & _ &
(q & data & count & cap & S & (V0 & V8 & V16) & _) & _).
rewrite Slot in S;injection S as <-;exact(Ample l data Slot V0). }
destruct(emitter_vector_post input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log builder msg fence first cursor
D M0 (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ev Ex Packet Slot Header After
Log Big
(fun owns Rt=>preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns Rt)))
(proj1(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))
Ptr Call)as(SlotT & Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[Prev|(Above & Rest)];[now left|right;split;[lia|exact Rest]].
Qed.

Theorem transfer_emit_headers input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reserved_log s bs tx msg fence first ev ->ample_log s ev ->
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_ptr_at s hp ->header_post s ev l hp bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(emit_site_branch h x site args At Here)as Path.
pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(top & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(hp=top)by(unfold heap_ptr_at in Hp;rewrite Ptr in Hp;now injection Hp);subst top.
pose proof(reserved_emit_layout s ev rec bs tx msg fence first hp Fr Packet Log Hp Hi ltac:(lia) ltac:(lia))as Seed.
assert(Pre:deletion_prefix s x ev tx msg).
{ split;[exact(proj1(proj2(Prefix _ (or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(deletion_cell_location s ev rec l hp tab p Packet Fr Hp Slot Pub Cell)as[Watch|(base & len & Seg & Cell0)].
- exact(proj2(proj2(Prefix p Watch))).
- exact(readable_relocated_branch input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path base len Seg p Cell0). }
destruct(deletion_emit_call input ctxt initial k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Hp ltac:(lia) ltac:(lia) Packet Seed Header
(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor)
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call Pre)as(_ & _ & Keep).
split;[|split].
- destruct Packet as(tab & keys & nodes & ord & max & size & stride & Pub & _).
exact(Keep tab Pub _ (or_intror(or_introl eq_refl))).
- intros base len (d & keys & nodes & ord & c & S0 & K & N & O & C & Rest).
destruct Packet as(tab & ok & on & oo & oc & size & stride & Pub & _ & (_ & _ & _ & _ & Roof) & _).
assert(Sz:gas_cell z ev 136=Word tab)by exact(eq_trans(Keep tab Pub _ (or_intror(or_introl eq_refl))) Pub).
rewrite Sz in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->gas_cell z tab i=gas_cell s tab i).
{ intros i Small;apply(Keep tab Pub);right;right;left.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,keys,nodes,ord,c;auto 8.
- exact(transfer_emit_vector input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp).
Qed.

Theorem transfer_deletion_headers input ctxt initial k main cursor start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reserved_log s bs tx msg fence first ev ->ample_log s ev ->
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_ptr_at s cursor ->header_post s ev l cursor bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:preserves_reservations s x bs tx msg fence first).
{ refine(before_deletion h x site args (fun u=>preserves_reservations s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(runtime_tables_heap_frame u w bs tx msg fence first owns (Pre owns Rt) Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(emit_relocation_step input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(readable_emit_branch_covered input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h u q argv A C))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s u ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).

pose proof(lreach_reached _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(saved_emitter input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ex Packet Log Header
(preserve_reservations_trans s u y _ _ _ _ _ Pre (preserve_reservations_frame u y _ _ _ _ _ eq_refl)) R). }
destruct(indexed_readable_destruct_deletion_input input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.

assert(cursor=hp)by(unfold heap_ptr_at in Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(deletion_vector_headers s h x z l ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call Slot Prev _).
refine(before_deletion h x site args (fun u=>vector_post s u ev l hp bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre.
refine(vector_post_keep s u w ev l hp bs tx msg fence first Pre _ _).
+ unfold log_header_frame,gas_cell;rewrite(f_equal fst Data:memory w=memory u);auto.
+ intros owns Rt;refine(runtime_tables_heap_frame u w bs tx msg fence first owns Rt Dm By _ _).
* intros name _;now rewrite(f_equal snd Data:globals w=globals u).
* intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path.
pose proof(readable_emit_branch_covered input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
destruct(watch_header s mid ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as(Pub & Fields).
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Fields l Slot)in Data,Size by(cbn;auto);now left.
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
refine(transfer_emit_vector input ctxt initial k main hp start s h q argv u p ls0 rt0 val w root stack ev rec tail l
bs pl rows n bo arr tx log builder msg fence first a b lower D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq A C Ent R _ Ptr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ A) C Ent)as Into.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Path))as Cut;rewrite R in Cut;exact Cut.
Qed.
End Qdyw.

Module Qbjn.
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
Import Qpu Qbe6 QcA5 QcA6 QbID QiY QGm Qc5 Qh3 Qiy QaT Qdl Qcq Qak QaX6 QaE QqL Qvf QKd QQ QcQ Qab Qai QJ QFm Qdyw Qhf QN Qha QG Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem destruct_packet_site input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev msg ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruct_fields s ev rec ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->heap_ptr_at s hp ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->receipt_order s ->
destruct_headers s t bs tx msg fence first ev hp /\rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros D start U P Site Fetch Run Time (Floor & Order & Handles) Links Target Journal
(rt & sk & rest & ll & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & a & b &
(_ & _ & (Startup & _ & Access & _) & _) &
_ & (R0 & Reads & Fields & Linked) & _) Before After Chain Nest X Hp Buf C Log O.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bs in Bs0;injection Bs0 as <-.
rewrite Ts in Ts0;injection Ts0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links))) Handles))). }
assert(Init:indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
pose proof(proj1(O ev rec tail Chain))as Big.
split.
2:{ exact(proj1(indexed_destruct_chain_complete input ctxt s0 k frame_dispatch_call s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms (reached_root _ _) Fetch B Target Order Floor Cut Init Journal Log Buf
(proj1(receipt_order_log s ev rec tail l O Chain X)) t Run)). }
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof X as(Live & (Packet & _) & _ & Slot).
refine(header_post_result s ev l hp bs tx msg fence first t Slot _).
refine(header_dispatch s ev rec l hp bs tx msg fence first frame_dispatch_call s t lower
Ms (proj1 Live) (reached_root _ _) Fetch Fr Gap (executing_stack_floor s ev rec Live) Slot Packet Cut _ Run).
intros h site name args x body ls ret v z Hit Eq Name At Here Pre En Call Bound.
change(List.In name (List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(destruct_prefix_headers input ctxt s0 k frame_dispatch_call s hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms (reached_root _ _) Fetch B Target Floor Order Cut Init Journal h site name args x body ls ret v z Hit Eq Prefix At Here En Call Bound Pre).
- exact(transfer_emit_headers input ctxt s0 k frame_dispatch_call hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Big Site U P Before After Ms (reached_root _ _) Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
- exact(transfer_deletion_headers input ctxt s0 k frame_dispatch_call hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Big Site U P Before After Ms (reached_root _ _) Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
End Qbjn.

Module QbEN.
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
Import list.
Import Qbl Qbby Qan3 QjU QyP Qel QY QT QaoL Qh3 QsY QZ Qaq QaC Qb5 QKU QakC QkO Qa4 Qlo Qlr QTM QbC QuT Qao7 Qom QuN Qa3l Qzn QQ QcP QeT Qab Q6K QeM Qan QJ Qag QlY QN Qa7 Qqd Qaz Qbv Qbfe Qao.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Definition store_clear(ev p:word 64):=
forall i,List.In i [64;72;96;192] ->p<>(ev+n2w i)%w.

Definition store_scratch {F}(s:state 64 F) ev rec l (x:state 64 F):=
qbb s ev rec x /\placeP x ev rec l /\
forall p,kept_class ev rec p ->w2n rec<=w2n p ->store_clear ev p ->
cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p).

Lemma store_scratch_keep {F}(s x z:state 64 F) ev rec l:
frame_record ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->
qbb s ev rec z ->
(forall p,w2n rec<=w2n p ->store_clear ev p ->memory z p=memory x p) ->
store_scratch s ev rec l z.
Proof.
intros Fr Gap (_ & (_ & Bank & Handle) & Cells) Q Keep.
pose proof(proj1(proj1 Q))as St.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Symbol:forall i,List.In i [8;88;232] ->gas_cell z ev i=gas_cell x ev i).
{ intros i K;unfold gas_cell;apply Keep.
- rewrite Off by(cbn in K;intuition lia);cbn in K;intuition lia.
- intros j J Eq;apply(f_equal (@w2n 64))in Eq.
rewrite !Off in Eq by(cbn in K,J;intuition lia);cbn in K,J;intuition lia. }
split;[exact Q|];split.
- split;[exact St|];split.
+ intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Bank base cap B C).
+ rewrite Symbol by(cbn;auto);exact Handle.
- intros p Cl Hi Clear Init.
destruct(Cells p Cl Hi Clear Init)as(_ & Away & Eq).
split;[exact St|split].
+ intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Away base cap B C).
+ exact(eq_trans(Keep p Hi Clear)Eq).
Qed.

Lemma store_scratch_high {F}(s x z:state 64 F) ev rec l:
frame_record ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->
(forall k,List.In k QKU.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall p,w2n rec<=w2n p ->memory z p=memory x p) ->
store_scratch s ev rec l z.
Proof.
intros Fr Gap X Keys Words.
exact(store_scratch_keep s x z ev rec l Fr Gap X
(high_keys_banks s x z ev rec Fr Gap Keys Words (proj1(proj1 X))(proj2(proj1 X)))
(fun p H _=>Words p H)).
Qed.

Lemma store_scratch_lexical {F}(s t o:state 64 F) ev rec stmt r writers l:
checked_extra_effects refund96(create_direct writers) stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s(store_scratch o ev rec l)site f args) ->
store_scratch o ev rec l s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->store_scratch o ev rec l t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=store_scratch o ev rec l).
assert(Data:forall x y,memory_globals y=memory_globals x ->Q x ->Q y).
{ intros x y Eq (B & Pl & Cells).
split;[exact(qbb_data o x y ev rec Eq B)|split;[exact(placeP_data x y ev rec l Eq Pl)|]].
intros p Cl Hi Clear Init;exact(cellP_data x y ev rec p _ Eq (Cells p Cl Hi Clear Init)). }
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(Data x y E)).

assert(Calls:forall site f args,writes_or_reads(create_direct writers)f=true ->calls_here site f args ->preserves_lexical_invocation stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold create_direct in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
split;[exact(stack_inv_q stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
destruct Ptr as(Pl & Cells).
split;[exact(placement_stack_writer stmt s ev rec l M Fr Gap site f args Se Here x b ls rt r0 z At Pl En Body Fl)|].
intros p Cl Hi Clear Init.
exact(packet_stack_writer stmt s ev rec p _ M Fr Gap Cl site f args Se Here x b ls rt r0 z At (Cells p Cl Hi Clear Init) En Body Fl).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
refine(store_scratch_keep o x z ev rec l Fr Gap (conj Ix Ptr) (charge_inv_q stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl) _).
intros addr _ Clear.
assert(Away:forall i,List.In i [64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)QTM.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(slot3_body_keep(set_locals ls(dec_clock x))z ev _ state_charge_leaves r0(proj1 Mx)Ev
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
refine(store_scratch_keep o x z ev rec l Fr Gap (conj Ix Ptr) (credit_inv_light stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl) _).
intros addr _ Clear.
assert(Away:forall i,List.In i [64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)QTM.credit_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(slot3_body_keep(set_locals ls(dec_clock x))z ev _ [strlit "min"] r0(proj1 Mx)Ev
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }

refine(lexical_phrase_check stmt s Q Data (fun p=>refund96 p || arithmetic_read_only(arithmetic_reader 5)p) _ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
refine(store_scratch_keep o x z ev rec l Fr Gap Ix
(proj1(refund96_keep x z o ev rec _ _ r0 (ev+n2w 112)%w (or_introl eq_refl) Sp Fr Gap (proj1 Ix) Body Fl)) _).
intros addr _ Clear.
pose proof(proj1(proj1(proj1(proj1(proj1 Ix)))))as Ev.
lazymatch type of Body with evaluate(panLang.Store ?a ?e,x)=_ =>
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Fl;contradiction)
end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sp Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body))).
apply Clear;cbn in In|-*;tauto.
Qed.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Theorem store_scratch_body {F}(s h t:state 64 F) ev rec kb bs lower r l:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
table_store_frames s h ev rec lower ->
store_scratch s ev rec l h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->store_scratch s ev rec l t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(store_scratch_lexical h t s ev rec _ r store_writers l store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold store_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (W & Ptr) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
destruct(storage_key_around guestFn_op_sstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
refine(store_scratch_high s x z ev rec l Fr Gap (conj W Ptr) _ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At (W & Ptr) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
refine(store_scratch_high s x z ev rec l Fr Gap (conj W Ptr) _ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ Floor A)))).
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f storage_table_writers)by(unfold storage_table_writers;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G & Words).
exact(store_scratch_high s x z ev rec l Fr Gap (conj W Ptr) G Words).
Qed.
End QbEN.

Module Qboq.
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
Import QlA Qamj Qbdo QI1 QT QBA QajR QhB Qh3 Qiy QaT QZ Qaq Qih Qcq Qak Qtm QSC Qa4 Qlo QuN Qa3l Qef QQ QcP QcQ Qpg Qab Qai QJ Qac Qag Qa8x QbS0 QaI0 QaCx QceK QbEN QadO Qhf Qi0 Qaa QN Qam QG Qaz Qbv QvH.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem packet_sstore input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock t ->store_memory lower s ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
store_table_duties start lower s ev rec msg ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,relocated_segment s p base len ->
forall watch,contained_word base len watch ->packet_store_sites s lower ev rec msg watch) ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Memory Nest Buf C Move Tables Extra.
pose proof X as(St & (Act & _) & Place).
pose proof(store_sites_warm input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
change(w2n hp<=scratchStart) in Lim.
assert(Handler:forall h y r,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->
finish_or_error r ->store_scratch s ev rec l y).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(function_body guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal (@globals _ _) E:globals h=globals s)).
refine(store_scratch_body s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia) ltac:(lia) All (Frames h At E) _ Body Flow ltac:(lia)).
split;[exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l (f_equal (@memory_globals _) E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _ (f_equal (@memory_globals _) E) Cell). }
destruct(store_dispatch_handler s t ev rec Fetch Ms Fr Gap St Buf
(fun h At E _ _ y r Body Flow=>proj1(Handler h y r At E Body Flow)) Run)as((_ & Obs) & _).
pose proof(routed_place_dispatch s t ev rec l 85 _ _ sstore_route sstore_fn Fetch Ms Fr Gap
(fun h y r At E Body Flow=>proj1(proj2(Handler h y r At E Body Flow))) Run)as Post.
assert(Keep:forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
assert(Safe:store_clear ev addr).
{ intros i I Eq;apply(f_equal (@w2n 64))in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
rewrite Off in Eq by(cbn in I;intuition lia).
destruct(active_cell_shape_hp s ev rec hp addr(full_pair s ev rec Act)Fr Hp A)as[Low|[Mid|[->| ->]]];
rewrite ?Off in Eq by lia;cbn in I;intuition lia. }
refine(routed_target_cell frame_dispatch_call s s t ev rec 85 _ _ _ sstore_route sstore_fn
(reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros h y r At E Body Flow;exact(proj2(proj2(Handler h y r At E Body Flow))addr Clear Above Safe Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,relocated_segment s p base len ->
forall addr,contained_word base len addr ->memory t addr=memory s addr).
{ intros p r Member base len Seg addr Cell.
refine(store_dispatch_packets input ctxt s0 k s t ev rec tail lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Site Fetch Run Time St Buf Fr Gap L C Memory p r Member base len Seg addr Cell _).
refine(packet_calls_from_layout input ctxt s0 k lower s ev rec msg addr D Site U P _
(packet_duties_from_reads start s lower ev rec msg addr Tables (Extra p r Member base len Seg addr Cell))).
rewrite Run;exact Time. }
pose proof(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End Qboq.

Module Qbor.
Import QpJ QFl Qhq QaPk Qar.
Import Qom Qbaa QT Qan Qa7.
Import QayF.
Import Qa8D Qbjn QFm QQJ QUi QxZ QQ2 QsZ Qmi QKd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy QiY Qc1 QaT QbF Qdl QaK Qcq Qak Qb1 QbA QQ QaR QcQ Qab Qai QJ Qac QazH Qra QmD QNY Qnh QavD QJJ Qboq Qa8x QMx QaAR QOt Qqa Qrz Qavj QavY Qhf Qi0 QaQ QN Qam QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma packet_store_at_edges input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->payment_light_sites start lower ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->forall a,state_frame a=state_frame x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,runtime_tables_owning x bs tx msg fence first owns /\receipt_root_query head msg owns) ->
target_edges start head lower bs tx msg fence first (payment_history Live head) pl rows n bo arr log builder ->
let Aux:=fun x=>payment_key_stack bs tx msg fence first x /\target_stack head bs msg x in
packet_store_step start head lower bs tx msg fence first Live Aux.
Proof.
intros D start U P At Sites RootAt Heap Edges Aux x y j Past On Run Next Lx H Ly Cut W Bank Full Floor Own Res Logs
(Keys & Targets) pc u b a Pc Site Fetch Other Body End Here Bound NC EndFull No Writer Move Copy root stack ev rec tail l Nest Chain X Buf Order.
pose proof(history_next Live head x y H Past On Run Lx (fun _=>Ly))as Hy.
assert(Test:target_writer a b).
{ split;[split;[exact No|unfold payment_read_byte;tauto]|exact Writer]. }
pose proof(Edges x y j Past On Run Next (conj Lx H)(conj Ly Hy) Cut W Bank Keys Targets
pc u b (conj NC(conj Pc EndFull)) Here Fetch Test Body ev rec tail Chain)as StoreCalls.
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[I _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Entry.
assert(TimeX:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia).
destruct(RootAt x Past On TimeX Lx a eq_refl)as(Tables & FloorR & LeftJ & RightJ & ActWarm & IxLive & CallerLinks & Jname & Jcap).
destruct(Heap x Lx)as(owns & RuntimeAtX & RootQuery).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(receipt_origin_readable head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(target_from_stack head bs msg x ev rec tail Targets Chain Missing). }
pose proof ActWarm as(e & r & aa & ak & _ & _ & _ & L).
pose proof L as((E & R & _ ) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof(proj1(proj1 X))as(_ & R0 & _).
rewrite R0 in R;injection R as <-.
assert(Eq:state_frame a=state_frame x)by reflexivity.
assert(C:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(region & Rt & All).
exists region;split;[exact(preserve_reservations_frame x a bs tx msg fence first Eq region Rt)|].
intros p rr I base len Item;apply(All p rr I base len).
change(relocated_segment (state_frame x)p base len);rewrite <-Eq;exact Item. }
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Eq;exact Buf).

split.
2:{ intro Byte.
pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch Byte ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site (handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
pose proof(active_warm_frame bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Entry)
as(_ & Links & W1 & W2).
pose proof Tables as(hp & _ & _ & _ & Ptr & _).
assert(Ca:current_chain a ev rec tail).
{ destruct Chain as(Ev & Cur & Ch);exact(conj Ev(conj Cur(spill_chain_memory x a ev rec _ eq_refl Ch))). }
destruct(destruct_packet_site input ctxt s0 k a u ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp
D U P Site Fa Body Bound CallLayout Links (readable_target_frame bs tx msg fence first x a ev eq_refl Target)
Jname Fields255 LeftJ RightJ Ca Nest X Ptr Ba C
(reserved_log_transfer x a bs tx msg fence first ev Eq (Logs ev rec tail Chain ev rec (or_introl eq_refl)))
(receipt_order_frame x a Eq Order))as(Headers & J).
refine(destruct_packet_return start x a u y root stack ev rec tail l bs tx msg fence first hp Eq End _
Chain Nest Full Floor Own Order X Ptr Move Headers J).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia. }
intro WriteOp.
destruct(StoreCalls WriteOp)as(Source & Protect).
pose proof(Protect C)as Clear.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(dispatch_store_duties input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) U P (path_mapped _ _ _ _ M Site)
FloorR LeftJ RightJ
(store_driver_from_source input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive CallerLinks
(readable_target_frame bs tx msg fence first x a ev eq_refl Target) U P (path_mapped _ _ _ _ M Site)
Jname ltac:(rewrite Body;exact Bound) Source))as Duties.

refine(packet_sstore input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fa Body X Fr Gap (proj2 L) U P Bound Cells Nest Ba C Move
(handler_table_duties input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;exact Bound)
(path_mapped _ _ _ _ M Site) (ordinary_store_duties start lower a ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail)) Duties))
_).
intros p r I base len Rel watch Cell.
refine(store_sites_with_original a lower ev rec msg watch
(packet_at_original input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first ((ev,rec)::tail)
D Site ActWarm (proj1 Source) C Clear p r I base len Rel watch Cell)
_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH) site args x' body ls rt v z Lex Call Q En Run' Time') watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard C p r I base len Rel)as Away.
destruct C as(owns0 & RT & Above).
destruct(Above p r I base len Rel)as(Own0 & High).
exists (watched_region base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(runtime_table_restriction a bs tx msg fence first owns0 _ _ RT).
intros b0 n0 (-> & ->);exact Own0.
- refine(conj (conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(rows_frame_step x' (set_locals ls(dec_clock x')) bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
LeftJ RightJ eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(readable_target_frame bs tx msg fence first x a ev eq_refl Target)as Ta.
destruct(dispatch_store_seed input ctxt s0 k a h ev bs pl rows n bo arr tx log builder msg fence first
D Site AtH EqH (proj1(proj1 Entry)) ActWarm IxLive Ta (proj1 Source))
as(_ & kb & cm & target & _ & _ & Kb & _ & _ & PtrH & CellH & _).
exact(proj2(store_row_calls_from_reads input ctxt s0 k lower a ev bs pl rows n bo arr tx log builder msg fence first (write_guard a bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive CallerLinks Ta U P ltac:(rewrite Body;exact Bound)
(path_mapped _ _ _ _ M Site) Jname Source
h AtH EqH kb cm target Kb PtrH CellH site (strlit "get_storage") args x' body ls rt v z
(or_intror(or_intror eq_refl)) Lex Call En Run' Time') eq_refl watch).
Qed.
End Qbor.

Module QbqZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi QRH Qc1 QaT QbF Qdl QaK Qcq Qb1 QbA Qai QJ Qac Qkf QavZ QaHv QJJ QcEd Qhf Qi0 QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma packet_load_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a,state_frame a=state_frame x ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a) ->
load_packet_site start head lower bs pl rows n bo arr tx log builder msg fence first Live ->
packet_stationary_step start head lower bs tx msg fence first Live (fun v=>v=84).
Proof.
intros D start U P Tables LoadAt x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(e & r & aa & ak & Fr & _ & Gap & L).
pose proof L as((E & R & _ ) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.

pose proof(proj1(proj1 X))as(_ & R0 & _).
rewrite R0 in R;injection R as <-.
unfold w2w in Fetch;change(w2n op=84)in Byte;rewrite Byte in Fetch.
assert(C:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & Rt & All).
exists owns;split;[exact(preserve_reservations_frame x a bs tx msg fence first Eq owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(relocated_segment (state_frame x)p b len);rewrite <-Eq;exact Item. }
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Eq;exact Buf).

destruct(LoadAt x Prefix On TimeX LiveX a u Eq Site Fetch Run Time ev rec tail Chain C)as(Owner & Apart).
destruct(receipt_load_from_owner input ctxt s0 k a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D Site (proj2 L) Owner)as(Head & Recipient).
refine(packet_sload input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fetch Run X Fr Gap (proj2 L) U P Time Head Nest Ba C Move _).
refine(dispatch_packet_reads input ctxt s0 k lower a ev rec tail bs pl rows n bo arr tx log builder msg fence first aa ak
D Site U P _ (proj1 X) Fr (proj2 L) _ Recipient C Apart).
- rewrite Run;exact Time.
- intros kb K.
destruct(receipt_cache_at_dispatch input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site Owner K)
as(_ & ws & item & _ & Work & _ & _ & _ & Pre & Sep).
exists ws,item;exact(conj Work(conj Sep(cache_frame_eq a (state_frame a) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre))).
Qed.
End QbqZ.

Module QbYS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QsE QdZ Qbl QJb Qan3 QbeU QaEp QaRB QHO QaLZ QT QiD Qh3 Qdm Qsj QBz Qvv QAu QaT QZ Qaq QKU QaE Qa4 Qqn Qlr QQ Qa6 QPs QbO QlY QaH QN Qa7 Qaz Qug Qbv Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

 
Lemma high_bank_only {F}(h x z:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
bank_words h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
bank_words h z ev rec.
Proof.
intros Fr Gap (Live & Obs) Keys Words.
pose proof(executing_stack_floor x ev rec Live)as Lo.
split;[exact(executing_stack_high_keys x z ev rec Fr Gap Keys (fun a A=>Words a (N.le_trans _ _ _ Lo A)) Live)|].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(executing_stack_floor x ev rec Live)as Floor.
destruct A as[[(off & Small & ->)|Hi] _];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Theorem tstore_banked_only {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
executing_stack_state h ev rec ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
bank_words h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(checked_lexical_exit (function_body guestFn_op_tstore) h (fun x=>bank_words h x ev rec)
(fun x y H _ _ W=>bank_words_data h x y ev rec H W) tstore_allowed _ M tstore_checked r t
(conj Live(fun _ _=>eq_refl)) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At Bank En Body Flow.
exact(banked_stack_invocation _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(bank_words_data h x z ev rec D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(high_bank_only h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(high_bank_only h x z ev rec Fr Gap W).
+ exact(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.

Theorem tstore_dispatch_banked_only {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first kb:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP guest_table(strlit "op_tstore")=Some([],(function_body guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 93)))).
pose proof(rt_same s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(n2w 93))=(r,z) ->finish_or_error r ->
bank_words s z ev rec).
{ intros z r Step Good.
refine(nullary_catalog_dispatch (dispatch_entry s(n2w 93)) z _ _ _
(fun x=>bank_words s x ev rec) r tstore_route
(nullary_lookup _ _ Fn) eq_refl Ms _ _ Step Good).
- intros x y Eq B;exact(bank_words_data s x y ev rec Eq B).
- intros y o Body Flow.
exact(tstore_banked_only h y bs pl rows n bo arr tx log builder msg fence first ev rec kb o
Ms Ready (proj1(proj1 Live)) Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
exact(frame_call_banked s t ev rec _ Fetch Ms Fr Gap Action Run).
Qed.
End QbYS.

Module QcE9.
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
Import QlA Qamj Qbdo QbSO QBA QhB Qh3 Qdm Qiy QBz Qvv QAu QaT Qaq Qcq Qak Qtm QSC QaE Qlo QQ QcQ QbO Qpg Qab QJ Qg2 Qag QadO QbYS Qhf Qi0 QaH QN Qam QG Qae.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

 
Theorem packet_tstore input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment s p b len ->
forall x,contained_word b len x ->memory t x=memory s x) ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move Heap.
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & Hp & _ & Lim & BFit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(executing_stack_floor s ev rec St)as Low.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
destruct(tstore_dispatch_placement s t ev rec l bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap (conj(conj St Place)Buf) R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(Post & _).
destruct(tstore_dispatch_banked_only s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap St R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(_ & Obs).
assert(Keep:forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
refine(simple_target_cell _ start s t ev rec 93 _ ltac:(cbn;tauto) Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(runtime_msg_state_frame s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(Hst:executing_stack_state h ev rec)by exact(executing_stack_data s h ev rec (f_equal (@memory_globals _) E) St).
rewrite <-(f_equal (@memory _ _) E:memory h=memory s).
refine(transient_target_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit) Ready (proj1(proj1 Hst)) Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia) Clear _ _);try now rewrite G.
- rewrite(f_equal (@memory _ _) E:memory h=memory s);exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _) E) Live).
- now left. }
pose proof(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End QcE9.

Module QcFa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import alignment.
Import Qaw Qfy QbP Qbl QaA Qc1 Qa1N QaKD Qdy QT QQQ Qod Qavw QcS Qsj QB2 QnR QsY Qvv Qaq Qlu QkO QaE Qa4 QQ Qa6 QeT Qat QpR QeM Qyp Qhk Qan QJ Qac Qaro QaH QaQ QN Qam QqF Qa7 Qaz Qbv QaJ Qad Qau Q7b Qae.
Import Quj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Local Example journal_parameters:
sget(Qhk.params(strlit "jset"))(strlit "key")=Some One /\
sget(Qhk.params(strlit "jset"))(strlit "value")=Some One /\
sget(Qhk.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:
state_frame y=state_frame x ->journal_word x bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros Eq (owns & b & n & R & Rest).
exists owns,b,n;exact(conj(preserve_reservations_frame x y bs tx msg fence first Eq owns R)Rest).
Qed.

Theorem owner_jcall_packet {F}(u t:state 64 F) g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:
owner_jcall u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M & Ru & _ & J & Cap & Ts & row & rest & Row & ->) Before After Hg En Run Item.
destruct(jrow_entry u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab & T & Slot).
pose proof(QqF.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
set(s:=set_locals ls(dec_clock u))in *.
assert(Ms:mapped s)by(destruct M as(C & D);split;[exact C|exact D]).
pose proof(rt_same u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk & Sv & Dk).
destruct Hg as[->| ->].
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En QB2.jset_lookup)as ->.
destruct(So _ _ Sk)as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] & V & Shv);try discriminate Shv.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr
Ms Rs Before After J Cap Row Slot T K V (reached_root _ s) Run (packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En QB2.jdel_lookup)as ->.
destruct(So _ _ Dk)as([[key]| |] & K & Sh);try discriminate Sh.
exact(packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr
Ms Rs Before After J Cap Row Slot T K (reached_root _ s) Run (packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem transient_journal_packet {F}(e u:state 64 F) q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(function_body guestFn_set_transient_storage)e q u ->calls_here q g args ->g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(set_transient_jcall e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:evm_quiet_fn g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return u t g args b ls rt r (proj1(proj1 Owner)) Quiet Enter Run Flow)
as(ret & ->).
exact(owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr
Owner Before After Kind Enter Run Item).
Qed.
Definition journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=
forall u t g args ret,
lreach transient_body e (panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.

Lemma transient_packet_tail {F}(e:state 64 F) bs pl rows n bo arr tx log builder msg fence first addr:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
exact(transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr
M R Before After J Cap Sk Order So L (conj eq_refl eq_refl) Kind En Body Logic.I Item).
Qed.

Theorem transient_packet_word {F}(e t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret a:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
journal_word e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(transient_packet_tail e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
destruct Item as(owns & base & len & Rt & O & High & Cell).
pose proof Rt as(hh & _ & _ & _ & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(E:hh=h)by(unfold heap_ptr_at in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n(block_key_address bs)+52<=w2n a /\w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold contained_word in Cell;destruct High as[H|[H _]];destruct Order;lia. }
assert(Past:w2n(block_key_address bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(QkO.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & Be2 & _).
pose proof(combine_runtime_regions e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/message_table_regions bs pl rows n bo arr tx log builder fence first p k).
assert(R2:runtime_tables_owning x2 bs tx msg fence first wide).
{ refine(owning_storage_key_frame e x2 bs tx msg fence first wide Both _ (proj1 Order)(proj2 Order) _ _ _ _).
- right;left;apply Qfy.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:journal_word x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite <-Same.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(store_eval_frame _ _ _ _ E5)as(_ & G5 & _ & Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[lia|].
change(w2n h+8*4<dimword 64);rewrite limit_val in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4' & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:runtime_tables_owning x5 bs tx msg fence first wide).
{ refine(reserved_tables_across_older_frame x2 x5 bs tx msg fence first h (heap_next h (n2w 32)) wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold heap_ptr_at;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:journal_word x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl) Rest Item5)(Keep a (proj2 Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem tstore_site_packet {F}(h y t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->finish_or_error r ->
journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(tstore_transient_entry h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(QqF.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
exact(transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr
Mc (rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq) Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk) Order So Run (packet_word_frame y (set_locals ls(dec_clock y)) bs tx log msg fence first addr eq_refl Item)).
Qed.
End QcFa.

Module QcFb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qaw QamK QT QuM Qvv QZ Qaq Qjq QQ QlH Qan QJ Qaro QkA QN Qa7 Qad.
Import Quj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Theorem tstore_packet_entry {F}(h y:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
w2n kb+32<=w2n bs ->journal_word h bs tx log msg fence first addr ->
journal_word y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit (owns & base & len & R & Item & Floor & Cell).
pose proof(proj1 M)as C;pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->tstore_side ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S & _) Q;subst a;rewrite frame_slot_offset in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[function_body guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[calls_here]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x1 & E1 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1 & G1 & D1 & B1 & C1 & _).
assert(C1':code x1=guest_table)by(rewrite C1;exact C).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Run2 & _ & _ & L)];[nc E0 Hc|].
destruct(pop_call x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2 & D2 & B2 & C2 & M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=guest_table)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & _ & _ & L)];[nc E0 Hc|].
destruct(pop_call x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3 & D3 & B3 & C3 & M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=guest_table)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x4 & E4 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(charge_call x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4 & D4 & B4 & C4 & L4 & M4).
assert(Cx4:code x4=guest_table)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v5 & Ev5 & _ & L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(u256_call x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6 & D6 & B6 & C6 & L6 & M6).
assert(Cx6:code x6=guest_table)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v7 & _ & _ & L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x8 & _ & L)]];[nc E0 Hc| |exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
refine(arith_runtime2 h x7 bs tx msg fence first owns _ (w2n bs) R Tables Prefix (N.le_refl _) _ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top & _ & _ & _ & H & _ & Cap & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:tstore_side ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite (M6 a (proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a (Off 64 a ltac:(lia) Side)(Off 184 a ltac:(lia) Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia) Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia) Side)).
rewrite M1;reflexivity.
Qed.
End QcFb.

Module QauH.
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
Import QdZ Qbl QlA QJb QaO3 Qan3 QaEp QaRB QT QBA QfD QhB Qh3 Qdm Qiy QBz Qvv QAu QaT Qaq QKU Qcq Qak Qtm QSC QaE Qa4 Qlo Qlr QQ Qa6 QcQ QPs QbO Qpg Qab QJ Qg2 Qag Qaro QcE9 Q7Y QadO QcFa QcFb QlY Qhf QaH QN Qam Qa7 QG Qqd Qaz Qbv Qae.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Theorem transient_packet_body {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
scratchStart<=w2n rec ->executing_stack_state h ev rec ->
evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
w2n kb+32<=w2n bs ->
kept_class ev rec addr ->cellP h ev rec addr(memory h addr) ->
journal_word h bs tx log msg fence first addr ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & Top & FitM & _).
assert(Bounds:w2n bs<=w2n addr /\w2n addr+8<=scratchStart).
{ destruct Mode as(owns & base & len & (top & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O & High & Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold contained_word in Cell;destruct High as[H|[H _]];destruct Order;lia. }
destruct Bounds as(AfterMsg & LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At Current En Body Flow.
exact(packet_stack_writer _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(executing_stack_high_keys x z ev rec Fr Gap ltac:(intros;now rewrite G) High (proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(Words addr (or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a (N.le_trans _ _ _ Lo Addr)). }
pose proof(executing_stack_high_keys x z ev rec Fr Gap
(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body) High (proj1 Current))as Stack.
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow
(tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem transient_packet_observe input ctxt s0 k (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->
frame_record ev ->w2n rec+104<=w2n ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & BFit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(executing_stack_floor s ev rec St)as Low.
assert(Cells:kept_class ev rec addr /\handler_outside ev rec addr /\cellP s ev rec addr(memory s addr)).
{ apply below_slot;[exact Fr|exact Gap|exact St|].
destruct Mode as(owns & base & len & (top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O & High & Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Bound;unfold contained_word in Cell;lia. }
destruct Cells as(Clear & Hand & Live).
refine(simple_target_cell _ start s t ev rec 93 _ ltac:(cbn;tauto) Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(runtime_msg_state_frame s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(Hst:executing_stack_state h ev rec)by exact(executing_stack_data s h ev rec (f_equal (@memory_globals _) E) St).
rewrite <-(f_equal (@memory _ _) E:memory h=memory s).
refine(transient_packet_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit) Ready (proj1(proj1 Hst)) Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia) Clear _ _);try now rewrite G.
- rewrite(f_equal (@memory _ _) E:memory h=memory s);exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _) E) Live).
- exact(packet_word_frame s h bs tx log msg fence first addr E Mode).
Qed.
Theorem packet_tstore_ready input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move.
refine(packet_tstore input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move _).
intros p r I b len Dseg addr Cell.
destruct C as(owns & Rt & All).
destruct(All p r I b len Dseg)as(O & Floor).
refine(transient_packet_observe input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first addr
D Site Fetch Run (proj1 X) Fr Gap R Before After J Cap _).
exists owns,b,len;exact(conj Rt(conj O(conj (or_introl Floor) Cell))).
Qed.
End QauH.

Module QbJm.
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

Import QMj Qamj QbDK QT QfD QhB Qh3 Qiy QaT Qcq Qa4 Qlo QqL QQ QcP QcQ Qpg QJ Qac QadO Qaa QN QEg Qqd Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Theorem packet_simple_dispatch {F} main(start a u:state 64 F) lower root stack ev rec tail l op bs tx msg fence first hp:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->
heap_ptr_at a hp ->w2n hp<=scratchStart ->
(forall h y r,reached main start (function_body(simple_decl op))h ->
reached frame_dispatch_call a (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->
finish_or_error r ->lower<=clock y ->
(rj_inv h ev rec tail l bs tx msg fence first y /\placed_frame_buffer y ev) /\
forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->kept_class ev rec p ->handler_outside ev rec p ->operand_untouched ev p ->
w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
xinv ev rec tail l u /\observed_equal a u ev rec /\
(forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->memory u p=memory a p).
Proof.
intros Byte Site Fetch M Nest X Hp Hi Body Run Low.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor a ev rec (proj1 X))as Floor.
assert(Post:forall h y r,reached frame_dispatch_call a (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
(rj_inv h ev rec tail l bs tx msg fence first y /\placed_frame_buffer y ev) /\
forall p,owned_packet_cell a ev p ->scratchStart<=w2n p ->kept_class ev rec p ->handler_outside ev rec p ->operand_untouched ev p ->
w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)).
{ intros h y r Path Eq Eval Good.
exact(Body h y r (reached_trans _ _ _ _ _ _ Site Path) Path Eq Eval Good
(N.le_trans _ _ _ Low (reached_subrun_clock _ _ _ _ _ _ _ _ Path Run Eval))). }
destruct(simple_packet_dispatch frame_dispatch_call a a u root stack ev rec tail l op bs tx msg fence first
Byte (reached_root _ _) Fetch M Nest
(fun h y r Path Eq Eval Good=>proj1(Post h y r Path Eq Eval Good)) Run)as((Xu & _ & Obs) & _).
split;[exact Xu|split;[exact Obs|]].
intros p Own High.
destruct(packet_scratch_shape a root stack ev rec tail l hp Nest X Hp Hi p Own High)as(C & H & U & L & Cell).
exact(simple_target_cell frame_dispatch_call a a u ev rec op p Byte (reached_root _ _) Fetch M Fr Gap Floor H
(fun h y r Path Eq Eval Good=>proj2(Post h y r Path Eq Eval Good)p Own High C H U L Cell) Run).
Qed.
End QbJm.

Module QbNQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qpu QaVy QaO5 QhB Qh3 QWp Qiy Qap QaT Qcq Qak Qlo Q1M QMV Qbxi Qef QQ Qa6 QcQ QbO QjA Qpg Qab Qai QJ Qac Qag QbJm Qhf QN QEg QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.

Theorem packet_account input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
placed_frame_buffer s ev ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Kind At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1 X0)as St.
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & _).
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(packet_simple_dispatch _ start s t lower root stack ev rec tail l op bs tx msg fence first hp
Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_ & (X & R & _) & LF & Ih).
assert(Bh:bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
split.
- split.
+ destruct Kind as[->|[->| ->]].
* exact(balance_rj input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
* exact(extcodehash_rj input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
* exact(extcodesize_rj input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Visit Bh Floor U V Run Good Ty).
+ assert(BufH:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(Light:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
destruct Kind as[->|[->| ->]].
* exact(proj2(proj1(account_tail_light input ctxt s0 k _ bal_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape (proj1 account_tails_checked) Visit Light U V Run Good Ty))).
* exact(proj2(proj1(account_tail_light input ctxt s0 k _ Qpu.hash_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape (proj2 account_tails_checked) Visit Light U V Run Good Ty))).
* destruct size_checks as(Ct & Cc & Ka & Kc).
exact(proj2(proj1(ext_tail_light input ctxt s0 k _ size_charge size_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b D
op_extcodesize_shape Ct Cc Ka Kc Order Visit Light Floor U V Run Good Ty))).
- intros addr _ _ Cls Hand Unt Rx Live.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal (@memory_globals _)Eq) Live)as Ch.
destruct Kind as[->|[->| ->]].
+ destruct account_charge_checked as(Cc & Ka & Kc).
exact(lookup_tail_cell false input ctxt s0 k _ bal_charge bal_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_balance_shape (proj1 account_tails_checked) Cc Ka Kc (fun _=>Order) Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+ destruct account_charge_checked as(Cc & Ka & Kc).
exact(lookup_tail_cell false input ctxt s0 k _ bal_charge Qpu.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodehash_shape (proj2 account_tails_checked) Cc Ka Kc (fun _=>Order) Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+ destruct (proj2 size_checks) as(Cc & Ka & Kc).
exact(lookup_tail_cell true input ctxt s0 k _ size_charge size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodesize_shape (proj1 size_checks) Cc Ka Kc (fun _=>Order) Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
Qed.
End QbNQ.

Module Qc0d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu QaVy QZ7 QKV Q1G QbgF QpA Qnc Qel QY QT Qxe Qa8c QZ Qcq Qa4 Qlo QbC QqL QQ QcQ Qea Qab Qan QJ Qbt Qag QN QpO QgD Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first addr:word 64).
Hypothesis Nest:nested_frames root stack ((ev,rec)::tail).
Hypothesis Clear:copy_clear ev rec addr.
Definition copy_end_inv (x:state 64 F):=
rj_inv h ev rec tail l bs tx msg fence first x /\placed_frame_buffer x ev /\cellP x ev rec addr(memory h addr).

Lemma buffer_end (x z:state 64 F) args p ls rt r:
panSem.code x=guest_table ->copy_end_inv x ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->copy_end_inv z.
Proof.
intros Cy (J & Buf & Cell) Span En Body Flow.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Buf as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1(proj1(proj1 J)))as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(rj_window_write x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(buffer_fields_transfer x z ev _ _ Buf).
+ now rewrite G.
+ intros i I;unfold gas_cell;apply High;unfold buffer_offset in I.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(high_cell_step x z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) Cell (proj1(proj1 Jz)) High).
Qed.

Lemma copy_end (x z:state 64 F) r:
mapped x ->copy_end_inv x ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->copy_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_inv).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & K);exact(conj(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(buffer_data_transfer s t ev E Fp)(cellP_data s t ev rec addr _ E K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(buffer_end u y args p ls rt o (proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _ (reached_root _ _)B E Lf).
- destruct(Guard _ _ (reached_root _ _)B E Logic.I)as(I & Buf & K).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(checked_stack_keep y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(buffered_phrase copy_pc y z ev rec 3 r CheckPC My Fr (conj(proj1(proj1(proj1 I)))Buf) R Lf))|].
exact(phrase_cell copy_pc y z ev rec 3 r addr _ CheckPC My Fr Gap (proj1 Clear) K R Lf).
Qed.
End Window.
End Qc0d.

Module QbYT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qpu QaVy QZ7 Qcne Qa8b Qa5F QaXI QaY6 QKV Q1G Qbz4 Qas QY QT QU Qm6 Qpy Qig QWp Qap QZ Qcq Qak Qa4 Qlo QqL Qom QaRU QQ QcP Qa6 QcQ Qab Qai Qan QJ Qag Qc0d Qbx Qaa QN QG QgD Qao Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem receipt_copy_handler input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=function_body guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->copy_ready h ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
copy_clear ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t /\cellP t ev rec addr(memory h addr).
Proof.
intros D start fb Root Ready Order Buf Bh Sponge U P Clear Lo Cell Run Good Low.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(copy_charge_watch input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ exact(conj(proj1(proj2(proj1 Done)))(proj2(proj2 Done))). }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(copy_expand_watch start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr
C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
destruct(copy_expand_reads start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(bal_inv_frame h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D CodeSite U P ltac:(lia) Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(ext_high_record input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D CodeSite U P ltac:(lia) Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(light_ext_code_target input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia) Sponge Fr Gap Q RM Idx Order Kaddr (or_introl(conj Hi Fit)) Body)as((_ & Bz) & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Code:writer_seen fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;apply HighZ.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
pose proof(high_cell_step en z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) (proj2 WatchEn)
(proj1(proj1 Jz)) HighZ)as Cz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(copy_ready_span h ev rec Mh Fr Gap (proj1(proj1(proj1(proj2 Bh)))) Buf Ready h eq_refl
(seen_journal_cells h ev (proj1 Mh) Warm Code) u Next site args w Here AtCall Bw). }
destruct(copy_end h root stack ev rec tail l bs tx msg fence first addr N Clear u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(rj_frame z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz Cz))
Span Tail Good)as(Last & _ & Field).
exact(conj(rj_frame fin t h root stack ev rec tail l bs tx msg fence first N (eq_trans F Ft) Last)
(cellP_data fin t ev rec addr _ (f_equal (@memory_globals _) (eq_trans F Ft)) Field)).
Qed.
End QbYT.

Module Qcfv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy Qpu QaXI QaY6 Qamj QI1 QhB Qh3 Qiy Qap QaT QZ Qih QaK Qcq Qak Qlo QqL QMV QbAU QbAV Qef QQ Qa6 QcQ QbO QjA Qpg Qab Qai QJ Qac Qag QbYT QblE QbJm Qhf QN QEg QG QgD.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.

Theorem packet_extcopy input ctxt s0 k s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
copy_ready s ->
reached QG.entry_call start frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
placed_frame_buffer s ev ->eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Ready At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1 X0)as St.
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & _).
assert(Byte:List.In 60 simple_ops)by(cbn;auto 8).
refine(packet_simple_dispatch _ start s t lower root stack ev rec tail l 60 bs tx msg fence first hp
Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_ & (X & R & _) & LF & Ih).
assert(Bh:bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
assert(BufH:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i K;apply frame_slot_offset;pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
change(dimword 64)with 18446744073709551616;lia. }
pose proof(proj1(proj1(proj2 X0)))as Full.
assert(Keep:forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->
rj_inv h ev rec tail l bs tx msg fence first y /\cellP y ev rec p(memory s p)).
{ intros p Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N X0 Hp Lim p Own High)as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:p<>(ev+n2w 32)%w /\p<>(ev+n2w 40)%w).
{ destruct(active_cell_shape_hp s ev rec hp p (full_pair s ev rec Full) Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Lim;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
rewrite <-(f_equal (@memory _ _) Eq:memory h=memory s).
refine(receipt_copy_handler input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p
D Visit Rh Order BufH Bh Floor U V (conj Cls(conj Unt(conj Rx Skip))) Lo _ Run Good Ty).
rewrite(f_equal (@memory _ _) Eq:memory h=memory s);exact(cellP_data s h ev rec p _ (f_equal (@memory_globals _) Eq) Cell). }
split;[split|intros p Own High _ _ _ _ _;exact(proj2(Keep p Own High))].
- refine(proj1(Keep (ev+n2w 88)%w _ _)).
+ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left].
+ rewrite Off by lia;lia.
- assert(Light:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
assert(Watch:copy_field ev msg ev 112)by(left;auto).
destruct(copy_lookup_light input ctxt s0 k h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ev 112 Watch
D Visit Order Light Floor U V Run Good Ty)as[Done|(Warm & Code & x & last & Path & Mx & Jx & Ptr & Tail & Frame)].
+ exact(proj2(proj1 Done)).
+ pose proof(path_mapped _ _ _ _ M Visit)as Mh.
destruct(copy_tail_light x last h ev rec r msg ev 112 Watch Mx Fr Gap Jx Ptr
(copy_ready_span s ev rec Ms Fr Gap St Buf Ready h Eq (seen_journal_cells h ev (proj1 Mh) Warm Code) x Path)
Tail Good)as(Q & Slot).
exact(buffer_data_transfer last y ev (f_equal (@memory_globals _)Frame)(proj2 Q)).
Qed.
End Qcfv.

Module QaCA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc1 Qd5 QbF Qcq Qeq QaR QcQ QJ Qg2 Qac QJJ QauH Qi0 QN.
Import QbNQ Qai QxZ Qmi Qtm Qb1 QdF QbA QgM Qef Qap QaH QaT QaK Qdm QQ.
Import Qcfv BBCopy Qhf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition account_packet_byte (v:N):=(v=49 \/v=63 \/v=59) \/v=60.

Lemma packet_account_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a,state_frame a=state_frame x ->
w2n sponge_frontier<=w2n bs /\active_warm_driver bs pl rows n bo arr tx log builder msg fence first a /\live_lookup_core a) ->
packet_stationary_step start head lower bs tx msg fence first Live account_packet_byte.
Proof.
intros D start U P Tables x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(Floor & (e & r & aa & ak & _ & _ & _ & L) & Core).
pose proof L as((E & _ ) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & R & All).
exists owns;split;[exact(preserve_reservations_frame x a bs tx msg fence first Eq owns R)|].
intros p rr I b len Item;apply(All p rr I b len).
change(relocated_segment (state_frame x)p b len);rewrite <-Eq;exact Item. }
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Eq;exact Buf).
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct Byte as[Acc|Code].
- exact(packet_account input ctxt s0 k a u (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Acc Site U P Floor Order Nest X C Handles (proj2 L) Ba Fetch Run Time).
- rewrite Code in Fetch.
exact(packet_extcopy input ctxt s0 k a u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D (Copy(or_introl Code)) Site U P Floor Order Nest X C Handles (proj2 L) Ba Fetch Run Time).
Qed.
End QaCA.

Module QrJ.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qacz Qaw Qb7 QfZ QbG Qas QT Qd7 QU Qbdp Q1n Q8n Qbly Qax Qbn Qap Qaq QbSW QaV QaK Qak Qbr QQ Qcc QqG Qbi QKD QpH Qab Qai QcT QGK Qct Qaf QJ QP5 QRM Qdw QgP Qaa QN QG Q5M QdJ Qae.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Parameters.
 
Definition under_output {F}(start:state 64 F) root en:=
exists out,reached QG.entry_call start output_init out /\reached output_init out root en.

Lemma under_output_nibble input ctxt s0 k root after p en pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start root after ->reached root after p en ->input_nibble_order start pl ->
exists nib,FLOOKUP(globals en)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start (out & R & Sub) To Bound.
pose proof(reached_trans _ _ _ _ _ _ Sub To)as Later.
destruct(output_nibble_order input ctxt s0 k out p en D R Later)as(bs & nib & B & N & Fit).
exists nib;split;[exact N|apply (Bound nib);rewrite (output_descendant_nibble_origin input ctxt s0 k out en p D R Later) in N;exact N].
Qed.

Theorem output_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start getter en ->reached QG.entry_call start getter en ->
(forall x,reached getter en after_block_read x ->scratch_order(w2n a)(globals x)) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
assert(Updates:read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch getter).
{ split.
- exact(creation_read_setters getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
watch (or_intror(or_introl eq_refl)) Me Sub (fun _ E=>False_rect _ E) (ex_intro _ key(conj Addr Operand))).
- intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) D (reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut). }
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(read_observed_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun x (bad:watch x)=>False_rect _ bad)
getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap [Mem|(Site & v & Empty)] Prior;unfold Q in *;[now rewrite Mem|].
rewrite(initialized_empty_account_keeps_high input ctxt s0 k x z v a D (reached_trans _ _ _ _ _ _ Root Site) High Empty);exact Prior.
- intros site f args x body ls rt r z -> Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in *.
rewrite(account_read_setter_high en x z getter site args body ls rt r bs tx msg fence first owns a (or_intror(or_introl eq_refl)) Me Visit Here Enter (proj1 Reg) High Ev Flow);exact Prior.
- intros body x z v [->| ->] Site Ev Cut Reg Prior;unfold Q in *.
+ destruct(Order x Site)as(fp & sp & Fp & Sp & Range).
destruct(proj1 Reg)as(h & os & fs & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
destruct(under_output_nibble input ctxt s0 k getter en after_block_read x pl D Origin Site Nib)as(nib & Bound & Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(reached_witness_high_cell input ctxt s0 k x z v nib a h sp lower D (reached_trans _ _ _ _ _ _ Root Site)
High Ptr Max Sp (proj2 Range) U P Cut Bound Above Ev);exact Prior).
change(w2n heap_limit<=w2n a)in High;lia.
+ destruct ProofBatch0118.Qbly.pre_read_excludes_storage as(Closed & Base & Mark);pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Me) Base Site)as Off;congruence.
Qed.

Theorem output_getter_stack input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start getter en ->reached QG.entry_call start getter en ->
frame_record ev ->w2n rec+104<=w2n ev ->startup_stack en ev rec ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
startup_stack mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Ce.
pose proof St as(Ev & Cur & Empty & Stack).
pose proof Stack as(b & h & c & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Lo & Ord & Hi).
assert(Ord0:scratch_order(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>getter_keeps_frame_key en mid _ key Ce I Run).
split;[unfold active_child in *;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w & E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(placed_stack_from_fields en mid ev Stack).
+ intros a Field;pose proof(proj2(operand_stack_field_offset ev rec a Fr Gap Field))as Above.
assert(Order:scratch_order(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(output_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root (fun x At=>getter_witness_order en x _ Ce Order At) _ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _ (proj1 Fr) Above).
+ destruct(getter_returns_order en mid _ val Ce Ord0 Run)as(fp1 & sp1 & Fp1 & Sp1 & Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as <-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.

Lemma wrapper_under_output input ctxt s0 k lower root after msg packet:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->under_output start root after.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached QG.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(reached_selected _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R (reached_trans _ _ _ _ _ _ Sub Path)).
Qed.
End QrJ.

Module Qbhl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qacz Qb7 Qby QT Qah Qav Qap Qak QQ Qcc Qai Qaf QJ Qq7 Qcf QaQ QN QG QadI Qdp Qe4 Qfk.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Theorem payment_witness_links body input ctxt s0 k en last lower bs tx msg fence first nib rv (owns:word 64->N->Prop):
(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
runtime_tables_owning en bs tx msg fence first owns ->
evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
caller_table_links en ->caller_table_links last.
Proof.
intros Kind Prefix D start At Nib lo L U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Inv as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & _).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia.
- apply(witness_word_kept_sr en last x rv C);[|exact Run].
apply(initialized_witness_word_sr input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(returning_marked_heap_floor body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity) ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall g,List.In g [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)g=FLOOKUP(globals en)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S);apply andb_true_iff in A as(G & W).
assert(K:keeps_key g ws_member body=true)by(destruct Kind as[->| ->];assumption).
exact(run_keeps_key _ _ G (body,en) C K _ _ Run).
}
refine(payment_links_window en last bs tx msg fence first hp next owns hp 0 lo Inv Hp H
(proj1 Span) ltac:(left;lia) (or_intror eq_refl) _ _ Dom Byte L (or_intror Prefix) (fun a X Y _=>Old a X Y)).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.
End Qbhl.

Module QP7.
Import QrJ.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qacz Qaw Qas QT QU Q8n Qbn Qap Qak Qa4 QQ Q2q Qab Qai QcT Qan QJ Qq7 Qbhl QRM Qdw QgP Qaa QaQ QN QG Qbk QdJ Qdp.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Q1n Qapn.
Section ReadLinks.
Variable deploy:prog 64.

Definition payment_deploy_sets {F}(en:state 64 F) lower bs tx msg fence first owns :=
forall site args x body ls rt r z,
reached deploy en site x ->calls_here site (strlit "htab_set") args ->
QJ.entry_call x (strlit "htab_set") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->runtime_tables_owning call bs tx msg fence first owns ->
caller_table_links call ->caller_table_links z.

Theorem payment_observed_links (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch deploy ->
payment_deploy_sets en lower bs tx msg fence first owns ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->caller_table_links mid /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Before Updates Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Included _ _ (or_intror(conj eq_refl eq_refl))) Before
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.Qapn.pre_getter_checked]) caller_table_links mid val _ _ _ Me Run Time Updates Init Links).
- intros s t h top Reg Frame Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(payment_links_packet s t bs tx msg fence first h top owns h 0 (proj1 Reg) H T
(proj1 S) ltac:(lia) (or_intror eq_refl) B G Dom Byte (fun a Bound _=>Keep a Bound) Q).
- intros site f args x body ls rt r z -> Site Args Enter call Body Flow Cut Reg Q.
exact(Sets site args x body ls rt r z Site Args Enter Body Flow Cut (proj1 Reg) Q).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
exact(payment_witness_links child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) U P (proj1 Reg) Ev Cut Q).
Qed.

Theorem payment_deploy_links (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
payment_deploy_sets en lower bs tx msg fence first owns ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(payment_observed_links Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val (fun _=>False) D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included (fun _ E=>False_rect _ E) _ Sets Init Links)).
- split.
+ exact(creation_read_setters deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
(fun _=>False) Choice Me Included (fun _ E=>False_rect _ E) Key).
+ intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D (reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
Qed.
End ReadLinks.
End QP7.

Module QQR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qfd Qcs Qa3 QT QU Q8n QdM QQ Qab QcT QeM QP7 QaGZ QN QaJ Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Theorem payment_deploy_setters {F} deploy (Source:creation_read_root deploy)(en:state 64 F) lower bs tx msg fence first (owns:word 64->N->Prop) arg:
mapped en ->owns bs 80 ->owns tx 72 ->
has_word en(strlit "addr")arg ->owned_query 20 owns arg ->
payment_deploy_sets deploy en lower bs tx msg fence first owns.
Proof.
intros M B T0 Addr Operand site args x body ls rt r z At Here Enter call Ev Flow Cut Reg Links.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached deploy en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination deploy en call Source (proj1 M) Inside)as(field & holder & dst & key & Kind & Fields).
pose proof Reg as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
- rewrite Ts in G;injection G as <-;pose proof(creation_read_key deploy en call arg key Source (proj1 M) Addr Inside Key)as ->.
exact(payment_runtime_set call z bs tx msg fence first owns false (Build_record_table 8 20 24 32)
dst arg (n2w 1) v Reg B T0 Links ltac:(intro E;discriminate E) ltac:(left;reflexivity)
Slot Mx Dst Key Val (proj1 Operand) (proj2 Operand) Ev).
- rewrite Bs in G;injection G as <-;pose proof(creation_read_key deploy en call arg key Source (proj1 M) Addr Inside Key)as ->.
exact(payment_runtime_set call z bs tx msg fence first owns true account_index_table
dst arg (n2w 1) v Reg B T0 Links (fun _=>eq_refl) ltac:(apply in_or_app;right;left;reflexivity)
Slot Mx Dst Key Val (proj1 Operand) (proj2 Operand) Ev).
Qed.
End QQR.

Module QXV.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QY QT QU QOn Qd5 QIt Qa3k Q1n Qa4z Qav Qbn Qap QZ Qak QaE QQ QaTX Qxf Qab Qai QacU Qa8v QcT QJ QaY Qac Qag QPY QaDZ Qyk Qa7g Qdw QEh QaBb QgP Qhq QafL Qapn Qaa QaQ Qam QjX QG Qaz QdJ.
Import QaL QcZ Qcz.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Definition payment_creation_watches {F}(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns (seen:word 64->Prop):=
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
(forall a,seen a ->w2n a+8<=w2n packet) /\
(forall (s t:state 64 F),mapped s ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->
marked_creation_target t bs tx msg fence first owns /\reg t /\forall a,seen a ->memory t a=memory s a) /\
creation_nonce_children en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen /\ creation_call_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen.
Section Creation.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition payment_watched_for msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop):=forall en mid val packet stop,
let child:=function_body guestFn_process_create_message in
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
has_word en(strlit "msg")msg ->creation_journal_seed en bs tx log msg fence first owns ->
wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->
forall target sender (key_region:word 64->N->Prop),let protected:=fun b len=>owns b len \/key_region b len in
gas_cell en msg 32=Word target ->gas_cell en msg 16=Word sender ->
runtime_tables_owning en bs tx msg fence first protected ->
owned_query 20 protected target ->owned_query 20 protected sender ->
let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in
payment_creation_watches en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected seen /\
(forall st,caller_path(child_binding(strlit "process_message"))create_route st creation_body en ->
lower<=clock st ->commit_rows st tx fence).
End Creation.
Theorem payment_watched_registered input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len /\contained_word b len a) ->
creation_journal_bounds bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n(block_key_address bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
creation_updates_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
payment_watched_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid val packet stop child owns registered Named (Seed & Names & Env & Zero & Loc & SenderSeed) Origin Root Run Time Room Fit Before Init target sender key_region protected TargetCell SenderCell TargetTables TargetQuery SenderQuery seen. unfold child in Root,Origin,Run.
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init
target key_region TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len [B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [->|[->|[Field|[->| ->]]]];[lia|lia|exact(environment_word_bounds en msg fence a (proj1 Env) Field)|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a [W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & H & BoArr & ArrTx & _);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len /\contained_word b len a).
{ intros a [A|Fields].
- destruct(Covered a A)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia]. }
assert(BroadKey:creation_key_at_route en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(runtime_table_restriction en bs tx msg fence first protected _);[intros b len [O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK & Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Nonce:creation_nonce_children_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen (fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(creation_journal_reached (function_body guestFn_process_create_message) en _ u log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Path Names)as(J & Cap).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(proj1 R)as(h & os & fs & warmRows & Ptr & _).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(account_row_at_heap u bs tx msg fence first wide fence h (proj1 R) Ptr (proj2 C)))]. }
refine(registered_regular_commit u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Path))(Arg key Key) Query _ Room _ AwaySeen
Lo ltac:(lia) ltac:(lia) ltac:(lia) J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(reached_return_time _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root Path) Ev ltac:(lia) Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ (Arg key Key) Query R ColdG).
- destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
reg s ->marked_creation_target t bs tx msg fence first protected /\reg t /\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(mark_creation_target_keeps_query en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold & NamedKey & KeptKey & Rt & Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b & len & O & C);exact(Keep b len a O C)]. }
assert(RouteRows:forall st,caller_path(child_binding(strlit "process_message"))create_route st creation_body en ->
lower<=clock st ->commit_rows st tx fence).
{ exact((fun s Path Cut=>creation_route_nonce_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) protected seen s (fun st=>commit_rows st tx fence)
(path_mapped _ _ _ _ M Root) Named (proj1(proj1 Seed)) Path Cut (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room BeforeSeen
ltac:(intros x y E Q;change(commit_rows(state_frame y)tx fence);now rewrite E)
ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K & Ry & _);exact(conj K Ry))
Nonce (conj TargetTables(proj2 Init)))). }
assert(Hashed:creation_hashed_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(registered_code_writers en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(path_mapped _ _ _ _ M Root) _ Names Bounds Room BeforeSeen _ AwaySeen _ (fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V) KeyEnd _ (or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery)) _).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root Visit) Ev Cut Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ Arg Query R).
+ destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))).
+ intros b len B;apply Cover,Protect;exact B.
+ intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a [W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & _ & _ & TxEnd & _);lia].
- destruct Published as((Opened & Replay) & Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(placed_creation_process input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P Origin Root (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect (or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl)) Zero (ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))) Env (fun a W=>or_intror(or_intror(or_intror(or_introl W)))) AwaySeen Bounds Names RouteRows Replay Opened). }
assert(Calls:creation_call_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(registered_hash_publication en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start
M (declaration_base _ _ _ D) Root _ (Protect _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) _ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
split;[|exact RouteRows].
exact(conj BeforeSeen(conj Mark(conj (forget_nonce_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected seen (fun st=>commit_rows st tx fence) Nonce) Calls))). Qed.
End QXV.

Module Qbq0.
Import QJ1.
Import Base Classical.
Import words.
Import panSem.
Import Qbk Qk0 QY QZ.
Import alignment.
Open Scope N_scope.

Import QOn QcT.
Definition creation_payment_field (msg te a:word 64):=
environment_word msg te a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w \/a=(msg+n2w 16)%w.
Definition creation_payment_fields {F}(s:state 64 F)msg te owns:=
empty_creation s msg te /\gas_cell s msg 24=Word(n2w 0) /\
(exists key,gas_cell s msg 32=Word key /\owned_query 20 owns key) /\
creation_placement s msg /\(exists sender,gas_cell s msg 16=Word sender /\owned_query 20 owns sender /\aligned 3 sender /\owns sender 24).
Lemma creation_payment_frame {F}(s t:state 64 F)msg te owns:
creation_payment_fields s msg te owns ->
(forall a,creation_payment_field msg te a ->memory t a=memory s a) ->
creation_payment_fields t msg te owns.
Proof.
intros(E & Zero & (k & Addr & Q) & Loc & src & FromCell & Src) Keep.
split;[apply(empty_creation_frame s t msg te E);intros a W;apply Keep;now left|].
split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_introl eq_refl)));exact Zero|].
split.
- exists k;split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_introl eq_refl))));exact Addr|exact Q].
- split;[exact(creation_placement_keep s t msg (Keep _ (or_intror(or_intror(or_introl eq_refl)))) Loc)|].
exists src;split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_intror eq_refl))));exact FromCell|exact Src].
Qed.

Lemma creation_payment_bounds {F}(s:state 64 F)msg te owns a:
creation_payment_fields s msg te owns ->creation_payment_field msg te a ->
w2n te<=w2n a /\w2n a+8<=w2n msg+176.
Proof.
intros Seed [Env|Rest];[exact(environment_word_bounds s msg te a (proj1(proj1 Seed)) Env)|].
destruct(proj1(proj1 Seed))as(Cap & Gap & _).
change(w2n msg+176<=2952790016)in Cap.
destruct Rest as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma creation_payment_open_frame {F}(s t:state 64 F)msg te owns h:
creation_payment_fields s msg te owns ->w2n msg+176<=w2n h ->
table_heap_frame s t h h ->creation_payment_fields t msg te owns.
Proof.
intros Seed Room Frame;apply(creation_payment_frame s t msg te owns Seed).
intros a W;apply(table_older_words _ _ _ _ Frame).
pose proof(creation_payment_bounds s msg te owns a Seed W);lia.
Qed.
End Qbq0.

Module Qcqb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qit Qaiy QY QT QU QdM Qaq QbS Qa4 QaL QQ QaTX Qcz QaR QcZ Qab QacU Qa3j Qan QJ QaY Qac Qag Qwm Qdw Qhg QbRE Qaa Qad Qbk Qdp QoJ Qae.
Import QaBb QXV.
Import Qbq0.
Import QmL.
Open Scope N_scope.

Local Example finish_body:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation linked s:=(reg s /\caller_table_links s).
Definition payment_creation_mark :=
(forall (s t:state 64 F),mapped s ->memory_globals s=memory_globals entry ->memaddrs s=memaddrs entry ->be s=be entry ->
(forall key,gas_cell entry msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->linked s ->
marked_creation_target t bs tx msg fence first owns /\linked t).
Definition payment_creation_nonce :=
(forall s t,reached creation_body entry (discard_call(strlit "increment_nonce")[Var Local(strlit "target")])s ->
marked_creation_target s bs tx msg fence first owns ->linked s ->
evaluate(discard_call(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->lower<=clock t ->linked t).
Definition payment_creation_restore :=
(forall q args s child ls rt r z,
reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args child ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
linked call ->caller_table_links z /\epilogue_protected call z).
Definition payment_process_step :=
(forall s ls rt child z,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
linked call ->reg z ->creation_payment_fields call msg fence owns ->linked z).
Variable watch:word 64->Prop.
Definition payment_creation_install :=
(forall site fin hp len value,reached creation_body entry (function_body guestFn_set_code)site ->
creation_deposit_origin entry msg watch site hp ->has_word site(strlit "code")hp ->has_word site(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,site)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->linked site ->linked fin).

Theorem payment_creation_flow last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->
lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->
global_word entry(strlit "evm_empty") ->
(forall s t fr,reached creation_body entry QaR.process_body s ->
evaluate(QaR.process_body,s)=(Some(panSem.Return(ValWord fr)),t) ->frame_record fr) ->
has_word entry(strlit "msg")msg ->storage_before entry tx fence ->
creation_payment_fields entry msg fence owns ->(forall a,creation_payment_field msg fence a ->watch a) ->
payment_creation_watches entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->
payment_creation_mark ->payment_creation_nonce ->payment_creation_restore ->payment_process_step ->payment_creation_install ->linked entry ->linked last.
Proof.
intros M Run Time Owned Room Empty Place Msg Storage Fields Observed (Before & SavedMark & SavedNonce & (SavedProcess & SavedRestore) & SavedInstall) Mark Nonce Restore Process Install Init.
set(P:=fun s:state 64 F=>linked s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E ((R & W) & Old);split;[split|intros a K;exact(eq_trans(f_equal(fun z=>memory z a)E)(Old a K))];[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame s t E W). }
assert(Heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit).
{ intros s (((G & _) & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I ((R & W) & Old);split;[split|];[exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)| |].
exact(payment_runtime_frame s t bs tx msg fence first owns _ _ (proj1 R) Fr W).
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(Old a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(proj1(placed_creation_return entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence (fun s=>marked_creation_target s bs tx msg fence first owns) Msg Storage _ _ _ (conj Init(fun _ _=>eq_refl)))).
- intros s v Ms Ps.
destruct(Heap s Ps)as(h & Ptr & A & Lim).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(Transfer s _ h Ms);[|apply Names;discriminate|apply Names;discriminate|exact Ps].
constructor;[exact Ptr|unfold heap_ptr_at;rewrite Names by discriminate;exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- intros q args Here s child ls rt r z At (L & Old) Enter E Flow.
pose proof(entry_reached creation_body entry q s (strlit "state_restore") args child ls rt At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
pose proof(Same s (set_locals ls(dec_clock s))eq_refl(conj L Old))as(Lc & Oc).
destruct(SavedRestore q args s child ls rt r z At Here Enter E Flow ltac:(lia)(proj1 Lc))as(Rz & Keep).
exact(conj(conj Rz(proj1(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia) Lc)))(fun a K=>eq_trans(Keep a K)(Oc a K))).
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
assert(Result:reg done_ /\caller_table_links done_ /\forall a,watch a ->memory done_ a=memory site a).
{ refine(payment_install_links site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _ (path_mapped _ _ _ _ M To)
Owned Room Before Narg Small _ Exec I (proj1(proj1 ExecInit))(proj2(proj1 ExecInit))).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex Link.
pose proof(reached_trans _ _ _ _ _ _ To Step)as AtSet.
pose proof(reached_return_time _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Bound:w2n msg+176<=w2n hp).
{ pose proof(proj1(proj1(proj1 ExecInit)))as(h & os & fs & ws0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as <-;pose proof(Bounds packet bytes Owned);lia. }
assert(Origin:creation_deposit_origin entry msg watch x hp).
{ exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _ (conj Bound (proj2 ExecInit))))))))).
unfold has_word;rewrite MsgSlot;exact BoundMsg. }
destruct(Install x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia)(conj Rx Link))as(G & C).
exact(conj G(conj C(proj2(SavedInstall x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia) Rx)))). }
exact(conj(conj(proj1 Result)(proj1(proj2 Result)))(fun a K=>eq_trans(proj2(proj2 Result) a K)(proj2 ExecInit a K))).
+ change(tag=strlit "EvmErr")in Flow;subst tag.
exact(caught_deposit_prefix P child Fr Move Heap Transfer call z err Ms (conj(Same s call eq_refl Ps)Active) E).
- intros s t Ms Data Dom Byte Named Eval (Ps & Old).
destruct(SavedMark s t Ms Data Dom Byte Named Eval (proj1 Ps))as(_ & _ & Keep).
destruct(Mark s t Ms Data Dom Byte Named Eval Ps)as(Key & Pt);exact(conj(conj Pt(fun a K=>eq_trans(Keep a K)(Old a K))) Key).
- intros s t At Key (Ps & Old) Eval;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(marked_nonce_call entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t
(path_mapped _ _ _ _ M At) At ltac:(lia) Key (proj1 Ps) Owned Room Before SavedNonce Eval)as(Rt & Keep).
exact(conj(Nonce s t At Key Ps Eval ltac:(lia))(fun a K=>eq_trans(Keep a K)(Old a K))).
- intros s ls rt fr z Path At Enter Name (R & W) Ev.
pose proof(entry_reached creation_body entry create_route s (strlit "process_message") [Var Local(strlit "msg")] process_body ls rt At ltac:(split;reflexivity) Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
pose proof(Same s (set_locals ls(dec_clock s))eq_refl(conj R W))as(Lc & Oc).
destruct(SavedProcess s ls rt fr z Path At Enter Name Ev ltac:(lia)(proj1 Lc) Oc)as(Final & Cells).
exact(conj(Process s ls rt fr z Path At Enter Name Ev ltac:(lia) Lc Final
(creation_payment_frame entry (set_locals ls(dec_clock s)) msg fence owns Fields (fun a K=>Oc a(Observed a K))))(fun a K=>eq_trans(Cells a K)(Oc a K))).
Qed.
End Registration.
End Qcqb.

Module QcFc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qit Qah Q5Y Qur QbM QaK QQ QaR QaN Qer Qac QtJ Qwm Qlp Q5X Qdw Qhg QBT QN QaF Qad Qbk Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Lemma payment_root_finish(s t:state 64 F):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(root_finish,s)=(None,t) ->G s ->G t.
Proof.
intros M Owned Room Run (Reg & Links);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(run_keeps_key k (fun _=>false) _ (root_finish,s)(proj1 M) Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(root_restore_memory _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|exact(payment_runtime_frame s t bs tx msg fence first owns hp hp (proj1 Reg) Heap Links)].
apply(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.

Theorem payment_driver_active(s t:state 64 F)rv lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->
(~settled_root_entry s ->~matched_empty_root s ->
payment_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros M Owned Room Initial Sites Run Cut.
assert(Same:forall x y,state_frame y=state_frame x ->G x ->G y).
{ intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y E W). }
destruct(source_work_total statement_steps driver s)as(k & Work).
destruct(classic(settled_root_entry s))as[Stopped|More].
{ destruct(proj2(finished_root_result s t rv k M Stopped Run Work))as[E|(ep & fin & E & Root & Back)].
- exact(Same s t E (proj1 Initial)).
- assert(Me:mapped ep)by(change(mapped(state_frame ep));now rewrite E).
exact(Same fin t Back(payment_root_finish ep fin Me Owned Room Root (Same s ep E(proj1 Initial)))). }
destruct(classic(matched_empty_root s))as[Ready|Other].
2:{ exact(payment_driver_return bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t rv lower M Owned Room Initial (Sites More Other) Run Cut). }
refine(proj2(matched_empty_root_driver s t rv k G M Ready Run Work Same _ _ (proj1 Initial))).
- intros x y Mx Root;exact(payment_root_finish x y Mx Owned Room Root).
- intros en last err v Eq Arg Body (Re & W).
destruct Ready as(ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact M).
assert(A:active_child en ev)by(change(active_child(state_frame en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(state_frame en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal (@globals _ _) Eq:globals en=globals s);exact Cur).
destruct(exception_catalog_footprint en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split;[|exact(payment_runtime_frame en last bs tx msg fence first owns hp hp (proj1 Re) Frame W)].
refine(registered_table_heap_frame en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
Qed.
End Driver.
End QcFc.

Module QbA4.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import Qit QjH QT QuZ Qee QvO QcX Qa4 QQ Qab QaB Qer QJ Qac QtJ Qbfi Qlp Qdw Qhg QN QBs Qau Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.
Local Abbreviation move:=(payment_leaf_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).

Lemma payment_child_catch s t:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(child_catch,s)=(None,t) ->L s ->L t.
Proof.
intros Ms Owned Room Run (R & ev & rec & Fr & Low & Gap & Ez & Cz & Bz & Sz).
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
pose proof(exception_stack_placement en u ev rec err rv Ms Bz Ez Fr Cz Gap Sz eq_refl Body)as Su.
destruct(exception_catalog_footprint en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys & Wu).
pose proof(proj1 (proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
split.
- exact(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s (set_locals(locals s)u) hp
Ms Owned Room Dom Byte Ptr Keys (fun p B=>Wu p ltac:(lia)) R).
- exists ev,rec;exact(conj Fr(conj Low(conj Gap Su))).
Qed.

Definition payment_finish_body (ep:state 64 F) lower:=
forall en r z,reached child_arm ep finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) finish_body en ->state_frame en=state_frame ep ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->L z.

Lemma payment_child_arm ep t lower:
mapped ep ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(child_arm,ep)=(None,t) ->lower<=clock t ->
G ep ->payment_finish_body ep lower ->L t.
Proof.
intros M Own Room Arm Cut (Reg & Links) Body.
destruct(step_decl_path _ _ _ _ _ _ _ _ (reached_root child_arm ep) Arm)as(v & u & [= <-] & Invoke & Run & ->).
destruct(normal_finish_invocation_timed _ _ _ _ (proj1 (path_mapped _ _ _ _ M Invoke)) Invoke Run)as(en & Here & Edge & Entry & Out).
change(state_frame en=state_frame ep)in Entry.
assert(Ge:G en).
{ split;[exact(registered_message_frame ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Reg)|exact(caller_table_links_frame ep en Entry Links)]. }
change(lower<=clock u)in Cut.
destruct Out as[(rv & z & Ret & Exit & Time)|(exn & z & Throw & (h & last & Caught & H & Err & Hand & End) & Time)].
- exact(move z (leave_local ep u(strlit "err2")) Exit (Body en _ z Here Edge Entry Ret Logic.I ltac:(lia) Ge)).
- apply(move last (leave_local ep u(strlit "err2")) End).
exact(payment_child_catch h last (path_mapped _ _ _ _ M Caught) Own Room Hand
(move z h H (Body en _ z Here Edge Entry Throw eq_refl ltac:(lia) Ge))).
Qed.
End Driver.
End QbA4.

Module Qbfm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbW QT QU Qnz Qaq QaK QQ Qab QJ QaIa Qdw Q0E Qa5v Qads QN Qatw Qad Qdp.
Open Scope N_scope.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).


Local Opaque evaluate guest_table guestAst.

Section Merge.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.






End Merge.
End Qbfm.

Module Qbfn.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qa3 QY QT QaW QZ Qdh QQ Qa9E QaN QbL Q0q Qdw Qads QN Qam Qar QaF QaJ Qad Qgo Qbe QaS Qd4 Qb2 Qdp.
Open Scope N_scope.

Import QaIa.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).


End Rollback.
End Qbfn.

Module Qbfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qo5 QU QdM QbM Qaq Qa9e Qabt Qaj QaK Qa4 QQ QOy Qgc QaN QeM Qbp QJ QaIa Qq7 QZK Qdw Q3v Q0L Qads Qbh QN Qam QqF QaF Qad Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import alignment.
Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Lemma payment_reused_retdata(s t:state 64 F) ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->
active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->return_area bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns s dst(w2n cap) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
caller_table_links s ->caller_table_links t.
Proof.
intros M Room Ev Fr Arg Cap Dst NZ Fits (After & Bounds & Separated & Catalog) Run (Tables & Original) Links.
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
destruct Tables as(h & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first h old fresh warm owns)in L.
pose proof L as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & Warm & Gr & _).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
refine(payment_cold_links s t bs tx msg fence first hp old fresh warm owns L _ Keys Dom Byte Links).
intros a [B|[T|[MsgCell|(r & b & n0 & I & Seg & Cell)]]];apply Outside;unfold contained_word in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I))))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n0 Seg)as(_ & _ & End);lia.
- pose proof(Separated hp old fresh warm Ptr Block Tx Warm Gr r(in_or_app _ _ _ (or_introl I)) b n0 Seg)as Far.
unfold segment_apart in Far;destruct Far;[right|left];lia.
Qed.

Theorem payment_finish_retdata(x z:state 64 F) args body ls rt r ev:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->
active_child x ev ->frame_record ev ->empty_word x ->
QJ.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(forall len cap,has_word call(strlit "n")len ->eval call(gas_load(strlit "ev")216)=Some(ValWord cap) ->
len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(gas_load(strlit "ev")144)=Some(ValWord dst) /\
return_area bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->
evaluate(body,call)=(r,z) ->finish_or_error r ->reg call /\caller_table_links call ->reg z /\caller_table_links z.
Proof.
intros M Owned Room Ev Fr Ew Enter call Reuse Run Flow (Reg & Links).
split.
- exact(proj1(registered_finish_retdata bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns (fun _=>False) x z args body ls rt r ev M Owned Room ltac:(intros a Bad;destruct Bad) Ev Fr Ew Enter Reuse Run Flow Reg)).
- destruct Ew as(empty & Empty).
pose proof(proj1 Reg)as(hp & os & fs & warm & Layout).
change(owned_rollback_layout call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr & Al & Max & BsEnd & TxEnd & Fence & Msg & FF & _ & _ & _ & _ & _ & Gr & _).
pose proof(ep_entry_body x _ args body ls rt (proj1 M) Enter)as B.
assert(Decl:ep_bodyof(strlit "set_retdata")=function_body guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(QqF.entry_sok x _ args _ ls rt (proj1 M) Enter (strlit "n") One ltac:(vm_compute;reflexivity))as(val & N & Shape).
destruct(shaped_one val Shape)as(len & ->).
destruct(quiet_call_finishes_as_return x z (strlit "set_retdata") args (function_body guestFn_set_retdata) ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Run Flow)as(rv & ->).
assert(Arg:has_word call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(scratch_frame_slot_disjoint ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(decide(len=n2w 0))as[->|Nonzero].
+ destruct(clear_return_footprint call z ev empty rv Arg Ev Empty Run)as(G & W).
refine(payment_links_packet call z bs tx msg fence first hp hp owns packet bytes (proj1 Reg) Ptr _
(N.le_refl _) Room (or_introl Owned) _ _ Dom Byte _ Links).
* unfold heap_ptr_at;now rewrite G.
* now rewrite G.
* now rewrite G.
* intros a Low _;apply W;apply Away;change(w2n hp<=scratchStart)in Max;lia.
+ destruct(active_frame_read call ev 216 M Fr Ev ltac:(lia) eq_refl)as(cap & Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst & Dst & Area).
exact(payment_reused_retdata call z ev dst cap len rv M Room Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run Reg Links). }
pose proof(returned_retdata_body_length call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct(fresh_retdata_body call z ev hp len cap rv (proj1 M) Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia) Arg Cap Grow Small Run)
as(Keys & Bounds & Destination & Used & Capacity & W).
set(top:=grown_retdata_heap hp len)in *.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
refine(payment_links_packet call z bs tx msg fence first hp top owns packet bytes (proj1 Reg) Ptr _ ltac:(lia) Room
(or_introl Owned) _ _ Dom Byte (fun a Bound _=>Keep a Bound) Links);unfold heap_ptr_at;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
Qed.
End Retdata.
End Qbfo.

Module QGF.
Import Qgh Qc5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjH QdM QSB QGY QcX Qbf QbM Qaq QaK QbS Qa4 QbC QQ QkI Qgc Qab Qer Qan QJ QaY Qbt Qac Qag QbA4 QtJ Qdw Qaa QN QIV QkS QbK Qdp.
Import Q2c QlY Qa7 QH6 QKL Qa4u.
Import Qbff QapA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qbfm QHy Q0E QG.
Import QT QU Qvx Q0q Qbfn QZK Qbfo QZ0 QeM QI0.
Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let step:=fun s t=>G s ->G t.
Lemma payment_scratch_step (p:prog 64) x y o:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->scratch_frame x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M Owned Room (Keys & Words) E R.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(proj1(proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
exact(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
M Owned Room Dom Byte Ptr Keys (fun p B=>Words p ltac:(lia)) R).
Qed.

Definition payment_restores (root:prog 64)(start:state 64 F) lower:=
forall site args x body ls rt r z,reached root start site x ->calls_here site(strlit "state_restore")args ->
QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->step call z.

Definition payment_rollback_post (call z:state 64 F) :=
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
exists kid h ac sk,has_word call(strlit "child")kid /\frame_record kid /\
child_access_rows call h kid ac sk /\child_message_links call kid msg /\G z.

Definition payment_merge_post (z:state 64 F) (call:state 64 F) :=
G z /\forall a,w2n a+8<=w2n tx ->memory z a=memory call a.

Definition payment_other_finish (r:option(result 64)) (x call z:state 64 F) (f:funname) (args:list(exp 64)):=
if bool_decide(f=strlit "set_retdata") then
G call ->exists ev,active_child x ev /\frame_record ev /\
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
registered_return_buffer bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)
else if bool_decide(f=strlit "rollback_child_access") then
(~exists child,has_word call(strlit "child")child /\snapshot_covers(memory call)child 168 264 /\snapshot_covers(memory call)child 176 272) ->
G call ->payment_rollback_post call z
else if bool_decide(f=strlit "incorporate_child_on_success") then
G call ->exists parent,active_child call parent /\frame_record parent /\(~empty_merge_input call parent ->
payment_merge_post z call)
else if bool_decide(f=strlit "create_finish") then
G call ->exists child,active_child call child /\frame_record child /\
(forall v,r=Some(panSem.Return v) ->payment_deposit_targets call bs tx msg fence first child)
else step call z.

Lemma payment_other_step initial site x body ls rt f args r z lower:
mapped initial ->reached QG.entry_call initial site x ->calls_here site f args ->lower<=clock z ->
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->empty_word x ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
payment_publications call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns body ->payment_other_finish r x call z f args ->step call z.
Proof.
intros M0 Visit SiteName Time Mx Owned Room Empty Enter call Body End All Site R.
unfold payment_other_finish in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev & Active & Placed & Reuse).
refine(payment_finish_retdata bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x z args body ls rt r ev Mx Owned Room Active Placed Empty Enter _ Body End R).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(QbLU.retdata_arguments x _ body ls rt (proj1 Mx) Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(registered_buffer_read bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x)) ev len cap Mx Active Placed (Reuse Nonliteral) Cap NZ Fits).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+ apply bool_decide_spec in UndoAccess;subst f.
destruct(quiet_call_finishes_as_return x z (strlit "rollback_child_access") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with (~?P0 ->_)=>destruct(classic P0)as[Matched|Different] end.
* destruct Matched as(child & Ch & Ac & St).
exact(payment_scratch_step _ call z _ Mx Owned Room (matched_access_frame call z child rv Mx Ch Ac St Body) Body R).
* destruct(Site Different R)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Post);exact Post.
+ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ destruct(bool_decide(f=strlit "create_finish"))eqn:Create;[|exact(Site R)].
apply bool_decide_spec in Create;subst f.
destruct(Site R)as(child & Active & Placed & Publish).
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;exact(payment_child_deposit call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z child r
Mx Owned Room Active Placed Publish All Body End Time R). }
apply bool_decide_spec in Success;subst f.
destruct(Site R)as(parent & Active & Placed & Nonempty).
destruct(quiet_call_finishes_as_return x z (strlit "incorporate_child_on_success") args body ls rt r (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
destruct(classic(empty_merge_input call parent))as[Zero|Other].
2:{ exact(proj1(Nonempty Other)). }
exact(payment_scratch_step _ call z _ Mx Owned Room
(proj1(empty_registered_merge call z parent rv Mx Active Placed Zero Body)) Body R).
Qed.

Definition payment_finish_writers(en:state 64 F) lower :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach QcX.finish_body en site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
match classify_finish f with
|finish_other=>f<>strlit "state_restore" ->f<>strlit "create_finish" ->payment_other_finish r x call z f args
|finish_stack|finish_copy=>G call ->finish_layout x f args
|_=>True end.

Theorem payment_finish_effects(initial en z:state 64 F) r lower:
mapped initial ->reached QG.entry_call initial QcX.finish_body en ->
mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->payment_restores QcX.finish_body en lower ->
payment_publications en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns QcX.finish_body ->payment_finish_frames en bs tx msg fence first ->payment_finish_writers en lower ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Restore All (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation) Calls Run Flow Cut Init.
set(P:=fun x:state 64 F=>exists y,mapped y /\G y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B (u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y & My & (Ry & W) & E & D & B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
refine(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h
My Owned Room D B Ptr _ _ (conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached QcX.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.QlY.preserves_lexical_phrase QcX.finish_body en P QcX.finish_body).
{ refine(lexical_finish_effects QcX.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals F) E)|exact(f_equal (@memaddrs 64 F) E)|exact(f_equal (@be 64 F) E)].
- intros k e K x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(payment_scratch_step _ x y o Mx Owned Room _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(payment_scratch_step _ x y o Mx Owned Room _ E).
split.
2:{ destruct(finish_frame_lexical en x _ kid rec parent(proj1 M) Active Cur Par Fk Fp Lex)as(ev & Ev & Fr).
destruct(reached_global_word _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[return_store]in H;destruct(ev_offset de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(vw_const _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(vw_global _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(misses_words_sound _ _ _ _ _ _ _ Write).
rewrite(ev_offset_eval x de k ev dst Off Ev Dst);cbn;split;[apply(scratch_frame_slot_disjoint ev (w2n k) a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry (set_locals ls(dec_clock x)) y (mapped_preserved _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:finish_layout x f args \/step (set_locals ls(dec_clock x)) y).
{ destruct(classify_finish f)eqn:Kind.
- left;unfold finish_layout;rewrite Kind;exact Logic.I.
- left;unfold finish_layout;rewrite Kind;exact(finish_frame_lexical en x site kid rec parent(proj1 M) Active Cur Par Fk Fp Lex).
- left;exact(Site R).
- left;exact(Site R).
- exfalso;rewrite(classify_exception f Kind)in Here;exact(finish_exception_unreached en x site args Lex Here).
- right;destruct(decide(f=strlit "state_restore"))as[->|Diff].
+ exact(Restore site args x body ls rt o y At Here Enter Body End (Time _ _ _ _ Inside Body)).
+ assert(Other:payment_other_finish o x (set_locals ls(dec_clock x)) y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(payment_creation_at_finish en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx) Cur Active Creation Lex Here Enter)as(Ac & Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
exact(payment_other_step initial site x body ls rt f args o y lower M0
(reached_trans _ _ _ _ _ _ Root At) Here (Time _ _ _ _ Inside Body) Mx Owned Room
(reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Body End
(payment_publications_reach en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns QcX.finish_body body _ Inside All) Other). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(payment_scratch_step body (set_locals ls(dec_clock x)) y o Mx Owned Room
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _ (lr0 _ _)(Intro en M Init) Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
Definition payment_finish_inputs (ep:state 64 F) lower:=
forall en r z,reached child_arm ep QcX.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) QcX.finish_body en ->state_frame en=state_frame ep ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
payment_finish_writers en lower /\driver_stack_placed z.

Theorem payment_finish_from_sites initial a ep lower:
mapped initial ->reached QG.entry_call initial frame_finish_select a ->
mapped a ->empty_word a ->owns packet bytes ->w2n msg+176<=w2n packet ->
reached frame_finish_select a child_arm ep ->payment_restores child_arm ep lower ->
payment_publications ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ->
(forall en,state_frame en=state_frame ep ->payment_finish_frames en bs tx msg fence first) ->payment_finish_inputs ep lower ->
payment_finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower.
Proof.
intros M0 Root M Empty Owned Room Arm Restore All Frames Sites en r z Here Edge Entry Run Flow Time Ge.
destruct(Sites en r z Here Edge Entry Run Flow Time Ge)as(Writers & Stack).
split;[|exact Stack].
pose proof(reached_trans _ _ _ _ _ _ Arm Here)as At.
refine(payment_finish_effects initial en z r lower M0 (reached_trans _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ M At)
(reached_global_word _ _ _ _ _ At Empty) Owned Room _
(payment_publications_reach ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm _ _ Here All) (Frames en Entry) Writers Run Flow Time Ge).
intros site args x body ls rt o y Hit.
exact(Restore site args x body ls rt o y (reached_trans _ _ _ _ _ _ Here Hit)).
Qed.
End Body.
End QGF.

Module Qaii.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qit QjH QgU QDw QU QaIK Qpj QaT Qbf QQ Qcz QaR Qab Qer QJ Qcqb QtJ QcFc Qqt Qdw Qhg QaBb Qaa QN Qdp.
Import QGF QHy Q4g.
Import QmL.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition payment_child_sites(s:state 64 F)lower :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin L s a lower ->L a ->forall ep,evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->epilogue_protected a ep ->
reached frame_finish_select a child_arm ep ->
payment_restores bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ep lower ->
payment_publications ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->L b).

Theorem payment_driver_children entry s lower watch:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
reached creation_body entry driver s ->
creation_restore_sites entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->
payment_creation_restore entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ->
payment_publications entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body ->
payment_child_sites s lower ->
payment_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M Owned Room Root Save Restore All (Child & Dispatch).
split;[|exact Dispatch].
intros a b At Done E Cut Origin (Ga & Sa).
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(finish_branches_root a b Done E)as(ep & _ & Epi & Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_ & Run)|(_ & _ & Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
assert(Post:G ep /\epilogue_protected a ep).
{ refine(epilogue_restore_frame a ep (fun s=>G s /\epilogue_protected a s) lower (proj1 Ma) _ _ Epi Time (conj Ga(epilogue_frame _ _ eq_refl))).
- intros x y Q ((Rx & W) & Px);split;[|exact(epilogue_trans a x y Px(epilogue_frame x y Q))].
split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Rx)|].
exact(caller_table_links_frame x y Q W).
- intros q args x body ls rt v z Visit Here Enter call Eval Tz (Gc & Pc).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ (done_epilogue_site a Done)Visit)))as Hit.
destruct(Restore q args x body ls rt (Some(panSem.Return v)) z Hit Here Enter Eval Logic.I Tz Gc)as(Lz & Pz).
split;[|exact(epilogue_trans a call z Pc Pz)].
split;[exact(proj1(Save q args x body ls rt (Some(panSem.Return v)) z Hit Here Enter Eval Logic.I Tz (proj1 Gc)))|
exact Lz]. }
destruct Post as(Ge & Protected).
destruct Exit as[(_ & Run)|(Kind & Path & Arm)].
- split;[|left;exact(root_finish_clears_go ep b Run)].
exact(payment_root_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep b
(mapped_preserved _ _ _ _ Epi Ma) Owned Room Run Ge).
- apply(Child a b At Done E Cut Origin (conj Ga Sa) ep Epi Kind Arm Ge Protected Path).
2:{ exact(payment_publications_reach entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body _ _
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Path)) All). }
intros q args x body ls rt r z Visit Here Enter call Eval Flow Tz Gc.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)))as Hit.
split;[exact(proj1(Save q args x body ls rt r z Hit Here Enter Eval Flow Tz (proj1 Gc)))|
exact(proj1(Restore q args x body ls rt r z Hit Here Enter Eval Flow Tz Gc))].
Qed.
End Driver.
End Qaii.

Module Qbq1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbDR Qr8 Qgu Qtw Qah Qav Qdm Qap QaT QbF QaK Qcq Qeq QFr Qb1 QQ QaR QbO Qab Qai Qdv Qer QJ Qac Qlp Qaa QN QG QxV Qad Qay Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.

Lemma payment_memory_interval input ctxt s0 k head pre s t lower v hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->reached driver head frame_dispatch_call s ->
Qb1.driver_prefix head pre ->lower+1<=clock pre ->state_frame s=state_frame pre ->
banked_buffer_head start pre ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->driver_stack_placed s ->read_memory_code s v ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank H Lim (child & r & Fr & Lo & Gap & E' & R' & _) Kind Fetch Call.
pose proof(declaration_base guestAst _ s0 D)as Base.
destruct Bank as(ev & rec & tail & root & stack & X0 & _ & _ & _ & _ & Buf0 & _).
pose proof(consumer_arenas start pre frame_loop lower M Base U P eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix)) ltac:(lia))as A.
assert(Arena:guest_arenas s)by(change(guest_arenas(state_frame s));now rewrite Eq).
assert(X:executing_stack_state s ev rec)by(change(executing_stack_state(state_frame s)ev rec);now rewrite Eq).
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);now rewrite Eq).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(proj1 X)as(E & R & _);unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(memory_read_interval input ctxt s0 k s t v ev rec hp D Site Kind (keccak_ready_at_dispatch start s M Base Site)
Ms Arena X Buf Fetch Fr Lo Gap H Lim Call)as(St & Keys & W).
destruct memory_route_keys as(KT & KF & KA).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|split].
- intros key I;apply in_app_iff in I as[I|[<-|[<-|[]]]].
+ exact(Keys key I).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(frame_dispatch_call,s)(proj1 Ms)KA _ _ Call).
+ exact(run_keeps_key _ _ (proj1 system_account_index_name)(frame_dispatch_call,s)(proj1 Ms)KF _ _ Call).
- exact W.
Qed.
End Qbq1.

Module QQd.
Import QrJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QlA Qas QT Qd5 Qbn Qap QaT Qak QQ Qab Qai Qer QJ QaY QWf QP7 QQR QVB Qqt QWr Qdw QgP Qaa QN QjX QG Qaz QdJ Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem payment_balance_hit input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) root site a b (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start root site ->reached QG.entry_call start root site ->
reached root site frame_dispatch_call a ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->w2n op=71 ->balance_target_owned owns a ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let live:=fun x=> (registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\caller_table_links x) /\driver_stack_placed x in
live a ->live b.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time live Live.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct Live as(Ga & ev & rec & Fr & Small & Gap & St).
destruct(Identified ev(proj1 St))as(current & target & Fit & Link & Field & Query).
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
refine((fun out=>conj(proj1 out)(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Gap(proj2 out)))))))
(payment_balance_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec a b current target
(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Root Route)) Fr Small Gap Owned Room Fetch Fit Link Field _ (conj Ga St) E)).
intros x z v Here Name ((R & Prev) & Stack) Run.
assert(Cut:lower<=clock z)by(pose proof(reached_return_time _ _ _ _ Here)as T;rewrite E,Run in T;exact(N.le_trans _ _ _ Time T)).
pose proof(reached_trans _ _ _ _ _ _ Route Here)as Get.
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:under_output start (function_body guestFn_get_account)x).
{ destruct Packet as(out & A & V);exists out;exact(conj A(reached_trans _ _ _ _ _ _ V Get)). }
split.
- exact(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v
D U P Nib Sponge Bl Floor Arr O To Run Cut Room Sub (ex_intro _ target(conj Name Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) x lower bs tx msg fence first owns target (path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Name Query) R Prev).
- exact(output_getter_stack input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v target ev rec
D U P Nib Sponge Bl Arr Floor O To Fr Gap Stack Run Cut Room Sub Name Query R).
Qed.
Theorem payment_balance_key_frame input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) root site a b (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start root site ->reached QG.entry_call start root site ->
reached root site frame_dispatch_call a ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->w2n op=71 ->balance_target_owned owns a ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
(registered_heap a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\caller_table_links a) /\driver_stack_placed a ->
preserves_regions a b bs tx msg fence first.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live.
refine(payment_read_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns a b Live _).
intros wide Incl Init.
refine(payment_balance_hit input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide root site a b op
D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room (fun p len H=>Incl p len(Sub p len H))
KeyEnd Geo Fetch Byte _ E Time Init).
intros ev Active.
destruct(Identified ev Active)as(current & target & Fit & Link & Field & Small & Q).
exists current,target;split;[exact Fit|split;[exact Link|split;[exact Field|split;[exact Small|]]]].
intros addr Word;destruct(Q addr Word)as(p & len & R & C).
exists p,len;exact(conj(Incl p len R)C).
Qed.
End QQd.

Module QLb.
Import QrJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qas QjH QT QgU QU Qbn Qpj Qap QaT Qbf QaK Qak QAR QQ QaR Qab Qai Qer QJ QaY QWf QP7 QQR Qaii Qqt QWr Qdw QgP Qaa Qag QY QN QG QbD QdJ Qdp.
Import Qbfi Qb6a QjX QsA.
Import Qb59 Qd5.
Import Qb6b Qaz.
Import QtJ QbA4 QGF.
Import Qbq1 Qr8 QmQ Qgu BBCopy QtI QqX Qb1 QbA QbF Qac.
Import QapA.
Import QQd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition payment_residual_sites(start s:state 64 F)lower :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin L s a lower ->L a ->forall ep,evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
(exists pre,Qb1.driver_prefix s pre /\enters_loop frame_guard pre=true /\
lower+1<=clock pre /\state_frame a=state_frame pre /\banked_buffer_head start pre /\
payment_created_head pre bs tx msg fence first) /\
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->
(List.In(w2n op)packet_writers ->payment_opcode_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower) /\
(~List.In(w2n op)packet_writers ->
(exists pre,Qb1.driver_prefix s pre /\enters_loop frame_guard pre=true /\
lower+1<=clock pre /\state_frame a=state_frame pre /\banked_buffer_head start pre) /\
((w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) ->copy_ready a) /\
((w2n op=82 \/w2n op=83) ->forall ev,active_child a ev ->store_range_check(memory a)ev=true))).

End Driver.

Theorem payment_balance_sites input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) root site head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start root site ->reached QG.entry_call start root site ->
reached root site driver head ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->balance_target_owned owns head ->
payment_residual_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns start head lower ->
payment_child_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns head lower.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Head Room Sub KeyEnd Geo EmptyHead TargetHead (Finish & Other).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Root Head))as Mhead.
split.
{ intros a b At Done E Cut Origin Start ep Epi Kind Arm Ge Protected Path Restore All.
destruct(Finish a b At Done E Cut Origin Start ep Epi Kind Arm Ge)as((pre & _ & _ & _ & Same & Bank & Seed) & Calls).
pose proof(payment_finish_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns start a ep lower
M0 (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Head At)) (path_mapped _ _ _ _ Mhead At) ltac:(destruct Start as(_ & ev & rec & Fr & Small & Gap & Ev & Cur & Empty & _);exact Empty)
(Sub _ _ (or_intror(conj eq_refl eq_refl))) Room Path Restore All
(fun en Entry=>payment_finish_head start pre a ep en bs tx msg fence first
(proj1(path_mapped _ _ _ _ Mhead At)) Same Bank Seed Epi Kind Entry Protected) Calls)as Body.
pose proof(mapped_preserved _ _ _ _ Epi (path_mapped _ _ _ _ Mhead At))as Mep.
pose proof(payment_child_arm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ep b lower
Mep (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room Arm Cut Ge Body)as End.
exact(conj(proj1 End)(or_intror End)). }
intros a b op At Fetch No E Time Origin Live.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Route.
destruct(classic(read_arithmetic op))as[Ar|NotAr].
{ exact(payment_arithmetic input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns a b op
D M0 (reached_trans _ _ _ _ _ _ Root Route) Ar Fetch E Digit
ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) Bl Floor Arr Live). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(payment_blockhash bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns start a b
M0 (reached_trans _ _ _ _ _ _ Root Route) Fetch E (fun x len X=>Sub x len(or_introl X)) Geo Live). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(payment_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)
D M0 (reached_trans _ _ _ _ _ _ Root Route) Fetch E (fun x len X=>Sub x len(or_introl X)) KeyEnd Geo Live). }
pose proof(pending_read_byte a op NotAr Hash Temp No)as Cases.
assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
destruct(classic(w2n op=71 /\balance_target_owned owns a))as[(Byte & Identified)|Missing].
2:{ assert(Operands:forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(unpriced_operands a op ev No Active)as(Enough & Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Different:memory_globals a<>memory_globals head).
{
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
assert(Active:forall ev,active_child a ev ->active_child head ev)by(unfold active_child;now rewrite Gl).
destruct Live as(_ & ev & rec & Fr & Small & Gap & St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold cell_nat,gas_cell;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current & target & Fit & Link & Field & Q).
exists current,target;unfold gas_cell in *;now rewrite Mem. }
destruct(Other a b op At Fetch No NotAr Hash Cases Missing Operands Different E Time Origin Live)as(Write & Read).
destruct(classic(List.In(w2n op)packet_writers))as[Writer|Reader].
{ exact(payment_selected_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns a b op lower Fetch
(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Root Route)) (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room
(Write Writer) E Time Live). }
destruct(Read Reader)as((pre & Prefix & On & Cut & Eq & Bank) & Copy & Store).
assert(Kind:read_memory_code a(w2n op)).
{ unfold read_memory_code.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C(Copy C))|right;right;right;right;exact(conj S(Store S))].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
refine(payment_key_window input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)
D M0 (reached_trans _ _ _ _ _ _ Root Route) _ E (fun x len X=>Sub x len(or_introl X)) KeyEnd Geo Live).
intros hp Ptr Max Stack.
destruct(payment_memory_interval input ctxt s0 k head pre a b lower (w2n op) hp D M0 U P
(reached_trans _ _ _ _ _ _ Root Head) At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(Post & Keys & W).
split;[exact Post|split;[exact Keys|]].
intros addr Low _ End;apply W;lia. }
exact(payment_balance_hit input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns root site a b op
D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live).
Qed.
End QLb.

Module QoC.
Import QY.
Import QSd Qim.
Import Qbor.
Import QbqZ QaHv.
Import QaCA.
Import QJJ Qm9.
Import QUD.
Import QOt.
Import Qrz QaD0 QdF QeB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import BBCopy QmQ QsA Qgu QjH QgU QU Qpj QaT Qbf QbF QaK QAR Qb1 QbA QaR Qer QJ Qag QLb QbI9 QtJ QGF Qra Qbfi Qqt Qdw QN QG QbD QtI Qdp.
Import QmD.
Import QazH QaQ QjX.
Import Qaw Qas Qd5 Qaz.
Import Qap QbEA.
Import QZN QNY Qhg Qit Qct Qac.
Import QNQ.
Import Qnh.
Import QGf QQ.
Import QaB8 QBa QaLA Qaa.
Import QWY Qc5 Qqa.
Import QLZ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition target_history {F}(Live:state 64 F->Prop) head bs msg x:=
payment_history Live head x /\target_stack head bs msg x.

Definition payment_active_head {F}(start head:state 64 F) bs pl rows n bo arr tx log buf msg fence first (Live:state 64 F->Prop) x:=
(banked_buffer_head start x /\payment_key_stack bs tx msg fence first x) /\
payment_packet start bs tx msg fence first x /\(target_stack head bs msg x /\gas_cell x msg 32=gas_cell head msg 32) /\
(Qb1.driver_prefix head x ->Live x ->forall a,state_frame a=state_frame x ->
receipt_journal a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).

Definition payment_startup {F}(start:state 64 F) (lower:N) :=
forall head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes (owns:word 64->N->Prop),
let Live:=fun s:state 64 F=>(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s) /\driver_stack_placed s in
reached QG.entry_call start driver head ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning head bs tx msg fence first owns ->receipt_root_query head msg owns ->
(forall child,active_child head child ->child_message_links head child msg) ->
(root_structure (initial_frames head) ->target_stack head bs msg (initial_frames head)) ->
payment_meter_origin head lower Live ->
(packet_writer_regions head (lower+1) bs tx msg fence first Live /\
receipt_packet_cases start head (lower+1) bs tx msg fence first Live pl rows n bo arr log buf /\
load_packet_site start head (lower+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(fun x=>payment_history Live head x /\payment_key_stack bs tx msg fence first x /\target_stack head bs msg x) /\
target_edges start head (lower+1) bs tx msg fence first (payment_history Live head) pl rows n bo arr log (BuilderKeyBuffer buf)) ->
(receipt_creation_bindings start head (lower+1) bs tx msg fence first (payment_history Live head) ->
payment_creation_keys start head (lower+1) bs tx msg fence first (target_history Live head bs msg)) /\
(((payment_ready_effects start head (lower+1) bs tx msg fence first (target_history Live head bs msg) ->
payment_writer_keys start head (lower+1) bs tx msg fence first (target_history Live head bs msg)) ->
payment_after_rejection start head (lower+1) bs tx msg fence first (target_history Live head bs msg)) ->
forall x,live_history Live head x ->enters_loop frame_guard x=true ->
lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x).

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition payment_iteration_sites(start s:state 64 F)lower :=
payment_meter_origin s lower L /\
(receipt_packet_cases start s (lower+1) bs tx msg fence first L pl rows n bo arr log buf /\
receipt_access_sites start s (lower+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L) /\
receipt_creation_bindings start s (lower+1) bs tx msg fence first (payment_history L s) /\
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin L s a lower ->L a ->forall ep,evaluate(QgU.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).

Lemma payment_pass (start s:state 64 F) lower:
code start=guest_table ->reached QG.entry_call start driver s ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
payment_meter_origin s lower L ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
packet_writer_regions s (lower+1) bs tx msg fence first L.
Proof.
intros Code At Empty M Own Room Target Balance Fuel Dispatch.
pose proof(payment_writer_at_origin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower
M Own Room Empty Target Balance Dispatch)as Regions.
assert(Pass:packet_writer_regions s (lower+1) bs tx msg fence first L).
{ intros x Past On Time Lx Hist a u op Eq Here Fetch No Writer Call BoundU.
assert(Copy:(w2n op=60 \/List.In(w2n op)log_bytes) ->copy_ready a).
{ intro Need;exact(proj1(payment_dispatch_ranges start a x Code
(reached_trans _ _ _ _ _ _ At Here) Eq (Fuel x Past On ltac:(lia) Hist a op Eq Here Fetch (or_intror Need)))). }
split;[|exact Copy].
refine(Regions a u op Here Fetch No Writer Call ltac:(lia)
(ex_intro _ x (conj Past(conj On(conj Time(conj Eq Hist)))))
(payment_leaf_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a Eq Lx) _).
revert Copy Writer;generalize (w2n op);clear - a;intros v Copy Writer.
unfold payment_light_writer.
destruct(classic(v=60 \/ List.In v log_bytes))as[Special|Ordinary].
- specialize(Copy Special);tauto.
- cbn in Writer,Ordinary|-*;intuition congruence. }
exact Pass.
Qed.

Lemma payment_iteration_heads (start s:state 64 F) lower:
payment_startup start lower ->code start=guest_table ->reached QG.entry_call start driver s ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning s bs tx msg fence first owns ->receipt_root_query s msg owns ->
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) ->
(forall child,active_child s child ->child_message_links s child msg) ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
payment_meter_origin s lower L /\
(receipt_packet_cases start s (lower+1) bs tx msg fence first L pl rows n bo arr log buf /\
receipt_access_sites start s (lower+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L) /\
receipt_creation_bindings start s (lower+1) bs tx msg fence first (payment_history L s) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance (Fuel & Move & Step) Dispatch.
destruct Move as(Packet & Access).
destruct(access_at_dispatch start s (lower+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L At
ltac:(pose proof(proj1 Geo);lia)
(fun x H=>runtime_subset x bs tx msg fence first _ owns (proj1(proj1(proj1 H))) Sub) Access)as(LoadAt & Edges).
pose proof(payment_pass start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
destruct(Seed s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Links0 Initial Fuel (conj Pass (conj Packet (conj LoadAt Edges))))as(Build & Prefix).
pose proof(payment_origin_sites start s lower bs tx msg fence first L Fuel)as OldMeter.
assert(Meter:payment_meter_sites start s (lower+1) bs tx msg fence first (target_history L s bs msg)).
{ intros x y j Past On Run Next Lx Ly;exact(OldMeter x y j Past On Run Next (proj1 Lx) (proj1 Ly)). }
pose proof(payment_creation_keys_sound start s (lower+1) bs tx msg fence first (target_history L s bs msg)
(fun y H=>ex_intro _ owns (proj1(proj1(proj1(proj1(proj1 H)))))) Meter (Build Step))as Other.
pose proof(payment_frame_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower (target_stack s bs msg)
M Own Room Empty Target Balance
Dispatch Other)as Ready.
assert(Reduce:(payment_ready_effects start s (lower+1) bs tx msg fence first (target_history L s bs msg) ->
payment_writer_keys start s (lower+1) bs tx msg fence first (target_history L s bs msg)) ->
payment_after_rejection start s (lower+1) bs tx msg fence first (target_history L s bs msg)).
{ intro Lift;exact(payment_metered_keys start s (lower+1) bs tx msg fence first (target_history L s bs msg) Meter (Lift Ready)). }
exact(Prefix Reduce).
Qed.

Lemma payment_iterations_sound (start s:state 64 F) lower:
payment_startup start lower ->code start=guest_table ->reached QG.entry_call start driver s ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning s bs tx msg fence first owns ->receipt_root_query s msg owns ->
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) ->
(forall child,active_child s child ->child_message_links s child msg) ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
payment_iteration_sites start s lower ->
payment_residual_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance (Fuel & Move & Step & Finish & Dispatch).
pose proof(payment_iteration_heads start s lower Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance (conj Fuel(conj Move Step)) (fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>
Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time (previous_payment_origin _ _ _ _ O)))as Heads.
split.
- intros a b A Done E Time Origin Live ep Ep Kind Arm Ge.
split;[|exact(Finish a b A Done E Time Origin Live ep Ep Kind Arm Ge)].
destruct Origin as(pre & Past & On & Cut & Same & History).
destruct(Heads pre History On Cut)as((Bank & Keys) & _).
exists pre;exact(conj Past(conj On(conj Cut(conj Same(conj Bank
(payment_active_key bs tx msg fence first pre Keys)))))).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live.
pose proof(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live)as Write.
split;[intro I;exact(Write I owns (or_introl eq_refl) (fun _ _ X=>X))|intro Reader].
destruct Origin as(pre & Past & On & Cut & Same & History).
split;[exists pre;exact(conj Past(conj On(conj Cut(conj Same(proj1(proj1(Heads pre History On Cut)))))))|].
assert(Span:List.In(w2n op)packet_ranges ->
copy_ready a /\forall ev,active_child a ev ->store_range_check(memory a)ev=true).
{ intro Range;exact(payment_dispatch_ranges start a pre Code (reached_trans _ _ _ _ _ _ At A) Same
(Fuel pre Past On Cut History a op Same A Fetch (or_introl Range))). }
split;intro Byte;assert(Range:List.In(w2n op)packet_ranges)by(unfold packet_ranges;cbn[List.In];intuition congruence).
+ exact(proj1(Span Range)).
+ exact(proj2(Span Range)).
Qed.
End Driver.
End QoC.

Module QYT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 Qd5 Qap QaT QbF QaK Qcq QAR QaE QbA QQ QaR QdF Qai Qer Qjg Qjy QhA QJ Qac Qag QSd QWY QBa QtJ QoC Qra QmD QNY QGf QJJ QW3 QQD Qqa Qrz Qqt Qdw QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QLZ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.



End Driver.
End QYT.

Module QaF0.
Import QaI2 Qy2 Q8x QaCa.
Import Qkd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj2 QkP Q2B Qas QhB Qp7 QiZ Qh3 Qiy QaT Qfm Qbf QbF QcY Qaj Qdl QaK Qak Qeq QaE Qb1 QbA QQ QaR QcQ QdF Qab QsZ Qul Qai QaN Qer QwJ QFz QCD Qjg Qjy QhA Qty QrD QJ Qac Qag QSd Q4j QJJ QUD QFm QtK QIC QpP QacE QeB Qaa QN Qzh QG QaF QbD.
Import QmD.
Import QLZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qqi QGg.
Local Opaque evaluate guest_table guestAst.
Theorem protected_initial_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start(cut+1) ->saved_pair_words QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->completed_authorizations start cut ->
timed_transfer_sites start (cut+1) ->
cut+1<=clock head ->
(root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head) ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head) ((ev,rec)::tail)) ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head).
Proof.
intros D start At U P Ready Auth Prologue Low Head.
pose proof(timed_driver_packet_fields_timed_exited input ctxt s0 k cut head D U P Ready Auth Prologue At Low)as Seed.
pose proof Prologue as Transfers.
pose proof(proj1(completed_authorizations_up start cut (cut+1) ltac:(lia) Auth))as Rows.
pose proof(payment_root_at_timed_exited input ctxt s0 k (cut+1) D (setter_tables_next _ _ Ready) Rows Transfers U P head ltac:(lia) At)as Root.
pose proof(return_prepared_authorization_fields input ctxt s0 k cut D U P (proj2 Auth))as Fields.
pose proof(payment_root_placement_timed_exited input ctxt s0 k cut D U P
(return_guarded_depth_operands input ctxt s0 k cut D U P Ready
(return_preparation_field_authorizations input ctxt s0 k cut _(fun ev a H=>or_introl H)D Fields))
(setter_tables_next _ _ Ready) Rows Transfers head At Low)as RootPlace.
exact(placed_storage_initial input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D At U P ltac:(lia) Root RootPlace Seed Head).
Qed.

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
Import ListNotations.
Import Qaw Qj2 Qcx QkM QhU QhY Qas Qre QbHH QaE QaR QdF Qai Qahd Qjg Qjy QhA Qty QJ QSd Qkf Qb5U QJJ Qqi QpP Qcp3 QaH Q4c Qam Qar QG Qad Qdo.
Import Qao9 Qrl.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QW3 QGg.
Local Opaque evaluate guestAst.
Theorem storage_sites_from_entry_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start(cut+1) ->saved_pair_words QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->completed_authorizations start cut ->
timed_transfer_sites start (cut+1) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
payment_packets start head (cut+1) bs tx msg fence first Live ->
storage_transitions start head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live ->
receipt_packet_cases start head (cut+1) bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head (cut+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Before After Initial Packets Steps.
refine(protected_sites input ctxt s0 k head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live D At Before After _ Packets Steps).
intro Time;refine(protected_initial_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first D At U P Ready Auth Prologue Time _).
intros Root Fields ev rec tail Chain.
destruct(Initial Time)as[(address & ws & item & Active & Seed & W & Low & Place)|[
(old & ws & item & kb & hp & oldTx & oldMsg & address & Cache & H & Early & Prefix & Place & Gaps & Journal & State)|[(ws & kb & X & Bundle)|Chains]]].
- exact(storage_head_empty (initial_frames head) bs pl rows n bo arr tx log buf msg fence first address ws item _ Active Seed W Low Place Before).
- exact(storage_head_inherited old head bs pl rows n bo arr tx log buf msg fence first ws item kb hp oldTx oldMsg address
Root Fields Cache H Early Prefix Place Gaps Journal ltac:(lia) State ev rec tail Chain).
- exact(root_bundle_head head bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Root Fields Bundle ev rec tail Chain).
- exact(Chains ev rec tail Chain).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QqO Qj2 Qr8 QsA Qas Qav QhB QiZ Qh3 Qiy Qap QaT QZ Qfm Qbf QbF QcY Qih Qaj Qdl QaK Qcq Qak Qeq QaE QiL Qb1 QbA QQ QaR QcQ Qab QsZ Qai Qdv QaN Qer QFz Qjg Qjy QhA Qty QJ Qac Qag QSd Qags QcE6 QaIY Q4j QJJ QUD QFm QtK Qqi QW3 QpP QcE7 QcE8 Qhf Qi0 Qaa QaQ QN QG QaF QbD Ql7 Qay.
Import QmD.
Import QacE Qyb.
Import Qcx.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Import Q8R QGg.
Local Opaque evaluate guest_table guestAst.
Theorem storage_sites_remaining_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start(cut+1) ->saved_pair_words QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->completed_authorizations start cut ->
timed_transfer_sites start (cut+1) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
payment_packets start head (cut+1) bs tx msg fence first Live ->
storage_remaining start head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live ->
receipt_packet_cases start head (cut+1) bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head (cut+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Packets Steps.
exact(storage_sites_from_entry_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live
D At U P Ready Auth Prologue Before After Initial Packets
(memory_transitions input ctxt s0 k head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live
D At U P Front Before After Steps)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj2 Qr8 QmQ Qas Qap QaT Qfm Qbf QbF QcY Qaj QaK Qcq Qak QaO Qeq QaE Qb1 QbA QQ QaR QdF Qab Qai QaN Qer Qjg Qjy QhA Qty QrD QJ Qac QSd QBa QmD QJJ QUD Qqi QW3 Q8R Qdx QN QG QaF.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Import QQD QGg.
Local Opaque evaluate guest_table guestAst.
Theorem storage_sites_writers_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start(cut+1) ->saved_pair_words QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->completed_authorizations start cut ->
timed_transfer_sites start (cut+1) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
payment_meter_origin head cut Live ->payment_packets start head (cut+1) bs tx msg fence first Live ->storage_buffers head (cut+1+1) Live ->
storage_writer_steps start head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live ->
receipt_packet_cases start head (cut+1) bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head (cut+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Packets Buff Steps.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
exact(storage_sites_remaining_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live
D At U P Ready Auth Prologue Front Before After Initial Packets
(remaining_from_writers start head cut bs pl rows n bo arr tx log buf msg fence first Live M Fuel Buff Steps)).
Qed.
Theorem storage_sites_guarded_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start(cut+1) ->saved_pair_words QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->completed_authorizations start cut ->
timed_transfer_sites start (cut+1) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
payment_meter_origin head cut Live ->
(forall high,cut<=high ->
(receipt_packet_cases start head (high+1+1) bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head (high+1+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live) ->
payment_packets start head (high+1) bs tx msg fence first Live /\
storage_buffers head (high+1+1) Live /\
storage_writer_steps start head (high+1) bs pl rows n bo arr tx log buf msg fence first Live) ->
receipt_packet_cases start head (cut+1) bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head (cut+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Rule.
enough(All:forall (budget:nat) high,cut<=high ->clock head<high+1+N.of_nat budget ->
unpaired_releases_from QG.entry_call start(high+1) ->
saved_pair_words QG.entry_call start(high+1) ->
receipt_packet_cases start head (high+1) bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head (high+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live)
by exact(All (N.to_nat(clock head)) cut ltac:(lia) ltac:(lia) U P).
induction budget as[|budget IH];intros high H Size Uh Ph.
- split.
+ intros x y j Past On Run Next Lx Hx Ly Low.
pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Le.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T;lia.
+ intros x Past On Time.
pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past));lia.
- destruct(raised_transaction_cut _ _ _ Uh Ph)as(Up & Sp).
destruct(Rule high H (IH (high+1) ltac:(lia) ltac:(lia) Up Sp))as(Packets & Buff & Steps).
refine(storage_sites_writers_timed_exited input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first Live
D At Uh Ph (setter_tables_up _ (cut+1) (high+1) ltac:(lia) Ready) _ (timed_transfer_sites_up _ (cut+1)(high+1) ltac:(lia) Prologue) Front Before After _ _ Packets Buff Steps).
+ exact(completed_authorizations_up start cut high H Auth).
+ intro Time;exact(Initial ltac:(lia)).
+ intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qj2 QmQ QsA Qgu Qas Qc5 Qd5 Qap QaT QbF QaK Qcq QAR QaE QbA QQ QaR QdF Qai Qer Qjg Qjy QhA Qty QJ Qac Qag QSd QWY QBa QtJ QoC Qra QmD QNY QGf QJJ QW3 QQD Qqa Qrz Qqt Qdw QeB QaQ QN QjX QG QbD Qaz Qdp.
Import QLZ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QYT QGg.
Local Opaque evaluate guest_table guestAst.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.
Lemma payment_protected_sites_timed_exited (start s:state 64 HostMemory.HostMemory) lower:
(forall high,lower<=high ->payment_startup start (high+1)) ->code start=guest_table ->reached QG.entry_call start driver s ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning s bs tx msg fence first owns ->receipt_root_query s msg owns ->
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) ->
(forall child,active_child s child ->child_message_links s child msg) ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
payment_meter_origin s lower L ->
receipt_creation_bindings start s (lower+1) bs tx msg fence first (payment_history L s) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
forall input ctxt s0 k, evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->completed_authorizations start lower ->
timed_transfer_sites start (lower+1) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(lower+1<=clock s ->storage_entry s bs pl rows n bo arr tx log buf msg fence first) ->
(forall high,lower<=high ->
(receipt_packet_cases start s (high+1+1) bs tx msg fence first L pl rows n bo arr log buf /\
receipt_access_sites start s (high+1+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L) ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->high+1+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
packet_writer_regions s (lower+1) bs tx msg fence first L ->
storage_writer_steps start s (high+1) bs pl rows n bo arr tx log buf msg fence first L) ->
receipt_packet_cases start s (lower+1) bs tx msg fence first L pl rows n bo arr log buf /\
receipt_access_sites start s (lower+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step Dispatch input ctxt s0 k D Eq U P Ready Auth Prologue Front Before After Entry Rule.
subst start.
refine(storage_sites_guarded_timed_exited input ctxt s0 k s lower bs pl rows n bo arr tx log buf msg fence first L
D At U P Ready Auth Prologue Front Before After Entry Fuel _).
intros high H Pair.
assert(Heads:forall x,live_history L s x ->enters_loop frame_guard x=true ->high+1+1<=clock x ->
payment_active_head (set_clock k s0) s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(payment_iteration_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(set_clock k s0) s (high+1) (Seed high H) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _ (conj _ (conj Pair _)) _).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time (pre & Past & On & Cut & Same & Hist) Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(Earlier:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)
(ex_intro _ pre (conj Past(conj On(conj Earlier(conj Same Hist))))) Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
split;[intros x Hist On Time;exact(proj1(proj2(Heads x Hist On Time)))|].
split;[|exact(Rule high H Pair Heads (payment_pass bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns (set_clock k s0) s lower Code At Empty M Own Room Target Balance Fuel Dispatch))].
intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e & r & tail & root & stack & Exec & _ & _ & _ & _ & Buf & _).
change(placed_frame_buffer(state_frame a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold active_child in E,Active.
rewrite(f_equal (@globals 64 _) Same:globals a=globals x),E in Active;injection Active as <-;exact Buf.
Qed.
End Driver.
End QaF0.

Module QaxT.
Import QuX QQ3 Qgk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qik Q1I QVW Qvb Qayi Q5O QaAh Qas QT Qah QU Q4y Qee QaT Qjf QaE Qa4 Qahf QQ QbO QaN Qer Qct QJ Qac Qag Qrl QUO Qlp QmC Qqy QN QaF Qxl Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QFN QxE Qar.
Section TrackCache.
Context (cacheTag:storage_pin).
Lemma launch_dispatch_snapshot (s u:S) op bs pl rows n bo arr tx log buf msg fence first ws kb X:
let Q:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
(forall h t r,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
finish_or_error r ->(forall v,r=Some(panSem.Return v) ->state_frame u=state_frame t) ->(Q t /\Qgk.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t)) ->
Q u /\Qgk.account_snapshot s u bs tx.
Proof.
intros Q M Before After K Fetch Call Step.
split.
{ refine(launch_bundle_dispatch cacheTag s u op bs pl rows n bo arr tx log buf msg fence first ws kb X M Before After K Fetch Call _).
intros h t r At Eq Run Flow End.
destruct(Step h t r At Eq Run Flow End)as((P & _) & Err);exact(conj P Err). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(j & W).
pose proof(reached_dispatch_entry _ s s u(n2w op)(proj1 M)(reached_root _ _) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(dispatch_entry s(n2w op))=guest_table)by exact(proj1 M).
destruct(frame_call_execution s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- assert(Body:exists h t value,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return value),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_return _ s _ z op rv C Cen Hop DL Run)|exact(call_handler_return4 _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h & t & v & At & En & Hr & Fin).
exact(account_snapshot_frame s t (set_locals (locals s) z) bs tx Fin
(proj2(proj1(Step h t _ At En Hr I (fun _ _=>Fin))))).
- assert(Body:exists h t,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_exception _ s _ z op exn C Cen Hop DL Run)|exact(call_handler_exception4 _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as((Layout & Snap) & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(mapped_preserved _ (dispatch_entry s(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
refine(account_snapshot_frame s last u bs tx End _).
refine(account_snapshot_trans s entry last bs tx (account_snapshot_frame s t entry bs tx Fin Snap) _).
exact(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X entry last
(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)
D B (fun a Bound=>Words a ltac:(lia))).
Qed.
End TrackCache.
End QaxT.

Module QbA5.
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
Import Qaw QaQR Qas QY QT QU QpJ QZ QaE QQ Qab QJ QajS Qa0Q Qgk QaGz Qhr Qbh QaH QN Qam QG Qaz QaJ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma region_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp reg len:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
message_table_regions bs pl rows n bo arr tx log builder fence first reg len ->
w2n bs+80<=w2n reg ->w2n reg+len<=w2n tx ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n reg \/w2n reg+len<=w2n a) ->memory t a=memory s a) ->
Qgk.account_snapshot s t bs tx.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & W & Group & _)
H D B Own Before After Keep.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
refine(kept_account_snapshot s t bs tx hp old D B Bl _ _).
- intros i J;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b size Seg)as(_ & _ & End).
pose proof(proj2(proj1 Group r I)reg len b size Own Seg)as Apart.
unfold contained_word in Cell;unfold segment_apart in Apart;apply Keep;lia.
Qed.

Theorem transient_journal_snapshot {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->floored_rows s bs pl rows n bo arr tx rowfloor log kbuf address (BuilderKeyBuffer buf) msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 64=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
((exists value,has_word s(strlit "value")value /\reached QG.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(function_body guestFn_jdel)s /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
Qgk.account_snapshot s t bs tx.
Proof.
intros Ms (prior & (rn & N & _ & D & _ & R & O & _) & _) Before After Slot T K Cases Post.
set(owns:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
assert(Own:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame QG.entry_call start s t hp log tab (block_key_address bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(account_snapshot_trans s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp log journal_bytes R H De Be Own Before After (fun a E Gap=>Jf a (or_introl E) ltac:(lia))) _).
refine(account_snapshot_frame en fin t bs tx Ft _).
refine(tx_mutation_snapshot en fin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(Build_record_table 64 52 56 8) tab rv Pen
ltac:(cbn;auto 10) Se (path_mapped _ _ _ _ Ms AtE) Te _).
left;exists (block_key_address bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jdel_writer_frame QG.entry_call start s t hp log tab (block_key_address bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(region_snapshot s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp log journal_bytes R H Dom Byte Own Before After _).
intros a _ _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
+ destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(account_snapshot_trans s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp log journal_bytes R H De Be Own Before After (fun a E Gap=>Jf a (or_introl E) ltac:(lia))) _).
refine(account_snapshot_frame en fin t bs tx Ft _).
refine(tx_mutation_snapshot en fin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(Build_record_table 64 52 56 8) tab rv Pen
ltac:(cbn;auto 10) Se (path_mapped _ _ _ _ Ms AtE) Te _).
now right.
Qed.
End QbA5.

Module Qcfw.
Import Quj.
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
Import Qfy QbP Qbl QaA QFl QaDQ Qa1N QaKD Qbwy Qdy Qas QT QU Qod QcS QB2 QnR QsY QpJ Qlu QkO QaE QQ Qa6 Qa9 Qat Qab Qyp Qhk Qaf Qan Qbp4 QJ Qg2 QbA5 Qgk Qaa QaH QN Qa7 QG Qaz Qbv QzP Qad Qau Q7b Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.


Import list.
Import alist.




Lemma key_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t (w2n buf)52 ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
Qgk.account_snapshot s t bs tx.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp & old & fresh & warm & H & _).
refine(region_snapshot s t bs pl rows n bo arr tx log builder msg fence first hp buf 64 RM H D B _ Low High _).
- left;apply active_key_region.
- intros a End Away;apply W;lia.
Qed.
Theorem transient_tail_snapshot {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word u(strlit "k")(block_key_address bs) ->
floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->Qgk.account_snapshot u t bs tx.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(account_snapshot_trans u en _ bs tx (account_snapshot_frame u u en bs tx eq_refl (account_snapshot_start u bs tx)) _).
refine(account_snapshot_frame en z (empty_locals(set_locals(locals u)z)) bs tx eq_refl _).
refine(transient_journal_snapshot start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _ (runtime_msg_state_frame (empty_locals(set_locals(locals u)z)) z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qhk.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;exact(conj Visit Body).
Qed.
Theorem transient_snapshot {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->Qgk.account_snapshot e t bs tx.
Proof.
intros builder P M0 At (Early & _) KeyGap After Sk So Rows Run Post.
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
pose proof(QkO.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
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
pose proof(key_snapshot e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia)
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W R)as Pair2.
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with |-Qgk.account_snapshot _ ?last _ _=>
pose proof(runtime_msg_state_frame last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;
refine(account_snapshot_frame e t2 last bs tx eq_refl _) end.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(account_snapshot_trans e x2 t2 bs tx Pair2 _).
exact(transient_tail_snapshot start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) Before After K2 R2 Ey Tables2).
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
lazymatch goal with |-Qgk.account_snapshot _ ?last _ _=>
pose proof(runtime_msg_state_frame last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;
refine(account_snapshot_frame e t4 last bs tx eq_refl _) end.
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
refine(account_snapshot_trans e x2 t4 bs tx Pair2 _).
refine(account_snapshot_trans x2 x5 t4 bs tx _ _).
+ pose proof R2 as(_ & (_ & _ & _ & _ & _ & RM2 & _) & _).
pose proof R5 as(_ & (_ & _ & _ & _ & _ & RM5 & _) & _).
refine(region_snapshot x2 x5 bs pl rows n bo arr tx log builder msg fence first h log journal_bytes RM2 _ (eq_trans D5 D4') (eq_trans B5 B4) ltac:(left;left;right;right;right;left;right;split;reflexivity) Before After (fun a E _=>Keep a E)).
unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ exact(transient_tail_snapshot start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qcfw.

Module Qdyx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qaw Qht QdZ Qbl Qa5D QJb QVW QaO3 QFl Qan3 Qbp6 QaEp Qa24 QaRB Qas QY QT QaW Qvv QpJ QZ Qaq QkO QaE Qa4 Qlr QQ Qa6 QPs QeT Qab QeM Qhk Qct QJ Qag QaiA Qcfw QbA5 Qgk QlY QaMA Qaa QN Qam QqF Qa7 QG Qxl Qaz Qbv Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem tstore_snapshot {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
startup_stack h ev rec ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
Q t /\Qgk.account_snapshot h t bs tx /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory h a) /\startup_stack t ev rec.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
assert(Adr:contained_word tx 72 (tx+n2w 64)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a (_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell;change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\Qgk.account_snapshot h x bs tx /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\startup_stack x ev rec).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & PairX & Slot & Current).
split;[|split].
2:{ pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(top & _ & _ & _ & Ptr & _).
refine(account_snapshot_trans h x y bs tx PairX
(region_snapshot x y bs pl rows n bo arr tx log builder msg fence first top log journal_bytes RM Ptr D B
ltac:(left;left;right;right;right;left;right;split;reflexivity) Before After _)).
intros a _ _;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(startup_stack_data x y ev rec E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj Rows(conj (account_snapshot_start h bs tx)(conj (fun _ _=>eq_refl) Live))) Run _).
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
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(top & _ & _ & _ & Ptr & _ & MaxX & _).
refine(account_snapshot_trans h x z bs tx PairX
(region_snapshot x z bs pl rows n bo arr tx log builder msg fence first top log journal_bytes RM Ptr D B
ltac:(left;left;right;right;right;left;right;split;reflexivity) Before After _)).
intros a End _;apply LowW;exact(N.le_trans _ _ _ End MaxX). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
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
+ pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(top & _ & _ & _ & Ptr & _).
refine(account_snapshot_trans h x z bs tx PairX
(heap_interval_accounts x z bs pl rows n bo arr tx log builder msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ W=>W) D B _)).
intros hi a _ L0 _ _ _;apply Words;right;lia.
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* apply(transient_stack x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
pose proof(transient_stack x z ev rec Fr Current (transient_frame_keys x z args b ls rt o C En Body)
(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(QqF.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qhk.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
refine(account_snapshot_trans h x z bs tx PairX _).
refine(account_snapshot_trans x en z bs tx (account_snapshot_frame x x en bs tx eq_refl (account_snapshot_start x bs tx)) _).
exact(transient_snapshot start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qhk.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body RMz).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qdyx.

Module Qcqc.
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
Import Qaw QaDe Qay4 QaAh QFl Qas QY QBA QBz Qvv QAu QpJ QaT Qaq Qtm QSC QaE QQ Qab Qct QJ Qg2 Qag QaiA Qags Qdyx Qgk QaH QN QG QaJ Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition dispatch_snapshot {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(y:state 64 F):=
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\
Qgk.account_snapshot s y bs tx.

Lemma dispatch_snapshot_keep {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first in
forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y.
Proof.
intros Q; intros x y [F0|(_ & D0 & B0 & Keys & _)] Mem (RM & Snap).
- split;[exact(runtime_msg_state_frame x y _ _ _ _ _ _ _ _ _ _ _ _ F0 RM)|exact(account_snapshot_frame s x y bs tx F0 Snap)].
- split.
+ exact(proj1(peers_low bs pl rows n bo arr tx log builder msg fence first x x y
(conj RM(read_peers_frame x x bs tx msg eq_refl)) D0 B0 (fun key J=>Keys key (in_or_app _ _ _ (or_introl J))) Mem)).
+ refine(account_snapshot_trans s x y bs tx Snap
(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ W=>W) D0 B0 _)).
intros a _ End _ _;exact(Mem a End).
Qed.

Theorem tstore_dispatch_snapshot input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo items:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
caller_table_links s ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
Qgk.account_snapshot s t bs tx.
Proof.
intros builder D start M Site After Fr Gap Lim Live Links Rows Fetch Run.
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & K0).
rewrite Bs in B;injection B as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Journal BT)as KeyGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first).
pose proof(dispatch_snapshot_keep s bs pl rows n bo arr tx log builder msg fence first)as Keep.
assert(Result:floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ exact(proj2(proj1(proj2 Result))). }
refine(placed_rows_dispatch Q Keep QG.entry_call start s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9) Site Fetch (path_mapped _ _ _ _ M Site) Fr Gap Lim Before After _ Run).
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
destruct(tstore_snapshot start h y bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo items ev rec kb r
M Hit Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Lo ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)
as(Ry & Snap & Same & St).
split;[exact Ry|split;[|exact St]].
pose proof Ry as(_ & (_ & _ & _ & _ & _ & RB & _) & _).
exact(conj RB(account_snapshot_trans s h y bs tx (account_snapshot_frame s s h bs tx Eq (account_snapshot_start s bs tx)) Snap)).
Qed.
End Qcqc.

Module Qbq2.
Import Qa0Q Qgk Qg2 QaH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QpE QaA Qpu QkF QRH QkM QaA6 Qas QY QT QU QdR QZ Qaq QQ Qg0 QcQ Qbz Qac QbE Qbx QzQ QN Qar QaJ Qc7 QhI Qad Qb2 Q3U Qae.
Import Qalp.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import alignment.
Theorem warm_address_snapshot {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r addr ret:
frame_record ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Qgk.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
refine(account_snapshot_frame s fin t bs tx FrT _).
refine(account_snapshot_trans s en fin bs tx (account_snapshot_frame s s en bs tx eq_refl(account_snapshot_start s bs tx)) _).
refine(nonblock_mutation_snapshot en fin bs pl rows n bo arr tx log builder msg fence first true
(Build_record_table 152 20 24 4) (table_address r) rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C) (or_introl eq_refl) S152 M eq_refl _).
left;exists addr,(n2w 1);exact(conj eq_refl(conj eq_refl SetCall)).
Qed.

Theorem warm_charge_snapshot {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r addr c ret:
frame_record ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Qgk.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(panLang.If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
refine(account_snapshot_frame s u t bs tx EndFrame _).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
refine(account_snapshot_frame s fin u bs tx Inner _).
refine(account_snapshot_trans s en fin bs tx (account_snapshot_frame s s en bs tx eq_refl(account_snapshot_start s bs tx)) _).
exact(warm_address_snapshot en fin ev bs pl rows n bo arr tx log builder msg fence first r addr rv Fr
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C) M Ev S168 S152 eq_refl WCall).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact(account_snapshot_start s bs tx).
Qed.

Lemma local_warm_snapshot {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->Qgk.account_snapshot s t bs tx.
Proof.
intros M(N & Ix & LF & LH) Addr Cw E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,Cw;rewrite Addr,Cw in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
refine(account_snapshot_frame s z t bs tx Ft _).
refine(account_snapshot_trans s en z bs tx (account_snapshot_frame s s en bs tx eq_refl(account_snapshot_start s bs tx)) _).
exact(warm_charge_snapshot en z ev bs pl rows n bo arr tx log builder msg fence first a(ev+n2w 240)%w c rv Fr
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) M Act S168 S152 eq_refl eq_refl Body).
Qed.
End Qbq2.

Module QcFd.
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
Import QkH Q2g Qik QkF Qcx QkM QhU Qvb Q3D Qb7 Qas QT Qah QU QZM Qap QaT Q33 Qak QQ QcP Qtl Qp3 Qxu QTk QJI QNF Qab Qai QjS Qaf QJ Qc9 Qg2 Qpa Qaa Qbh QaH QaQ QFw QN Qam QG Qad Qbk QsN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Lemma dispatch_witness_tri (base:word 64) input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_get_account)s ->
witness_cache_after_workspaces start base ->owns base 40 ->
w2n sponge_frontier<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
returning_witness_tables(function_body guestFn_get_account)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first owns /\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm & Ro & Fz) Read.
destruct(witness_dual input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl & Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qaa.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(dispatch_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qaa.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.

pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(h & os & fs & ws & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,H;rewrite H in Hh;injection Hh as <-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia) H Al ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below base en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.

Local Lemma tracked_account (base:word 64) input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
reached QG.entry_call start root scope ->
reached root scope(function_body guestFn_get_account)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n sponge_frontier<=w2n bs ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
returning_witness_tables root scope(fun u=>RM u /\RO u /\frozen owns base s u) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Mode Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(returning_account_frame_k input ctxt initial k root scope s t ret(fun u=>RM u /\RO u /\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A & B & C);exact(conj(runtime_msg_state_frame u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(owning_state_frame u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live & _);destruct Live as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A & B & C) Fr;split;[exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(owning_heap_frame u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(cache_tracked_below base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A & B & C) Opt.
destruct Mode as[(Kp & Kb)|(Kp & Kb)].
2:{ exact(resident_frozen root scope en last s base key v bs pl rows n bo arr tx log builder msg fence first owns
Ms At A B C BsR TxR MsgR (table_resident_key_frame s en tx 8 20 key Fr Kp)
(table_resident_key_frame s en bs 72 20 key Fr Kb)(Ad key Ka) Witness Opt). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(account_block_key_frame_k s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(cache_tri_optional_account_tables base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.

Theorem dispatch_account_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
pose proof Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Mode Ka
(dispatch_witness_tri ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
split.
{ apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros a L U0;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in Low;lia. }
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(get_account_heap_grows s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_account,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
End QcFd.

Module Qdyy.
Import QaoU Qbq2 Qgk QaiA Qaw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QdZ Qpu Q0k QaAK Q1I Qa66 QVW Qvb Qalp Qbz1 QFl QbIg QaA6 Qas Qel QU Qm6 Qpy Qav Qap QpJ QaT QZ Qcj Qak Qmg QaE Qi5 Qa4 QbC QqL QgM QQ QcP QcQ Qea Qab Qai Qct QJ Qc9 QhL Qac Qag QcFd Qaa QN QpO QG Qxl Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem account_storage_tail input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
witness_cache_after_workspaces start ws ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let C:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(ext=true ->forall en z v aa ak,
reached main sys (account_lookup_body ext) en ->guest_arenas en ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
lower<=clock z ->Rows en ->C en ->(startup_stack z ev rec /\Rows z /\C z) /\Qgk.account_snapshot en z bs tx) ->
Rows h ->C h ->(startup_stack t ev rec /\Rows t /\C t) /\(Qgk.account_snapshot h t bs tx).
Proof.
intros D start main Shape Ct Ch Sys At Work Bh Sponge U P Run Good Low Before After C Rows Code Init Ch0.
set(Snap:=fun x=>Qgk.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y (_ & (_ & _ & _ & _ & _ & RM & _) & _) Prior Dom Byte W.
refine(account_snapshot_trans h x y bs tx Prior
(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ Z=>Z) Dom Byte _)).
intros q _ End _ _;exact(W q End). }
assert(Op:forall x y,Rows x ->Snap x ->operand_heap x y ->Snap y).
{ intros x y R X (_ & D0 & B0 & W);exact(Advance x y R X D0 B0 W). }
pose proof(account_snapshot_start h bs tx)as Start.
assert(Transport:forall x y,state_frame y=state_frame x ->
(startup_stack x ev rec /\Rows x /\C x) /\(Snap x) ->(startup_stack y ev rec /\Rows y /\C y) /\(Snap y)).
{ intros x y Eq ((St & Rx & Cx) & Prev).
split;[|exact(account_snapshot_frame h x y bs tx Eq Prev)].
split;[exact(startup_stack_data x y ev rec(f_equal (@memory_globals _)Eq)St)|].
split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rx)|].
exact(placed_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Cx). }
assert(Operand:forall x y,operand_heap x y ->C x ->C y).
{ intros x y (G & Dom & Byte & Keep) (Placed & Cache).
split.
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Keep;change(w2n heap_limit)with scratchStart in Max;lia.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);
intros;now rewrite G. }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(DoneInv & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[split;[|exact(Op h t Init Start Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj (operand_rows h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Init)(Operand h t Done Ch0)))|apply(Transport l1 t F1)].
pose proof(Op h u1 Init Start Keep1)as Snap1.
pose proof(operand_rows h u1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep1 Init)as Rows1.
pose proof(Operand h u1 Keep1 Ch0)as C1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(Transport l2 l1 F2).
pose proof(Op u1 u2 Rows1 Snap1 Keep2)as Snap2.
pose proof(operand_rows u1 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep2 Rows1)as Rows2.
pose proof(Operand u1 u2 Keep2 C1)as C2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(DoneInv & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[split;[|exact(Op u2 l2 Rows2 Snap2 Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj (operand_rows u2 l2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Rows2)(Operand u2 l2 Done C2)))|apply(Transport l3 l2 F3)].
pose proof(Op u2 u3 Rows2 Snap2 Keep3)as Snap3.
pose proof(operand_rows u2 u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep3 Rows2)as Rows3.
pose proof(Operand u2 u3 Keep3 C2)as C3cache.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ split.
2:{ destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exact(Advance u3 l3 Rows3 Snap3 Dom Byte (proj2(proj2(stack_phrase_catalog_footprint chg u3 l3 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Lf)))). }
split;[exact(proj1(stack_phrase_catalog_footprint chg u3 l3 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Lf))|].
split;[|exact(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3) E Lf C3cache)].
exact(rows_stack_step chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr (proj1 LF3) E Lf Before After Rows3). }
pose proof(rows_stack_step chg u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr (proj1 LF3) E Logic.I Before After Rows3)as Rows4.
pose proof(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3) E Logic.I C3cache)as C4cache.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte (proj2(proj2(stack_phrase_catalog_footprint chg u3 u4 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Logic.I)))). }
pose proof(account_snapshot_trans h u4 u5 bs tx Snap4
(local_warm_snapshot u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c")
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5))as Snap5.
pose proof(local_warm_placed u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") ws item kb
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) C4cache A4 C4 E5)as C5.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
pose proof(bal_warm_rows u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") floor kbuf address lo items M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(account_lookup_name ext)=Some([(strlit "addr",One)],(account_lookup_body ext,account_lookup_shape ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(account_lookup_name ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(account_lookup_name ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Transport last l3 Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys (account_lookup_body ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(rows_frame_step u5 en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Rows5).
pose proof(placed_frame_eq u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Both:(startup_stack z ev rec /\Rows z /\C z) /\Qgk.account_snapshot en z bs tx).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body ltac:(lia) RowsE Cen).
- pose proof(get_account_snapshot input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) Sponge
(proj1(proj2(proj2(proj2 Ben)))) (ev+n2w 240)%w (or_introl(or_intror(conj Hi Fit))) Kaddr)as Sz.
split;[|exact Sz].
assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
split.
2:{ exact(dispatch_account_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Body ltac:(lia) Work Sponge _ (or_introl(conj Kp Kb)) Kaddr (proj2 Cen) (proj1 Cen)). }
exact(get_account_rows input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qaa.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) Sponge Before After _ Kp Kb Kaddr RowsE). }
destruct Both as(HZ & Sz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(startup_stack_data z u6 ev rec eq_refl (proj1 HZ))as St6.
split.
2:{
pose proof(account_snapshot_trans h en z bs tx (account_snapshot_frame h u5 en bs tx eq_refl Snap5) Sz)as Pass.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
refine(Advance u6 last _ (account_snapshot_frame h z u6 bs tx eq_refl Pass) Dom Byte
(proj2(proj2(stack_phrase_catalog_footprint T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf)))).
exact(rows_frame_step z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl (proj1(proj2 HZ))). }
split;[exact(proj1(stack_phrase_catalog_footprint T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf))|].
split.
2:{ exact(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf
(placed_frame_eq z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl (proj2(proj2 HZ)))). }
exact(rows_stack_step T u6 last ev rec 3 r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Ct (path_mapped _ _ _ _ Ms Next) Fr
(startup_stack_data z u6 ev rec eq_refl (proj1 HZ)) Tail Lf Before After
(rows_frame_step z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl (proj1(proj2 HZ)))).
Qed.
End Qdyy.

Module Qdyz.
Import Qg2 QaS.
Import QaiA Qbhk Qgk QaH Qaw QaJ Qan.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdu Qbl QaA QcSn QVW QFl QaDQ QT QU Qba QcS QpJ Qbg QFS QaE Qsl QQ Qcz Qat Qab Qbp Qag QTH QPQ QN Qaz Qao Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.


Theorem get_code_snapshot {F}(s t:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ret:
let buf:=block_key_address bs in
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
Qgk.account_snapshot s t bs tx.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(_ & (_ & _ & _ & _ & _ & (hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _) & _) & _).
assert(Interval:forall x y:state 64 F,
floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
memaddrs y=memaddrs x ->be y=be x ->
(forall p,w2n p+8<=w2n buf \/w2n buf+64<=w2n p ->memory y p=memory x p) ->
Qgk.account_snapshot x y bs tx).
{ intros x y (_ & (_ & _ & _ & _ & _ & RM & _) & _) Dom Byte K.
refine(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ W=>W) Dom Byte _).
intros p _ _ _ Safe;exact(K p(Safe Lo Hi)). }
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Interval s t Prefix D B(fun c _=>f_equal (fun m=>m c)(f_equal fst Data))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:floored_rows en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{ refine(operand_rows s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal (fun m=>m c)(f_equal fst Before))))). }
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(key_buffer_rows entry z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Lo Hi After Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around
(rows_frame_step en entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Pre))as Ck.
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(code_mark_rows u mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items buf Mu After (rows_frame_step z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Ck) Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(account_snapshot_trans s mid t bs tx _
(Interval mid t Imid D B(fun c _=>f_equal (fun m=>m c)(f_equal fst All)))).
pose proof Ck as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(account_snapshot_trans s u mid bs tx _
(transaction_read_snapshot u mid bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 40 52 56 8) "k" buf
(Qg2.runtime_msg_state_frame z u _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
ltac:(cbn;auto 8) Mu Key Write)).
refine(account_snapshot_frame s z u bs tx eq_refl _).
refine(account_snapshot_trans s en z bs tx
(Interval s en Prefix De Be(fun c _=>f_equal (fun m=>m c)(f_equal fst Before))) _).
destruct(evaluate_invariants _ _ _ _ Make)as(Dom & _ & Byte & _).
refine(Interval en z Pre Dom Byte _).
intros p Gap;apply Around;lia.
Qed.
End Qdyz.

Module QbEO.
Import QaoU Qdyz Qgk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH Qy0 Qpu Qb37 Qa66 Qa27 Qalp QczO Qc1 QFl Qas QT QU QaEo Qap QpJ QaT Qak QL8 QL7 QaE Qi5 QauZ Qsl QQ QcP Qa6 Qab Qai QJ Qc9 QhL Qg2 Qac QcFd QcEE Qrl Qaa QaH QN QG Qaz Qao.
Open Scope N_scope.
Import QFN QxE Qar.
Section TrackCache.
Context (cacheTag:storage_pin).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem relative_ext_storage input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target ws row kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
witness_cache_after_workspaces start ws ->placed_prefix ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
placed_prefix ef ws row kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\ Qgk.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr Mode Run Work Pc.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target).
{ destruct Mode as[H|(A & B)];[now left|right].
exact(conj(heap_account_read_frame true ex en tx target eq_refl A)(heap_block_read_frame ex en bs target eq_refl B)). }

destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Get:reached frame_dispatch_call sys(function_body guestFn_get_account)en).
{ eapply reached_trans;[exact Visit|rewrite Sh;exact In]. }
pose proof(placed_frame_eq ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pc)as Cen.
pose proof(dispatch_account_cache input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first
D Sys Get U P Body ltac:(lia) Work Sponge target (or_introl(conj Kp Kb)) Kaddr (proj2 Cen)(proj1 Cen))as PlaceZ.
pose proof(get_account_rows input ctxt s0 k en z v1 lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) Sponge Before After target Kp Kb Kaddr
(rows_frame_step ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Prefix))as CacheZ.
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(get_code_rows en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2 (rows_frame_step z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)
C2(proj1 Order)Gap After Me2 Sk Body2)as Cache2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
split.
{ pose proof(get_code_placed en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2
(placed_frame_eq z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl PlaceZ)
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Place2.
refine(placed_frame_eq z2 ef ws row kb bs pl rows n bo arr tx log builder msg fence first _ Place2).
exact(eq_trans Ft1(eq_trans Ft2 Final)). }
split.
2:{
pose proof(get_account_snapshot_mode input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Sponge
RMen target (or_introl(conj Kp Kb)) Kaddr)as Sacc.
pose proof(get_code_snapshot en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2 (rows_frame_step z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)
C2(proj1 Order)Gap After Me2 Sk Body2)as Scode.
refine(account_snapshot_trans ex en ef bs tx
(account_snapshot_frame ex ex en bs tx eq_refl(account_snapshot_start ex bs tx)) _).
refine(account_snapshot_trans en en2 ef bs tx (account_snapshot_frame en z en2 bs tx eq_refl Sacc) _).
exact(account_snapshot_frame en2 z2 ef bs tx (eq_trans Ft1(eq_trans Ft2 Final)) Scode). }
apply(rows_frame_step last1 ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft1).
apply(rows_frame_step last2 last1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft2).
exact(rows_frame_step u2 last2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Final(rows_frame_step z2 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Cache2)).
Qed.

Lemma bundle_ext_read input ctxt s0 k lower sys ex ef v bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
fixed_read_seed ex bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
pinned_bundle cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->
preserves_reservations ex ef bs tx msg fence first /\
pinned_bundle cacheTag ef bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Gap After Work (key & Floor & Order & (RM & Cache & Idx) & Addr & Lookup) Run
(RT & item & address & inner & Pc & Gaps & Loc & High & Rows & Sep).
assert(Keep:preserves_reservations ex ef bs tx msg fence first).
{ intros own R;exact(proj1(receipt_ext_packet X input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first key
D (reached_trans _ _ _ _ _ _ Sys Visit) U P Time Floor RM Cache Idx Order Addr Lookup Run own R)). }
split;[exact Keep|].
destruct(relative_ext_storage input ctxt s0 k sys ex ef v lower first(n2w 0)address(pin_floor tx cacheTag)inner bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first key ws item kb
D Sys Visit U P Time Floor Gap After Rows RM Cache Idx Order Addr Lookup Run Work Pc)as(Post & Next & Snap).
split;[split;[exact(Keep X RT)|]|exact Snap].
exists item,address,inner;exact(conj Post(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End TrackCache.
End QbEO.

Module Qc0e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalp Qas QT QU Qap QpJ QaT QaE Qsl Qa6 Qai QJ Qc9 QhL QbEO Qgk QaH QN QG Qaz Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem dispatch_ext_storage input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target ws row kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
witness_cache_after_workspaces start ws ->placed_prefix ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
placed_prefix ef ws row kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\ Qgk.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run Work Pc.
exact(relative_ext_storage input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first target ws row kb
D Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr (or_introl(conj High Fit)) Run Work Pc).
Qed.
End Qc0e.

Module QdyA.
Import Qxl QaoU Qbq2 Qgk QaiA Qaw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu QaAK Q1I QZ7 QbgB QVW Qvb Qalp Qbz1 QFl QbIg QaA6 Qnc Qas Qel QY QU Qav QpJ Qcj Qcq Qak Qmg QaE Qa4 QbC QqL QgM QQ QcP QcQ Qea Qab Qai QJ Qac Qbx Qaa QN QG Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem copy_charge_storage input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let Place:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Place h ->floored_rows h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
Qgk.account_snapshot h t bs tx /\bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Place t \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,Qgk.account_snapshot h u bs tx /\reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Place u /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Before After Place Init Rows Run0 Good Low.
set(Floors:=fun x:state 64 HostMemory=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
set(Snap:=fun x=>Qgk.account_snapshot h x bs tx).
assert(Advance:forall x y,Floors x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall cell,w2n cell+8<=scratchStart ->memory y cell=memory x cell) ->Snap y).
{ intros x y (_ & (_ & _ & _ & _ & _ & RM & _) & _) Prior Dom Byte W.
refine(account_snapshot_trans h x y bs tx Prior
(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ Z=>Z) Dom Byte _)).
intros cell _ End _ _;exact(W cell End). }
assert(Op:forall x y,Floors x ->Snap x ->operand_heap x y ->Snap y).
{ intros x y R X (_ & D0 & B0 & W);exact(Advance x y R X D0 B0 W). }
pose proof(account_snapshot_start h bs tx)as Start.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Operand:forall x y,operand_heap x y ->Place x ->Place y).
{ intros x y (G & Dom & Byte & Keep) (Placed & Cache).
split.
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros ptr _ Bound;apply Keep;change(w2n heap_limit)with scratchStart in Max;lia.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);
intros;now rewrite G. }
destruct(copy_binding_reads h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact(Op h t Rows Start H)|];split;[exact Done|];split;[exact(operand_rows h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H Rows)|exact(Operand h t H Init)]. }
pose proof(Operand h u3 H3 Init)as Cache3.
pose proof(operand_rows h u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H3 Rows)as Rows3.
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
pose proof(Op h u3 Rows Start H3)as Snap3.
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exact(account_snapshot_frame h l3 t bs tx F3 (Advance u3 l3 Rows3 Snap3 Dom Byte
(proj2(proj2(stack_phrase_catalog_footprint copy_charge u3 l3 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Lf))))). }
split.
2:{ split.
{ exact(rows_frame_step l3 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F3 (rows_stack_step copy_charge u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr (proj1 LF3) E Lf Before After Rows3)). }
{ exact(placed_frame_eq l3 t ws item kb bs pl rows n bo arr tx log builder msg fence first F3 (placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first copy_charge u3 l3 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Lf Cache3)). } }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(rows_stack_step copy_charge u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr (proj1 LF3) E Logic.I Before After Rows3)as Rows4.
pose proof(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first copy_charge u3 u4 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Logic.I Cache3)as Cache4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
pose proof(bal_warm_rows u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") floor kbuf address lo items
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5 Before After Rows4)as Rows5.
pose proof(local_warm_placed u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") ws item kb
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) Cache4 A4 C4 E5)as Cache5.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
pose proof(proj2(buffered_phrase copy_charge u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte (proj2(proj2(stack_phrase_catalog_footprint copy_charge u3 u4 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Logic.I)))). }
pose proof(account_snapshot_trans h u4 u5 bs tx Snap4
(local_warm_snapshot u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc")
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5))as Snap5.
exists u5,l3,aa,ak;split;[exact Snap5|];split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
exact(conj Cache5(conj A5(conj R5 F3))).
Qed.
End QdyA.

Module QdyB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu QZ7 Q1G QbgF QVW QpA Qnc Qel QY QT Qxe Qa8c QZ Qaq Qcq Qa4 QbC QqL QQ QcQ Qea Qab Qct Qan QJ Qbt Qag QN QpO QgD Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first:word 64).
Hypothesis Nest:nested_frames root stack ((ev,rec)::tail).
Variable Q:state 64 F->Prop.
Hypothesis Keep:forall x y,operand_heap x y ->Q x ->Q y.
Hypothesis Pc:forall x y r,checked_effects(effect_function stack_effect 3)copy_pc=true ->
mapped x ->frame_record ev ->startup_stack x ev rec ->evaluate(copy_pc,x)=(r,y) ->launch_flow r ->Q x ->Q y.
Definition copy_storage_end_inv (x:state 64 F):=
rj_inv h ev rec tail l bs tx msg fence first x /\placed_frame_buffer x ev /\Q x.

Lemma buffer_storage_end (x z:state 64 F) args p ls rt r:
panSem.code x=guest_table ->copy_storage_end_inv x ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->copy_storage_end_inv z.
Proof.
intros Cy (J & Buf & Cell) Span En Body Flow.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Buf as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1(proj1(proj1 J)))as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(rj_window_write x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(buffer_fields_transfer x z ev _ _ Buf).
+ now rewrite G.
+ intros i I;unfold gas_cell;apply High;unfold buffer_offset in I.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(Keep x z (conj G(conj D(conj B Low))) Cell).
Qed.

Lemma copy_storage_end (x z:state 64 F) r:
mapped x ->copy_storage_end_inv x ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->copy_storage_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_storage_end_inv).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & K);exact(conj(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(buffer_data_transfer s t ev E Fp)(Keep s t (conj(f_equal snd E)(conj D(conj H (fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))) K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(buffer_storage_end u y args p ls rt o (proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _ (reached_root _ _)B E Lf).
- destruct(Guard _ _ (reached_root _ _)B E Logic.I)as(I & Buf & K).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(checked_stack_keep y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(buffered_phrase copy_pc y z ev rec 3 r CheckPC My Fr (conj(proj1(proj1(proj1 I)))Buf) R Lf))|].
exact(Pc y z r CheckPC My Fr (proj1(proj1(proj1 I))) R Lf K).
Qed.
End Window.
End QdyB.

Module QdyC.
Import Qgk QaiA Qaw QEs QqO Qxl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ BBCopy Qpu QZ7 Qa8b QbnE Qa5F QaXI QaY6 Q1G Qbz4 QVW Qalp QcmX QFl Qas Qel QY QT QU Qm6 Qpy Qig QWp Qap QpJ QaT QZ Qaq Qcq Qak QaE Qa4 QbC Qom QaRU QQ QcP Qa6 QcQ Qea Qab Qai Qct Qan QJ Qc9 Qag QdyA QdyB Qc0e Qbx Qaa QN QG QgD Qaz Qao Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem copy_handler_storage input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=function_body guestFn_op_extcodecopy in
reached QG.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys fb h ->copy_ready h ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
let Rows:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let Place:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows h ->Place h ->(startup_stack t ev rec /\Rows t /\Place t) /\Qgk.account_snapshot h t bs tx.
Proof.
intros D start fb Sys At Ready Order Buf Bh Sponge U P KeyGap After Work Run Good Low Rows Place Init Cache.
set(Snap:=fun x=>Qgk.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y (_ & (_ & _ & _ & _ & _ & RM & _) & _) Prior Dom Byte W.
refine(account_snapshot_trans h x y bs tx Prior
(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ Z=>Z) Dom Byte _)).
intros q _ End _ _;exact(W q End). }
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(copy_charge_storage input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D Root Buf Bh U P Before After Cache Init Run Good Low)as[(SnapT & Done)|(Warm & x & last & a1 & b1 & SnapX & S & M & Bf & Ba & Bx & RowsX & CacheX & Addr & Rx & F)].
{ split;[|exact SnapT];exact(conj(proj1(proj1(proj1(proj1(proj2(proj1 Done))))))(proj2 Done)). }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(copy_expand_rows start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv floor kbuf address lo items
C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
pose proof(placed_copy_expand start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ws item kb
C Hit M Bx Bf Ba Ent Eval CacheX)as CacheY.
destruct(copy_expand_reads start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(bal_inv_frame h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D CodeSite U P ltac:(lia) Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(ext_high_record input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D CodeSite U P ltac:(lia) Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(light_ext_code_target input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia) Sponge Fr Gap Q RM Idx Order Kaddr (or_introl(conj Hi Fit)) Body)as((_ & Bz) & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Code:writer_seen fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;apply HighZ.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
destruct(dispatch_ext_storage input ctxt s0 k sys en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w ws item kb
D Sys (reached_trans _ _ _ _ _ _ At In) U P ltac:(lia) Sponge KeyGap After
(rows_frame_step y en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame RowsY)
RM CodeCache Idx Order Kaddr Hi Fit Body Work
(placed_frame_eq y en ws item kb bs pl rows n bo arr tx log builder msg fence first Frame CacheY))as(CacheZ & RowsZ & Sc).
assert(Sy:Snap y).
{ set(ue:=set_locals ls0(dec_clock x))in *.
assert(ReachedExp:reached QG.entry_call start expand_body ue).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(initialized_expansion_request start ue C ReachedExp)as(amount & Arg & Small).
destruct(expand_facts ue y ev rec amount rv M Fr Gap Ba Bf (proj1(proj1(proj1(proj2 Bx)))) Arg Small Eval)as(_ & _ & _ & _ & _ & LowY).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
exact(Advance x y RowsX SnapX Dom Byte LowY). }
pose proof(account_snapshot_trans h en z bs tx (account_snapshot_frame h y en bs tx Frame Sy) Sc)as Sz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(copy_ready_span h ev rec Mh Fr Gap (proj1(proj1(proj1(proj2 Bh)))) Buf Ready h eq_refl
(seen_journal_cells h ev (proj1 Mh) Warm Code) u Next site args w Here AtCall Bw). }
set(Qp:=fun st=>Rows st /\Place st /\Snap st).
assert(Keep:forall x y,operand_heap x y ->Qp x ->Qp y).
{ intros x0 y0 H (R0 & P0 & S0);split.
- exact(operand_rows x0 y0 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H R0).
- destruct H as(G & Dom & Byte & K).
split;[|exact(Advance x0 y0 R0 S0 Dom Byte K)].
refine(placed_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x0 y0 _ _ Dom Byte K P0);intros;now rewrite G. }
assert(Pc:forall x y r,checked_effects(effect_function stack_effect 3)copy_pc=true ->
mapped x ->frame_record ev ->startup_stack x ev rec ->evaluate(copy_pc,x)=(r,y) ->launch_flow r ->Qp x ->Qp y).
{ intros x0 y0 r1 C1 M1 F1 St E1 L1 (R1 & P1 & S1);split.
- exact(rows_stack_step copy_pc x0 y0 ev rec 3 r1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items C1 M1 F1 St E1 L1 Before After R1).
- split.
2:{ destruct(evaluate_invariants _ _ _ _ E1)as(Dom & _ & Byte & _).
exact(Advance x0 y0 R1 S1 Dom Byte
(proj2(proj2(stack_phrase_catalog_footprint copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1)))). }
exact(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1 P1). }
destruct(copy_storage_end h root stack ev rec tail l bs tx msg fence first N Qp Keep Pc u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(rj_frame z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz
(conj(rows_frame_step z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl RowsZ)
(conj (placed_frame_eq z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)(account_snapshot_frame h z u bs tx eq_refl Sz)))))
Span Tail Good)as(Last & _ & Rf0 & Pf0 & Sf0).
pose proof(eq_trans F Ft)as EndFrame.
split;[|exact(account_snapshot_frame h fin t bs tx EndFrame Sf0)].
split;[exact(startup_stack_data fin t ev rec (f_equal (@memory_globals _)EndFrame)(proj1(proj1(proj1 Last))))|].
exact(conj(rows_frame_step fin t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After EndFrame Rf0)
(placed_frame_eq fin t ws item kb bs pl rows n bo arr tx log builder msg fence first EndFrame Pf0)).
Qed.
End QdyC.

Module Qc0f.
Import Qcqc Qgk QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qpu Qalp QaAh Qbz0 QaO5 QFl QT Qh3 QWp Qiy Qap QpJ QaT QZ Qak QaE Qa4 Qef QQ QcP Qa6 QcQ QbO QjA Qab Qai Qct QJ Qc9 Qac Qdyy Qc0e Qhf Qaa QN QEg QG Qaz Qae.
Import BBCopy Qcq QaK QdyC.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.

Theorem account_dispatch_with_snapshot input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->copy_ready s) ->placed_frame_buffer s ev ->
reached QG.entry_call start frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
let Rows:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows s ->C s ->(Rows t /\C t) /\(Qgk.account_snapshot s t bs tx).
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1 X0)as St.
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & _).
assert(Byte:List.In op simple_ops)by(destruct Kind as[[->|[->| ->]]| ->];cbn;auto 8).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Branch:forall h y r,reached frame_dispatch_call s (function_body(simple_decl op)) h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
(startup_stack y ev rec /\Rows y /\C y) /\(Qgk.account_snapshot h y bs tx)).
2:{ pose(Q:=fun y=>dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first y).
assert(Return:Rows t /\Q t /\startup_stack t ev rec).
{ refine(placed_rows_dispatch Q (fun x y Frame W P0=>dispatch_snapshot_keep s bs pl rows n bo arr tx log builder msg fence first x y Frame W P0)
frame_dispatch_call s s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte (reached_root _ _) Fetch Ms Fr Gap Lo Before After _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H & Ry & _) & Snap).
pose proof Ry as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(conj Ry(conj _ H)).
exact(conj RM(account_snapshot_trans s h y bs tx (account_snapshot_frame s s h bs tx E(account_snapshot_start s bs tx))Snap)). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(simple_placed_cache frame_dispatch_call s s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
Byte (reached_root _ _) Fetch Ms Fr Lo Gap _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H & _ & Cy) & _);exact(conj H Cy). }
intros h y r Site Eq Run Good.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Call Run)as Sub.
assert(Ty:lower<=clock y)by lia.
pose proof(placed_frame_eq s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Pc)as Ch0.
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Rh.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_ & (X & R & _) & LF & Ih).
assert(Bh:bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
destruct Kind as[Kind| ->].
2:{ pose proof(Ready0 eq_refl)as Ready.
assert(BufH:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(ReadyH:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
exact(copy_handler_storage input ctxt s0 k s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D At Site ReadyH Order BufH Bh Floor U V GapKey After Work Run Good Ty Rh Ch0). }
destruct Kind as[->|[->| ->]].
- exact(account_storage_tail input ctxt s0 k _ bal_tail bal_charge false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_balance_shape(proj1 account_tails_checked) account_charge_checked At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E) Rh Ch0).
- exact(account_storage_tail input ctxt s0 k _ Qpu.hash_tail bal_charge false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E) Rh Ch0).
- refine(account_storage_tail input ctxt s0 k _ size_tail size_charge true s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) At Site Work Bh Floor U V Run Good Ty Before After _ Rh Ch0).
intros _ en z v aa ak AtCode Arena Ben Addr Body Low RowsEn CacheEn.
pose proof Ben as(_ & Jen & _ & (RM & CacheCode & Idx) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D (Qaa.reached_trans _ _ _ _ _ _ At AtCode) U V Low Floor N Jen RM CacheCode Idx Order Addr Hi Fit Body)as Jz.
destruct(dispatch_ext_storage input ctxt s0 k s en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w ws item kb
D At AtCode U V Low Floor GapKey After RowsEn RM CacheCode Idx Order Addr Hi Fit Body Work CacheEn)as(Cz & Rz & SnapZ).
exact(conj (conj (proj1(proj1(proj1 Jz)))(conj Rz Cz)) SnapZ).
Qed.

Theorem account_dispatch_storage input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->copy_ready s) ->placed_frame_buffer s ev ->
reached QG.entry_call start frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
let Rows:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows s ->C s ->Rows t /\C t.
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
exact(proj1(account_dispatch_with_snapshot input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items
D Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Init Pc)).
Qed.
End Qc0f.

Module QaI3.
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
Import Qmi QlA Qcx QhU QhY Qas QBA Qiy Qap QpJ QaT QaK Qak QaE QQ QcQ QxZ Qai QJ Qc0f Qkf QZF QpP QaEw Qags Qhf Qi0 QN QG.
Import BBCopy Qcq.
Import Qyb.
Import QWC.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem account_storage_head input ctxt s0 k lower op s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->copy_ready s) ->placed_frame_buffer s ev ->w2n sponge_frontier<=w2n bs ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->live_lookup_core s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n tx ->
lower<=clock t ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
preserves_regions s t bs tx msg fence first ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations t p b len ->packet_allocations s p b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t ((ev,rec)::tail) /\cache_motion s t.
Proof.
intros D start U P Site Kind Ready Buf Sponge (e & rr & aa & ak & _ & _ & _ & L) Core Journal After Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(Order & ws & item & _ & Work & _ & _ & Place & Cache & _).
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Step:forall address lo items,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items /\
cache_placed t ws bs /\live_cache t ws item).
{ intros address lo items Prev.
destruct(account_dispatch_storage input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak ws item kb first (n2w 0) address lo items
D Kind Ready Buf Site U P Sponge Order Nest X Reserved0 Handles (proj2 L) Fetch Run Time GapKey After Work Prev (conj Place Cache))as(Post & Pl & Live & _).
exact(conj Post(conj Pl Live)). }
refine(storage_rows_motion s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q (proj1 Cache) Curr)as(-> & ->).
destruct Old as(_ & _ & _ & address & lo & prior & _ & Hist & Fl & _).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items & Prev & _).
destruct(Step address lo items Prev)as(_ & Pl & Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End QaI3.

Module QdyD.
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
Import QkF QhY Qalp QnH.
Import Qcx Qas Qv6 QpJ QaE QbL Qkf QZF QpP Qhf Qi0 Qg7 QaH Qqy Qam Qar Qad QaX.
Import Qyb QaQ.
Import QWC.
Open Scope N_scope.

Theorem storage_after_cache_read {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first frames ->
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,packet_allocations s p b len ->owns b len /\w2n msg+176<=w2n b) ->
(forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
cache_record_gaps bs tx msg item ->
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(forall r,List.In r inner ->apart_from(instance_segments item)r) ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner /\
exists post,placed_prefix t ws post kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg post /\
forall hp,heap_ptr_at s hp ->cache_separation_step hp item post) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames /\cache_motion s t.
Proof.
intros builder Head LowLog After (_ & Live & _) Res Full Back Read.
destruct Head as((w & i & Gaps & _ & OldCache & _) & Loc & High & address & lo & prior & Low & R & Fl & Apart).
destruct(live_cache_unique s ws item w i Live OldCache)as(-> & ->).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof Lay as(Hp & _ & _ & _ & Tx & Fence & Msg & Bound & _).
assert(Inner:forall r,List.In r inner ->apart_from(instance_segments item)r).
{ intros r I b len c k Part Seg.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct(N.lt_ge_cases lo (w2n b+len))as[Large|Small].
- exact(Apart hp r Hp Rq (Reg r I) b len c k
(or_intror(conj Large(ex_intro _ ws(ex_intro _ item(conj Live Part))))) Seg).
- left;pose proof(Fl _ (Reg r I))as Min.
pose proof(proj1(inner_segment_span s hp r c k Rq Seg));lia. }
destruct(Read address lo inner Prev Gaps (Loc ws item Live) Inner)as((nextP & (rn & Data) & Floor) & post & (Placed & Cache) & NewGaps & Step).
pose proof(proj1 Cache)as Curr.
pose proof(Step hp Hp)as Grow.
split;[|exact(cache_motion_witness s t ws item post Live Curr Step)].
split;[exists ws,post;exact(conj NewGaps(conj Placed(conj Curr(cache_owns t ws post kb bs pl rows n bo arr tx log builder msg fence first Cache))))|].
split.
{ intros w q Now;destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
exact(Grow log journal_bytes LowLog ltac:(vm_compute;congruence) ltac:(lia) (Loc ws item Live)). }
split.
{ intros _ w q Now p r I b len Rel d size S Above.
destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
pose proof(Back p r I b len Rel)as Prev0.
pose proof Full as(owns & (h & os & fs & hot & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B) & Areas).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(Areas p r I b len Prev0)as(Own & Hi).
destruct(B b len Own)as(Lb & Sz & EndB).
refine(Grow b len Lb ltac:(lia) EndB _ d size S).
intros c k Part.
destruct(Gaps c k Part)as(_ & _ & [Top|Below]).
- exact(High Res ws item Live p r I b len Prev0 c k Part Top).
- right;lia. }
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_ & _ & _ & _ & (top & os & fs & hot & Post) & _ & Et & Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(inner_extended_sep t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q & _).
assert(q=r)by exact(reusable_address_unique t top h q r Q Ready Eq);subst q.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(_ & p0 & v & Hit & Rel)|(Above & w & it & Now & S)].
- exact(Apart hp r Hp Rq (Reg r I) b len c k (or_introl(conj Res(ex_intro _ p0(ex_intro _ v(conj Hit(Back p0 v Hit b len Rel)))))) Seg).
- destruct(live_cache_unique t ws post w it Curr Now)as(-> & ->).
destruct(inner_segment_span s hp r c k Rq Seg)as(Lc & WidthC & BoundC).
pose proof(Fl _ (Reg r I))as Min.
assert(Sep:forall d size,instance_segments item d size ->segment_apart c k d size).
{ intros d size Part;destruct(Inner r I d size c k Part Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia) ltac:(lia) BoundC Sep b len S);[right|left];assumption.
Qed.
End QdyD.

Module QbTe.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QdZ Qa0s Qjr Qel QT QtU QuM Qaq Qa4 QbC QQ Qea Qab QlH Qct Qan QJ Qac QN Qa7.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate guest_table guestAst.

Lemma load_exit_frame {F}(Q:state 64 F->Prop)(h t x z:state 64 F) ev rec site args body ls rt r v:
(forall a b,state_frame b=state_frame a ->Q a ->Q b) ->
(forall stmt a b o,checked_effects(effect_function stack_effect 5)stmt=true ->
mapped a ->frame_record ev ->startup_stack a ev rec ->
evaluate(stmt,a)=(o,b) ->launch_flow o ->Q a ->Q b) ->
mapped h ->frame_record ev ->startup_stack z ev rec ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Q z ->Q t.
Proof.
intros Frame Stack M Fr St Run Good At Here En Body PostZ.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(mapped_preserved _ _ _ _ Body Mx)as Mz.
destruct(first_mark_run storage_binding (strlit "get_storage") (function_body guestFn_op_sload)
storage_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
unfold storage_phrase in Rest.
apply lreach_deccall_inv in Rest;destruct Rest as[[-> ->]|(p & l & ty & w & u & _ & _ & _ & _ & Later)].
2:{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(storage_phrase,mid))as[out last]eqn:Exit.
destruct(caller_path_exit_frame _ _ _ _ _ Prefix out last Exit)as(end_ & Whole & Same).
rewrite Run in Whole;injection Whole as <- <-.
cbn[calls_here]in Here;destruct Here as(_ & Ha);subst args.
destruct En as(vs & Args & Look & Left).
unfold storage_phrase in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_ && _)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in *;set(entry:=s)in * end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as <- <-.
refine(Frame y t Same (Stack tail entry y result ltac:(vm_compute;reflexivity) Mz Fr St Post _ (Frame z entry eq_refl PostZ))).
destruct result;[exact Good|contradiction].
- injection Exit as <- <-;destruct Good.
Qed.
End QbTe.

Module QcFe.
Import QaJ Qa0Q Qgk QaiA Qaw QajS Qxl.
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
Import Qalp QFl QT QpJ Qaq QaE Qa4 QQ Qct Qan QJ QbTe QN Qa7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem load_exit_rows {F}(h t x z:state 64 F) ev rec site args body ls rt r v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address low inner:
let Rows:=fun st=>floored_rows st bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner in
let Place:=fun st=>placed_prefix st ws next kb bs pl rows n bo arr tx log builder msg fence first in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->frame_record ev ->startup_stack z ev rec ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Rows z ->Place z ->Rows t /\Place t /\Qgk.account_snapshot z t bs tx.
Proof.
intros Rows Place B L M Fr St Run Good At Here En Body R P.
refine(load_exit_frame (fun st=>Rows st /\Place st /\Qgk.account_snapshot z st bs tx) h t x z ev rec site args body ls rt r v
_ _ M Fr St Run Good At Here En Body (conj R (conj P (account_snapshot_start z bs tx)))).
- intros a b Eq (A & C & Snap);split.
+ exact(rows_frame_step a b bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Eq A).
+ split;[|exact(account_snapshot_frame z a b bs tx Eq Snap)].
exact(placed_frame_eq a b ws next kb bs pl rows n bo arr tx log builder msg fence first Eq C).
- intros stmt a b o Check Map Frame Stack E Flow (A & C & Snap);split.
+ exact(rows_stack_step stmt a b ev rec 5 o bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner Check Map Frame Stack E Flow B L A).
+ split.
2:{ pose proof A as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
refine(account_snapshot_trans z a b bs tx Snap
(interval_accounts a b bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ W=>W) D Byte _)).
intros p _ End _ _;exact(proj2(proj2(stack_phrase_catalog_footprint stmt a b ev rec 5 o Check Map Frame Stack E Flow)) p End). }
exact(placed_stack_phrase ws next kb bs pl rows n bo arr tx log builder msg fence first stmt a b ev rec 5 o Check Map Frame Stack E Flow C).
Qed.
End QcFe.

Module Qcqd.
Import QaJ Qa0Q Qgk QaiA Qaw QajS Qxl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qaw QkM QhU Qvb Qabi Qbe3 QFl QaDQ QLQ Qa9J QaOf Qgh Qc5 QT QpJ Qaq QaE QQ Qa6 Qac QN Qam Qaz Qbv Qad.
Import Qc1 Qhq QaGB.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Lemma load_warm_rows {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb prior kbuf address lo items:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n ws ->cache_placed c ws bs ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
Qgk.account_snapshot c t bs tx /\floored_rows t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
cache_placed t ws bs /\(remaining_links c tx ->remaining_links t tx) /\
preserves_reservations c t bs tx msg fence first /\
(forall addr,readable_block c bs addr ->readable_block t bs addr) /\
forall h,heap_ptr_at c h ->exists top,heap_ptr_at t top /\w2n h<=w2n top.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run.
destruct(readable_storage_warm_trace c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb
M Fr Ev Sk Car Links Order Prefix Run)
as((e & u & hp & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & E) & Records & _ & _ & Read & Post).
pose proof(key_buffer_rows c e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items
(proj1 Order) Gap After G D B W Rows)as Re.
split.
{ pose proof Re as(_ & (_ & _ & _ & _ & _ & Te & _) & _).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tc & _) & _).
refine(account_snapshot_frame c u t bs tx E _).
refine(account_snapshot_trans c e u bs tx _ _).
- refine(interval_accounts c e bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) Tc (fun _ _ R=>R) D B _).
intros p _ _ _ Safe;apply W;specialize(Safe (proj1 Order) Gap);lia.
- refine(nonblock_mutation_snapshot e u bs pl rows n bo arr tx log builder msg fence first true
(Build_record_table 160 52 56 4) _ rv Te (or_intror(or_introl eq_refl)) Slot Me T _).
left;exists (block_key_address bs),(n2w 1);auto. }
split.
{ exact(rows_frame_step u t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E
(warm_query_rows e u bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp (block_key_address bs) (n2w 1) rv
Me After Re (or_intror Slot) Tr H (or_intror Q) T K V Body)). }
pose proof Re as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
destruct(warm_query_owned e u bs tx msg fence first b hp _ _ rv
(message_table_regions bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto) ltac:(left;right;auto) ltac:(right;auto) Me Tables
(or_intror Slot) Tr H (or_intror Q) T K V Body)as(_ & Keep & _ & top & Ptr & Grow).
refine(conj Post(conj _(conj (proj2 Records)(conj _(conj Read _))))).
- refine(cache_placed_slab c t ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place _).
intros x L U;change(memory(state_frame t)x=memory c x);rewrite E;change(memory u x=memory c x).
rewrite(Keep (n2w 88)(w2n bs+80-88)x ltac:(left;left;do 5 right;auto)
ltac:(unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia)).
apply W;left;destruct Order;lia.
- pose proof Rows as(_ & (_ & _ & _ & _ & _ & Base & _) & _).
refine(preserve_reservations_trans c e t bs tx msg fence first
(buffer_reservations c e kb bs pl rows n bo arr tx log builder msg fence first Base K88 Fit Order G D B (fun ptr _ _ Safe=>W ptr Safe)) _).
refine(preserve_reservations_trans e u t bs tx msg fence first _ (preserve_reservations_frame u t bs tx msg fence first E)).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations e bs tx msg fence first base X Tables RX)as Joined.
apply(runtime_table_restriction u bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(warm_query_owned e u bs tx msg fence first b hp _ _ rv Ow
ltac:(left;left;left;left;split;reflexivity) ltac:(left;left;right;split;reflexivity) ltac:(left;right;split;reflexivity) Me Joined
(or_intror Slot) Tr H (or_intror Q) T K V Body)).
- intros h Hp;unfold heap_ptr_at in H,Hp;rewrite G,Hp in H;injection H as <-.
exists top;split;[change(heap_ptr_at(state_frame t)top);now rewrite E|exact Grow].
Qed.
End Qcqd.

Module QbTf.
Import QaJ Qa0Q Qgk QaiA Qaw QajS Qxl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QRH QFM Qa5D Qvb Qalp Qabi Qbe3 QaC7 QaDP QFl QaDQ Qan3 QLQ QT Qqq QsY QpJ Qaq QkO QaE Qa4 Qlr Qom QaUX Qef QQ Qa6 Qa9 QeT Qab QeM Qan QJ Qcqd QN Qa7 Qaz Qbv Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Definition load_prior {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr (base:word 64):=
floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\
placed_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
remaining_links x tx /\readable_block x bs addr /\exists hp,heap_ptr_at x hp /\w2n base<=w2n hp.

Theorem load_prior_writer {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base:
let P:=fun u=>load_prior u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
load_writers f=true ->lreach(function_body guestFn_op_sload)h site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
qbb h ev rec x ->P x ->
f<>strlit "get_storage" ->P z /\Qgk.account_snapshot x z bs tx.
Proof.
intros P Floor Low Before Gap After M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank (Rows & (Place & Prefix) & Marks & Read & top & Ptr0 & Le) Get.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof Order as(Lo & Hi).
pose proof(All _ _ (lreach_reached _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) ->P z /\Qgk.account_snapshot x z bs tx).
{ intros G W.
destruct(readable_storage_buffer_records_keep x z bs pl rows n bo arr tx log builder msg fence first ws cache kb
K88 KB Order Prefix G D B (or_intror W))as(Keep & _ & _ & Key & Post).
split.
2:{ refine(interval_accounts x z bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ R=>R) D B _).
intros p Min _ _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe Lo Gap);lia. }
refine(conj _(conj (conj _ Post)(conj(proj2 Keep Marks)(conj(Key addr Read)_)))).
- destruct W as[Early|Block].
+ exact(evm_buffer_rows x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb
K88 ltac:(lia) Before After G D B Early Rows).
+ exact(key_buffer_rows x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Lo Gap After G D B Block Rows).
- apply(cache_placed_slab x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];lia.
- exists top;split;[unfold heap_ptr_at;now rewrite G|exact Le]. }
unfold load_writers in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia) At Here En Body Flow)as(G & W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:evm_quiet_fn f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Other as[->|[->| ->]].
+ pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C Sx
ltac:(pose proof(w2n_lt tx);lia) Body)as(G & _ & _ & _ & W & _).
exact(Buf G(or_intror W)).
+ pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB (All _ _ (reached_root _ _)) Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
set(c:=set_locals ls(dec_clock x)).
destruct(load_warm_rows c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb prior kbuf address lo items
Mx Fr (proj1(proj1(proj1(proj1 Bank)))) Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L Order
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)
Low (proj1(placed_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl (conj Place Prefix)))
K88 KB Before Gap After
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows) Body)
as(Snap & Rz & Post & Pl & LinksZ & _ & Key & Grow).
split.
2:{ exact(account_snapshot_trans x c z bs tx
(account_snapshot_frame x x c bs tx eq_refl(account_snapshot_start x bs tx)) Snap). }
destruct(Grow top Ptr0)as(stop & PtrZ & Ge).
refine(conj Rz(conj (conj Pl Post)(conj (LinksZ(proj2(call_records_frame x c tx msg eq_refl) Marks))(conj (Key addr (readable_block_frame x c bs addr eq_refl Read))_)))).
exists stop;exact(conj PtrZ (N.le_trans _ _ _ Le Ge)).
+ contradiction Get;reflexivity.
Qed.
End QbTf.

Module Qcqe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Q1I QFM Qvb QFl QY QpJ QZ QaE QbTf Qhw QaMA QN Qam QeH Qad Qd4.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Lemma load_prior_heap {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base:
let P:=fun u=>load_prior u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
memaddrs z=memaddrs x ->be z=be x ->
(forall a,w2n a+8<=scratchStart ->memory z a=memory x a) ->P x ->P z.
Proof.
intros P Before After Keys Ws Counters Dom Byte LowW (Rx & (Place & Cx) & Marks & Read & start & Init & Le).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(top & _ & _ & _ & Hp & A & Lim & BT & TF & FM & MF & FH & _).
assert(Ptr:forall hp,heap_ptr_at x hp ->heap_ptr_at z hp)by(intros p H;unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
assert(Rz:floored_rows z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items).
{ refine(rows_heap_step x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ Counters Before After).
constructor;[exact Hp|exact(Ptr _ Hp)|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros q End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
change(w2n top<=scratchStart)in Lim.
refine(conj Rz(conj (conj _ (cache_prefix_data ws cache kb bs pl rows n bo arr tx log builder msg fence first x z Keys Ws Dom Byte LowW Cx))
(conj _ (conj _ (ex_intro _ start(conj(Ptr start Init)Le)))))).
- apply(cache_placed_slab x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Cx Place).
intros;apply LowW;lia.
- refine(proj2(call_records_heap x z bs pl rows n bo arr tx log builder msg fence first top RM RMz Hp Dom Byte _) Marks).
intros;apply LowW;lia.
- destruct Read as(hp & q & H & Slot & Row & Size & Pos).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists top,q;refine(conj(Ptr top Hp)(conj _(conj _(conj Size Pos)))).
+ split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite LowW;[exact(proj2 Slot)|]].
rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia.
+ apply(truncate_row_segments x z top q Row Dom Byte).
intros b len a Seg Point;apply LowW;pose proof(row_segments_below x top q b len Row Seg).
unfold contained_word in Point;lia.
Qed.
End Qcqe.

Module QbYU.
Import QaJ Qa0Q Qgk QaiA Qaw QajS Qxl.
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
Import panLang.
Import Qht Qalp QaFS QT QaW QpJ Qaq QakC QaE Qa4 Qom QuN QaUX Qef QQ Qa6 QeT Qab QeM Qan QJ Qkf QcFe QbTf Qcqe QnH QaMA QN Qa7 Qxl Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Definition load_post {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:=
floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\
exists next,placed_prefix x ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\cache_separation_step base cache next.

Theorem load_body_rows {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base:
let P:=fun x=>load_prior x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
let Post:=fun x=>load_post x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_record_gaps bs tx msg cache ->P h ->
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
qbb h ev rec x ->P x ->Post z /\Qgk.account_snapshot x z bs tx) ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(o,t) ->finish_or_error o ->Post t /\Qgk.account_snapshot h t bs tx.
Proof.
intros P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
set(Snap:=fun x=>Qgk.account_snapshot h x bs tx).
assert(Advance:forall x y:state 64 F,P x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y (Rows & _) Prior Dom Byte W.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(account_snapshot_trans h x y bs tx Prior
(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ Z=>Z) Dom Byte _)).
intros q _ End _ _;exact(W q End). }
set(I:=fun x=>P x /\Snap x \/Post t /\Snap t).
assert(End:I t).
2:{ destruct End as[((R & Pl & _) & Finish)|Result];[|exact Result].
split;[|exact Finish].
split;[exact R|exists cache;split;[exact Pl|split;[exact Loc|]]].
intros ptr len _ _ _ Sep;exact Sep. }
refine(proj2(sload_observe I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ (or_introl (conj Init(account_snapshot_start h bs tx))) Q Run Good)).
- intros x z E D B [(Prior & Path)|Result];[left|now right].
split.
2:{ refine(Advance x z Prior Path D B _);intros;now rewrite(f_equal fst E:memory z=memory x). }
refine(load_prior_heap x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ D B _ Prior).
all:try (intros;now rewrite(f_equal snd E:globals z=globals x)).
intros;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At (Bank & Prior) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[(Prior & Path)|Result];[left|now right].
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj (proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
split;[|exact(Advance x z Prior Path Dom Byte LowW)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(load_prior_heap x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ Dom Byte LowW Prior).
+ intros k' In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_ws f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z r (proj1 Mx) Body).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z r (proj1 Mx) Body).
- intros x z (site & f & args & body & ls & rt & r & Writer & At & Here & En & Body & Flow) Bank [(Prior & Path)|Result] Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
pose proof(high_keys_banks h x z ev rec Fr Gap Keys Words (proj1 Bank)(proj2 Bank))as Bz.
destruct(Get x z site args body ls rt v At Here En Body Bank Prior)as((Rz & next & Pl & LocZ & Step) & ReadSnap).
destruct(load_exit_rows h t x z ev rec site args body ls rt o v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address lo items
Before After M Fr (proj1(proj1(proj1 Bz))) Run Good At Here En Body Rz Pl)as(Rt & Pt & ExitSnap).
split;[|exact(account_snapshot_trans h x t bs tx Path(account_snapshot_trans x z t bs tx ReadSnap ExitSnap))].
split;[exact Rt|exists next;exact(conj Pt(conj LocZ Step))]. }
left;destruct(load_prior_writer h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base Floor Low Before Buffer After M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior ltac:(intros ->;discriminate Test))as(Data & Step).
exact(conj Data(account_snapshot_trans h x z bs tx Path Step)).
Qed.
End QbYU.

Module QcFf.
Import QaJ Qa0Q Qgk QaiA Qaw QajS Qxl.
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
Import Qik Q1I QkM Qvb Qalp QaAh QT Qah QpJ QaT Qaq QaE Qa4 QQ QbO Qct QJ Qac Qkf QbYU QnH QN QeH.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Theorem load_dispatch_return (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:
let Post:=fun x=>load_post x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall h y r,reached frame_dispatch_call s (function_body guestFn_op_sload)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sload,h)=(r,y) ->finish_or_error r ->
(Post y /\Qgk.account_snapshot h y bs tx) /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->Post t /\Qgk.account_snapshot s t bs tx.
Proof.
intros Post Fetch Ms Fr Gap Low Before After Prefix Handler Run.
set(End:=exists next,placed_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\cache_separation_step base cache next).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->End /\Qgk.account_snapshot s t bs tx).
assert(KeepQ:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H.
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:floored_rows t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & Qt & _);destruct(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))as(En & Snap);exact(conj(conj Rt En) Snap). }
refine(placed_rows_dispatch Q KeepQ frame_dispatch_call s s t ev rec 84 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9) (reached_root _ _) Fetch Ms Fr Gap Low Before After _ Run).
intros h y r Body Eq Eval Good.
destruct(Handler h y r Body Eq Eval Good)as(((Ry & next & (Py & Cy) & Gaps & Step) & Snap) & Sy).
split;[exact Ry|split;[|exact Sy]].
intros Dm Byte Keys Words.
split.
2:{ pose proof Ry as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(account_snapshot_trans s h t bs tx (account_snapshot_frame s s h bs tx Eq(account_snapshot_start s bs tx)) _).
refine(account_snapshot_trans h y t bs tx Snap
(interval_accounts y t bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ W=>W) Dm Byte _)).
intros p _ Last _ _;exact(Words p Last). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
exists next;split;[split|exact(conj Gaps Step)].
- apply(cache_placed_slab y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
- exact(cache_prefix_data ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End QcFf.

Module QdyE.
Import QaJ Qbhk Qgk QaiA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdu Qaw Qfy QaDR QRH QkM QhU QbgI Qvb Qabi QaDQ QakA QLQ QaKD QT QvB QU Qba QcS Qsj QsY QpJ QkO QaE QQ Qa6 Qa9 Qac QceN QcpH QN Qam Qa7 Qaz Qbv QzP Qatw Qad Qau.
Import Qc1 Qhq QaGB.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Theorem storage_read_prefix {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb prior kbuf address floor items:
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows c bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items ->88<=w2n ws ->cache_placed c ws bs ->
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
remaining_links c tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\
cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
cache_placed mid ws bs /\
floored_rows mid bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items /\
Qgk.account_snapshot c mid bs tx /\preserves_reservations c mid bs tx msg fence first /\
forall hp,heap_ptr_at c hp ->exists top,heap_ptr_at mid top /\w2n hp<=w2n top.
Proof.
intros Low Room Gap After Rows WS Place M Addr Sk Order Links Cache Key Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Rc0 & _) & _).
pose proof(proj1 M)as C.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
- pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
split;[exact(transaction_readable_block x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
Rx (readable_block_frame z1 x1 bs addr eq_refl Kz) Mx (bind_same _ _ _) Mark)|].
pose proof(key_buffer_records c x1 bs pl rows n bo arr tx log builder msg fence first (proj1 Order)(proj2 Order)
G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
destruct(linked_storage_mark x1 mid bs tx msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto) ltac:(left;right;auto) ltac:(right;auto) Mx Rx
(or_introl(active_key_region bs pl rows n bo arr tx log builder)) (proj1 Lx) Order (bind_same _ _ _) Mark)
as(_ & Hold & Preserve).
split;[exact(Preserve ws cache kb pl rows n bo arr log builder
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz))|].
assert(Buf:unchanged_around_bytes c x1(w2n(block_key_address bs))52)by exact U1.
split.
+ refine(cache_placed_slab c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros a LowA HighA.
transitivity(memory x1 a).
* apply(Hold (n2w 88)(w2n bs+80-88));[left;left;do 5 right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
* apply Buf;left;destruct Order;lia.
+ split.
* exact(linked_storage_rows x1 mid bs pl rows n bo arr tx log builder msg fence first prior kbuf address floor items
Mx After Order (proj1 Lx)
(key_buffer_rows c x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items
(proj1 Order) Gap After G1 D1 B1 Buf Rows) (bind_same _ _ _) Mark).
* split.
1:{ refine(account_snapshot_trans c x1 mid bs tx _
(transaction_read_snapshot x1 mid bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 24 52 56 32) "k" (block_key_address bs)
Rx ltac:(cbn;auto 8) Mx (bind_same _ _ _) Mark)).
refine(interval_accounts c x1 bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) Rc0 (fun _ _ W=>W) D1 B1 _).
intros p _ _ _ Safe;apply Buf;specialize(Safe (proj1 Order) Gap);lia. }
split.
2:{ intros hp Hp.
destruct(proj1 Cache)as(h & H & A & Lim & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Hx:heap_ptr_at x1 hp)by(unfold heap_ptr_at;change(globals x1)with(globals z1);rewrite G1;exact Hp).
destruct(checked_success_heap_growth (mark_read_call 24 "k") x1 mid hp None ltac:(vm_compute;reflexivity) Mx Hx A Lim Mark Logic.I)as(top & Ptr & _ & Grow & _).
exists top;exact(conj Ptr Grow). }
refine(preserve_reservations_trans c x1 mid bs tx msg fence first
(buffer_reservations c x1 kb bs pl rows n bo arr tx log builder msg fence first Rc0 Low Room Order G1 D1 B1
(fun a _ _ W=>U1 a W)) _).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations x1 bs tx msg fence first base X Rx RX)as Joined.
apply(runtime_table_restriction mid bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(linked_storage_mark x1 mid bs tx msg fence first Ow
ltac:(left;left;left;left;split;reflexivity) ltac:(left;left;right;split;reflexivity)
ltac:(left;right;split;reflexivity) Mx Joined
(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder))) (proj1 Lx) Order (bind_same _ _ _) Mark)).
Qed.
End QdyE.

Module QdyF.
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
Import Qdo Qar Qbj QcT Qam QbI Qah QaGq Qad Qae QU QZ QaD QY QQ QN QT.
Import Qeb Qe8 QaX Qei QgC Qgi QcU QDo QbV QbL.
Open Scope N_scope.
Local Opaque evaluate guest_table.

 
Theorem insert_preserves_ranges {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:
table_contents s hp tab size stride a ->segments_avoid owns tab stride a ->
(forall b n,owns b n ->w2n b+n<=w2n hp) ->
(forall cell,query_words key size cell ->exists b n,owns b n /\contained_word b n cell) ->
w2n key+size<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n tab ->
table_key_width size ->stride=8*lanes ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_contents t stop tab size stride new /\segments_avoid owns tab stride new.
Proof.
intros(Min & Ak & An & Ao & End & Shape) Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay & Head & Empty)|(p & q & Ready & Range & Twice)].
- pose proof(empty_table_set_ready s t tab (n2w 1) size stride (array_keys a) (array_nodes a) (array_order a) (n2w 0) (array_capacity a) (Word value) ret M T V
Empty Head ltac:(change(1<=2*array_half a);lia) ltac:(change(0<2*array_half a);lia) Lay Run)as(G & Ready).
exists hp,a;split;[unfold heap_ptr_at;rewrite G;exact H|].
split;[exact A|split;[lia|split;[|exact Sep]]].
refine(conj Min(conj Ak(conj An(conj Ao(conj End _))))).
right;exists(n2w 1),(n2w 2);split.
+ apply singleton_ready_routed;[unfold array_capacity;lia|exact Ready].
+ change(0<2<=2*array_half a /\2=2*1);lia.
- assert(L:owned_heap_table s hp tab size stride(separated_segments owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
assert(Post:exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
owned_heap_table t stop tab size stride (separated_segments owns tab stride)).
{ eapply insert_owned_heap_table;[exact L| |exact H|exact A|exact High|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+ intros ks ns os cap ns' os' Gap Nodes Order b len Hb.
destruct(Gap b len Hb) as(Header & _);pose proof(Bounds b len Hb)as Bound.
split;[exact Header|split;[left;exact Bound|split;left;lia]].
+ intros ks ns os cap pos next Fresh Gap.
pose proof Fresh as (((_ & _ & _ & _ & Small & _) & _) & _).
apply resident_from_separation;[unfold table_key_width in Width;lia|exact Small|exact Fit| |].
* intros cell Kind;destruct(Query cell Kind) as(b & len & Hb & [_ Last]);specialize(Bounds b len Hb);lia.
* intros cell Kind;destruct(Query cell Kind) as(b & len & Hb & Own).
destruct(Gap b len Hb) as(A1 & B & C & D);unfold table_regions.
pose proof (contained_outside _ _ _ _ _ Own A1);pose proof (contained_outside _ _ _ _ _ Own B);
pose proof (contained_outside _ _ _ _ _ Own C);pose proof (contained_outside _ _ _ _ _ Own D);tauto.
}
destruct Post as(stop & P & Al & Span & R).
destruct(unpack_owned_table _ _ _ _ _ _ R)as(new & Contents & S).
exists stop,new;exact(conj P(conj Al(conj Span(conj Contents S)))).
Qed.
End QdyF.

Module Qc0g.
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
Import Qdo Qar Qbj QcT Qam QbI Qah QaGq Qad Qae QU QZ QaD QY QQ QN QT.
Import QaGW QdyF QbL QbV.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition cache_range_step (hp:word 64) item next:=
forall b len,w2n b+len<=w2n hp ->
(forall c k,instance_segments item c k ->segment_apart b len c k) ->
forall c k,instance_segments next c k ->segment_apart b len c k.

Lemma cache_range_identity hp item:cache_range_step hp item item.
Proof. intros b len _ D;exact D. Qed.

Lemma cache_range_earlier (hp h:word 64) item next:
w2n hp<=w2n h ->cache_range_step h item next ->cache_range_step hp item next.
Proof. intros G Step b len L;exact(Step b len ltac:(lia)). Qed.

 
Theorem cache_setter_ranges {F}(s t:state 64 F)hp ws item owns key value ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
sourceBase<=w2n ws ->witness_storage_cache s hp ws item ->apart_from owns item ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owned_query 32 (witness_cache_regions ws owns) key ->
has_word s(strlit "t")(table_address item) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop arrays,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws(replace_arrays item arrays) /\apart_from owns(replace_arrays item arrays) /\
cache_range_step hp item (replace_arrays item arrays) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low Cache Away Bounds Query T K V Run.
destruct(witness_cache_setter_retains_regions s t hp ws item owns key value ret M H A Limit Low Cache Away Bounds Query T K V Run)
as(stop & arrays & Ptr & Al & Span & Next & Clear & Keep).
exists stop,arrays;refine(conj Ptr(conj Al(conj Span(conj Next(conj Clear(conj _ Keep)))))).
destruct Cache as(_ & _ & Width & Older & Ready).
destruct Query as(Fit & Cover).
set(regions:=witness_cache_regions ws owns).
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header))as Room.
assert(Apart:apart_from regions item).
{ intros b len c n [(-> & ->)|Own] Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(instance_span s hp item _ _ Ready Seg));lia. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|Own];[unfold sourceBase in Low;lia|exact(Bounds b len Own)]. }
intros b n Before Gap.
set(X:=fun (c:word 64) k=>regions c k \/ (c=b /\k=n)).
assert(Sep:apart_from X item).
{ intros c k d j [R|(-> & ->)];[exact(Apart c k d j R)|exact(Gap d j)]. }
destruct Ready as(Base & Key & Wide & Contents).
destruct(insert_preserves_ranges s t hp (table_address item)(table_bytes item)(table_stride item)(table_lanes item)
(table_arrays_at item) X key value ret Contents (proj1(apart_as_segments X item)Sep)
ltac:(intros c k [R|(-> & ->)];[exact(proj2(proj2(RegionBounds c k R)))|exact Before])
ltac:(intros a W;rewrite Width in W;destruct(Cover a W)as(c & k & R & Cell);exists c,k;exact(conj(or_introl R)Cell))
ltac:(now rewrite Width) H A Limit Base Key eq_refl M T K V Run)
as(top & other & _ & _ & _ & New & S).
assert(R:instance_ready t top (replace_arrays item other))by exact(conj Base(conj Key(conj Wide New))).
destruct Next as(_ & _ & _ & _ & Actual).
pose proof(reusable_address_unique t stop top (replace_arrays item arrays)(replace_arrays item other)
(fresh_instance_is_reusable _ _ _ Actual)(fresh_instance_is_reusable _ _ _ R)eq_refl)as E.
rewrite E;intros c k;exact(proj2(apart_as_segments X (replace_arrays item other)) S b n c k (or_intror(conj eq_refl eq_refl))).
Qed.
End Qc0g.

Module QdyG.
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
Import ZArith.

Import Classical.

Import alignment.
Import Qbl QaA QjZ QY QT QU Qc8 Qgf Qsj QH6 QQ QcT QyU Qbeo QclZ Qan QJ Qag Q9l QN Qam Qar Qa7 Qad QaX Qay QaLb QaGW Qae Qdo.
Import QcmE Qc0g.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Definition trie_ranges {F}(t:state 64 F)(hp ws:word 64)item:=
exists stop next,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws next /\cache_range_step hp item next.

Lemma trie_ranges_transfer {F}(x y:state 64 F) hp ws item:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
trie_ranges x hp ws item ->trie_ranges y hp ws item.
Proof.
intros E D B(stop & it & P & S & C & Step).
pose proof(f_equal snd E)as Gg;cbn in Gg.
exists stop,it;split;[unfold heap_ptr_at in *;rewrite Gg;exact P|].
exact(conj S(conj(cache_transfer x y stop ws it E D B C)Step)).
Qed.

Theorem ws_trie_ranges {F}(e t:state 64 F) root hp fp sp ws item owns v:
mapped e ->has_word e(strlit "root")root ->witness_storage_cache e hp ws item ->arena_pointers e hp fp sp ->ordered_arenas hp fp sp ->
w2n hp<=w2n heap_limit ->sourceBase<=w2n ws ->apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owned_query 32(witness_cache_regions ws owns)root ->
evaluate(function_body guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
trie_ranges t hp ws item.
Proof.
intros M Hr Cache P O Lim Ws Ap Bound Key Run.
destruct trie_tables as(Tdec & Tset & Rget).
unfold guestFn_ws_storage_trie in Run;cbn[function_body]in Run.
destruct(dec_peel _ _ _ _ e t _ Run ltac:(discriminate))as(val & u & Ev & _ & Run1 & Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as <-.
set(e1:=set_var(strlit "t")(ValWord(table_address item))e)in *.
destruct(returning_local_binding _ _ _ _ _ e1 u v Run1)as(b1 & ls1 & rt1 & mv & mid & last & En1 & G1 & Edge1 & Tail1 & Eu).
destruct(Qsj.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1 & Gm1 & Dm1 & Bm1 & Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in * end.
assert(Mn1:memory_globals n1=memory_globals e)by(unfold n1,memory_globals;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=guest_table)by exact Cm1.
assert(Base:trie_ranges e hp ws item).
{ exists hp,item;split;[exact(proj1 P)|split;[lia|split;[exact Cache|apply cache_range_identity]]]. }
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1 & _ & Bu1 & _).
subst t u;apply(trie_ranges_transfer e);[unfold memory_globals in *;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Base].
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _ |-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as <-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(returning_local_binding _ _ _ _ _ n1 last v Tail1)as(b2 & ls2 & rt2 & nv & mid2 & last2 & En2 & G2 & Edge2 & Tail2 & Elast).
destruct(checked_scalar_call_argument n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)
as(o2 & Eb2 & _ & _);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in *.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:arena_pointers e2 hp fp sp)by(unfold arena_pointers in *;rewrite Ge2;exact P).
assert(Cache2:witness_storage_cache e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(decoder_retains_witness_cache e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop & Pstop & Span & CacheM).
destruct(public_decoder_heap_aligned e2 mid2 hp fp sp nv Me2 P2 O G2)as(stop' & Pstop' & Al & _).
assert(Es:stop'=stop)by(unfold heap_ptr_at in *;rewrite Pstop in Pstop';injection Pstop' as ->;reflexivity).
subst stop'.
pose proof(mapped_preserved _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in * end.
assert(Cn2:code n2=guest_table)by exact(proj1 Mm2).
pose proof(fun Hf=>returning_sequence _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3 & Dc & Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & Eu3).
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)
as(ot & Eb3 & Eot & Hot);subst b3.
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)
as(ok & _ & Eok & Hok).
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)
as(ov & _ & _ & Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(table_address item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
assert(Lr0:FLOOKUP(locals n2)(strlit "root")=Some(ValWord root)).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;exact Hr. }
cbn[eval lookup_kvar]in Eot,Eok;rewrite Lt in Eot;rewrite Lr0 in Eok;injection Eot as <-;injection Eok as <-.
set(e3:=set_locals ls3(dec_clock n2))in *.
assert(Me3:mapped e3)by exact Mm2.
assert(Cache3:witness_storage_cache e3 stop ws item)by exact(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM).
assert(P3:heap_ptr_at e3 stop)by exact Pstop.
assert(Bound3:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop)
by(intros b len Ob;destruct(Bound b len Ob)as(X1 & X2 & X3);repeat split;lia).
destruct(cache_setter_ranges e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)
as(stop3 & arrays & P3' & Al3 & Span3 & CacheZ & _ & Step & _).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(mapped_preserved _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1 & _ & Br1 & _).
subst t u last u3.
apply(trie_ranges_transfer z3);[unfold memory_globals in *;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|].
exists stop3,(replace_arrays item arrays);split;[exact P3'|split;[lia|exact(conj CacheZ(cache_range_earlier hp stop item _ (proj1 Span) Step))]].
Qed.
End QdyG.

Module QdyH.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QaIM QbDL Qa9L QbIf QbDM Qb3Z QcmF Qah QZM Qav QaT Qak Qai Qdv QSt Qc9 Qac Q9l Qcf Qaa QG QatQ.
Import QceI.
Import Qbj QU Qap QbT QQ Qab QcmD QaOV QJ QN Qar Qanf QcmC Qa4i Qad Qay Qae Qdo QcmE.
Import QbI QcT QaGW Qam.
Import QbNB QdyG Qc0g.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem published_trie_ranges {F}(s e t:state 64 F)hp fp sp lo hi ws nib empty code_hash item v:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
published_witness_forest s ws lo hi ->w2n sponge_frontier<=w2n ws ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->w2n ws<=w2n hp ->
88<=w2n empty ->w2n empty+32<=w2n ws ->
reached cache_reader_body s cache_body e ->
guest_arenas e ->(exists h,heap_ptr_at e h /\w2n hp<=w2n h /\witness_storage_cache e h ws item) ->
evaluate(cache_body,e)=(Some(panSem.Return v),t) ->
trie_ranges t hp ws item.
Proof.
intros M A O Layout Forest Floor Nib Room Default Hash Lo Hi Ws EL EH Into
(h & f & p & Ar & Ord) (h' & P & Span & C) Run.
unfold heap_ptr_at in P;rewrite(proj1 Ar)in P;injection P as <-.
pose proof(published_account_leaf_interval s hp ws nib lo hi M (proj1 A)
(proj1(proj2 O)) Layout Forest Floor Nib Room)as Leaf.
destruct(trie_root_window s e hp fp sp lo hi ws empty code_hash M A O ltac:(lia)
Default Hash Leaf Lo Hi EL EH Into)as(root & R & L & U).
assert(Low:sourceBase<=w2n ws)by(change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
set(X:=fun (b:word 64) len=>b=n2w 88 /\len=w2n ws+40-88).
pose proof C as(_ & _ & _ & Before & Ready).
assert(Apart:apart_from X item).
{ intros b len c k (-> & ->) Sg;left;pose proof(proj1(instance_span e h item c k Ready Sg)).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len (-> & ->).
pose proof(proj2(instance_span e h item _ _ Ready (or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Query:owned_query 32 (witness_cache_regions ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a (j & J & ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;split;reflexivity|].
unfold contained_word;rewrite(query_cell_address root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod (w2n root+j)8 ltac:(discriminate));lia. }
destruct(ws_trie_ranges e t root h f p ws item X v (path_mapped _ _ _ _ M Into) R C Ar Ord
(proj1(proj2 Ord)) Low Apart Valid Query Run)as(top & next & Ptr & Grow & Cache & Step).
exists top,next;split;[exact Ptr|split;[lia|exact(conj Cache(cache_range_earlier hp h item next Span Step))]].
Qed.

Theorem dispatch_trie_ranges input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached QG.entry_call start main sys ->reached main sys cache_reader_body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->witness_storage_cache s hp ws item ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
published_witness_forest s ws lo hi ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->
evaluate(cache_reader_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\cache_range_step hp item next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(trie_route s t ret (proj1 Ms) Run)as(x & z & v & Read & Frame & Get & Cases).
assert(H:heap_ptr_at x hp)by(change(heap_ptr_at(state_frame x)hp);rewrite Frame;exact(proj1 A)).
destruct(dispatch_root_cache input ctxt s0 k sys x z lower hp hp ws item v D Sys
(reached_trans _ _ _ _ _ _ At Read) U P H (conj(N.le_refl _)(proj1(proj2 O))) Work (witness_cache_frame_eq s x hp ws item Frame WC) Get
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Read Run Get)))as(h & Hz & Bz & Cz & _).
destruct Cases as[Done|(e & y & u & last & out & Into & Entry & Call & Site & Next & Body & Exit)].
- exists h,item;split;[change(heap_ptr_at(state_frame t)h);rewrite Done;exact Hz|exact(conj(witness_cache_frame_eq z t h ws item Done Cz)(cache_range_identity hp item))].
- assert(Ae:guest_arenas e).
{ refine(paired_source_arena cache_entry_mark start e cache_body lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M (declaration_base _ _ _ D) U P _ (reached_trans _ _ _ _ _ _ Root Into) _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (trie_child_clock _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_ & _ & _ & Weak & Ready).
pose proof(proj2(instance_span s hp item _ _ Ready (or_introl(conj eq_refl eq_refl))));lia. }
assert(He:heap_ptr_at e h)by(change(heap_ptr_at(state_frame e)h);rewrite Entry;exact Hz).
destruct(published_trie_ranges s e y hp fp sp lo hi ws nib empty code_hash item out Ms A O Layout Forest (proj1 Work)
Nib Room Default Hash Lo Hi W EL EH Into Ae (ex_intro _ h(conj He(conj(proj1 Bz)(witness_cache_frame_eq z e h ws item Entry Cz))))
Call)as(top & next & Hy & Grow & Cy & Away).
assert(Hu:heap_ptr_at u top)by(change(heap_ptr_at(state_frame u)top);rewrite Next;exact Hy).
destruct(dispatch_trie_tail input ctxt s0 k sys u last lower top ws next ret D Sys (reached_trans _ _ _ _ _ _ At Site) U P Work Hu (proj2 Grow)(witness_cache_frame_eq y u top ws next Next Cy) Body
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Site Run Body)))as(fin & Hf & Cf).
exists fin,next;split;[change(heap_ptr_at(state_frame t)fin);rewrite Exit;exact Hf|exact(conj(witness_cache_frame_eq last t fin ws next Exit Cf)Away)].
Qed.

Theorem dispatch_after_mark_ranges input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached QG.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->witness_storage_cache s hp ws item ->
reader_ready s ws ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\cache_range_step hp item next.
Proof.
intros D start main Sys At U P Work H WC ((h & fp & sp & A & O) & Layout & lo & hi & empty & code_hash & Forest & Default & Hash & Lo & Hi & EL & EH) Run Time.
unfold heap_ptr_at in H.
assert(Same:h=hp)by(unfold arena_pointers in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_ & _ & _ & nib & K & Room).
pose proof(dispatch_nibble_origin input ctxt s0 k sys after_storage_mark s D Sys At)as Eq.
destruct(returning_local_binding _ _ _ _ _ s t ret Run)as(b & ls & rt & v & z & last & En & Get & Edge & Tail & Exit).
assert(Decl:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & L & _);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in *.
assert(Path:reached after_storage_mark s cache_reader_body e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:published_witness_forest e ws lo hi).
{ apply(published_witness_forest_frame s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(dispatch_trie_ranges input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item v D Sys
(reached_trans _ _ _ _ _ _ At Path) U P Work (witness_cache_frame_eq s e hp ws item eq_refl WC) A O Layout Fe
(eq_trans Eq K) Room Default Hash Lo Hi EL EH Get Cut)as(top & next & Ptr & Ready & Away).
assert(Frame:state_frame t=state_frame z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;reflexivity. }
exists top,next;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Ptr|split;[exact(witness_cache_frame_eq z t top ws next Frame Ready)|exact Away]].
Qed.
End QdyH.

Module QdyI.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QVV Qcx QhU QhY Qalp Qa9L QaT Qdh Qa6 Qai QSt QJ Qc9 Qkf QbS1 QnH QbNB QN Qam Qar QG Qad.
Import QdyH.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem dispatch_resume_separated input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=resume_segments bs tx msg kb tables in
reached QG.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n msg ->storage_key_order bs tx ->
live_cache s ws item ->cache_key_apart ws item bs ->
(forall b len,cache_regions ws item b len ->segment_apart b len kb 32) ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->apart_from(cache_regions ws item)r) ->
reader_ready s ws ->cache_record_gaps bs tx msg item ->
w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
cache_placed s ws bs ->
exists next,placed_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\cache_separation_step hp item next.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place.
destruct(dispatch_resume_prefix input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_ & next & Gap & Keep & Cache).
exists next;split;[exact(conj(Keep Place)Cache)|split;[exact Gap|]].
destruct Live as(h & H & _ & _ & Min & Ready).
pose proof(proj1 Lay)as Ptr;unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(dispatch_after_mark_ranges input ctxt s0 fuel sys s t lower hp ws item ret
D Sys At U P Work Ptr Ready Reader Run Time)as(top & other & Pt & New & Apart).
pose proof Cache as((hp' & Ptr' & Al & Max & _) & _).
unfold heap_ptr_at in Pt,Ptr';rewrite Pt in Ptr';injection Ptr' as <-.
assert(Curr:live_cache t ws other)by(exists top;exact(conj Pt(conj Al(conj Max(conj Min New))))).
destruct(live_cache_unique t ws next ws other (proj1 Cache) Curr)as(_ & ->).
intros b len _ _ Bound;exact(Apart b len Bound).
Qed.
End QdyI.

Module Qcqf.
Import QajS Qgk QZ QY.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QbIC Qaxq Qalp QaFw QbsM Qa9L QcC Qah QZM Qav QaH0 Qap QpJ QaT Qak QaE Qe6 QiL QQ Qa6 Qab Qai QSt Qan QJ Qc9 QbbQ Qkf QdyI QnH QbNB Qcf Qaa Qbh QN Qam Qar QG Qad.
Import Qc1 Qdh.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem dispatch_resume_rows input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first ret prior kbuf address lo inner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached QG.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
storage_key_order bs tx ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_record_gaps bs tx msg item ->reader_ready s ws ->
floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner ->
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(forall r,List.In r inner ->apart_from(instance_segments item)r) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Qgk.account_snapshot s t bs tx /\preserves_reservations s t bs tx msg fence first /\floored_rows t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner) /\
exists next,placed_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\forall hp,heap_ptr_at s hp ->cache_separation_step hp item next.
Proof.
intros D start Sys At U P Work WS Order K88 KB Before After
(Place & Live & Key & Kb & hp & old & fresh & warm & Lay & Sep) Loc Reader Rows Journal ClearInner Run Time.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & _).
split.
2:{ destruct(dispatch_resume_separated input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work ltac:(lia) Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place)as(next & Post & Gaps & Step).
exists next;split;[exact Post|split;[exact Gaps|]].
intros h0 P0;unfold heap_ptr_at in H,P0;rewrite H in P0;injection P0 as <-;exact Step. }
destruct Live as(h & Ptr & _ & _ & Min & WC).
set(tables:=inner++(old++fresh)++warm)in *.
set(X:=setter_read_segments bs tx msg log tables)in *.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Sponge & _ & _ & nib & K & Space).
pose proof(dispatch_nibble_origin input ctxt s0 fuel sys after_storage_mark s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]]|(-> & ->)];try solve[lia].
2:{ change(journal_bytes)with 16777216;change(journal_bytes)with 16777216 in After;lia. }
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base & _ & Stride & Ready) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n sponge_frontier)with 2701132496 in Sponge;lia. }
assert(Clear:apart_from X item).
{ intros b len c k [[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Part)]]]|(-> & ->)] Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold segment_apart;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- unfold tables in I;apply in_app_or in I as[I|I].
+ destruct(ClearInner r I c k b len Seg Part);[right|left];assumption.
+ destruct(Sep r I c k b len (or_intror Seg) Part);[right|left];assumption.
- exact(Journal c k Seg). }
destruct(dispatch_after_mark_cache input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)
as(stop & next & Top & Ready & Away & Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al).
unfold heap_ptr_at in Top;rewrite Top in Ptr;injection Ptr as <-.
assert(Names:forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.QaFw.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names (strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & Q & Span).
unfold heap_ptr_at in Q;rewrite Top in Q;injection Q as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Counters:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name I;apply Names;destruct I as[<-|[<-|[<-|[]]]];unfold storage_witness_keys;cbn[List.In];tauto. }
assert(Cells:forall a,log_row_cell bs tx msg log tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,X b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold contained_word in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
intros a [[C|[C|[C|(r & b & len & I & Sg & C)]]]|C].
+ apply(Frame bs 80 a);[left;left;auto|exact C].
+ apply(Frame tx 72 a);[left;right;left;auto|exact C].
+ apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+ apply(Frame b len a);[left;do 3 right;exists r;auto|exact C].
+ apply(Frame log journal_bytes a);[right;auto|exact C].
}
assert(KeepLayout:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a A;apply Cells;left.
destruct A as[Part|[Part|[Part|(r & b & len & I & Sg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
{ pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & _).
refine(sparse_account_snapshot s t bs tx hp old Dom Byte Bl _ _).
- intros i J;unfold gas_cell;apply KeepLayout;left.
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros row Member.
assert(InGroup:List.In row ((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
split;[exact(proj1(proj1 Group row (in_or_app _ _ _(or_intror InGroup))))|].
intros b len a Part Cell;apply KeepLayout;right;right;right;exists row,b,len;auto. }
split;[exact(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay Top Al Span Bs Ts Dom Byte KeepLayout)|].
exact(emitter_rows_post s t stop bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp old fresh warm inner
Rows Lay After Dom Byte Counters Bs Ts Cells Top Al Span).
Qed.
End Qcqf.

Module Qcfx.
Import Qbag Qgk Qg2.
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
Import QRH QkM QhU Qvb Qa5H Qalp Qabi Qa8n Qa8m QFl QakA Qa64 QT QU QpJ QaT Qak QaE QQ Qa6 Qab Qai QSt Qaf QJ QaY Qc9 Qac Qkf Qb5W Qb5X Qcqf QnH Qcf QaH QN Qam Qar QG Qad.
Import Qc1 Qhq Qaw.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem storage_read_rows body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(body=function_body guestFn_get_storage_original \/body=read_storage_suffix) ->
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+32<=w2n bs ->
floored_rows c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner ->
(forall u len,instance_segments item u len ->segment_apart log journal_bytes u len) ->
(forall r,List.In r inner ->apart_from(instance_segments item)r) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
Qgk.account_snapshot c t bs tx /\
preserves_reservations c t bs tx msg fence first /\
floored_rows t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner /\
exists next,placed_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\forall hp,heap_ptr_at c hp ->cache_separation_step hp item next.
Proof.
intros D start Choice Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(PathCases:state_frame t=state_frame c \/exists en fin before last rv,
reached frame_dispatch_call sys (function_body guestFn_record_pre_state_read) en /\state_frame en=state_frame c /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\has_word before(strlit "addr")addr /\
reached frame_dispatch_call sys after_storage_mark before /\evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) /\state_frame t=state_frame last).
{ destruct Choice as[->| ->].
- exact(original_read_split _ sys c t addr v At (path_code _ _ (proj1 Ms) _ _ At) Addr Run).
- exact(storage_read_split _ sys c t addr v At (path_code _ _ (proj1 Ms) _ _ At) Addr Run). }
destruct PathCases
as[E|(mark & marked & before & done_ & val & AtMark & Entry & A & Write & Next & _ & Path & Read & Exit)].
- split;[exact(account_snapshot_frame c c t bs tx E(account_snapshot_start c bs tx))|].
split;[exact(preserve_reservations_frame c t bs tx msg fence first E)|].
split;[exact(rows_frame_step c t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L E Rows)|].
exists item;split;[exact(placed_frame_eq c t ws item kb bs pl rows n bo arr tx log builder msg fence first E (conj Placed Cache))|].
split;[exact Loc|intros hp H q len _ _ _ Clear;exact Clear].
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(readable_block_frame c mark bs addr Entry Key)as Rk.
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) Rk Mm A Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(original_mark_forest c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val
Cache Placed Mm Entry A Write Next Cb)as(lo & hi & Minimum & Bound & Forest).
assert(Time:lower<=clock done_).
{ pose proof(reached_return_time _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(dispatch_reader_ready input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
assert(RowsB:floored_rows before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner).
{
apply(rows_frame_step marked before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Next).
exact(proj2(readable_storage_block_rows mark marked bs pl rows n bo arr tx log builder msg fence first prior kbuf address low inner addr val
Mm L Rk (rows_frame_step c mark bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Entry Rows) A Write)).
}
assert(Place:cache_placed before ws bs).
{
apply(cache_placed_slab c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0. }
pose proof(original_mark_slab mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge & _);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal (@memory 64 _) Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal (@memory 64 _) Entry:memory mark=memory c).
}
destruct(dispatch_resume_rows input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first v prior kbuf address low inner
D Sys Path U P Work WS Order K88 KB B L (conj Place Cb) Loc Ready RowsB Log Sep Read Time)
as((AfterMark & Resume & Rt) & next & Pc & Gaps & Grow).
split.
{ pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM0 & _) & _).
refine(account_snapshot_frame c done_ t bs tx Exit _).
refine(account_snapshot_trans c before done_ bs tx _ AfterMark).
refine(account_snapshot_frame c marked before bs tx Next _).
refine(account_snapshot_trans c mark marked bs tx
(account_snapshot_frame c c mark bs tx Entry(account_snapshot_start c bs tx)) _).
refine(mark_block_snapshot mark marked bs pl rows n bo arr tx log builder msg fence first addr val
(runtime_msg_state_frame c mark _ _ _ _ _ _ _ _ _ _ _ _ Entry RM0) _ Mm A Write).
destruct Rk as(h0 & row & Hp0 & Slot0 & R0 & Size0 & [(Hi & Fit0)|Resident]).
- left;left;split;[exists h0,row;auto|rewrite Size0 in Fit0;auto].
- right;exists h0,row;auto 6. }
split.
{ refine(preserve_reservations_trans c mark t bs tx msg fence first
(preserve_reservations_frame c mark bs tx msg fence first Entry) _).
refine(preserve_reservations_trans mark marked t bs tx msg fence first _
(preserve_reservations_trans marked before t bs tx msg fence first
(preserve_reservations_frame marked before bs tx msg fence first Next)
(preserve_reservations_trans before done_ t bs tx msg fence first Resume
(preserve_reservations_frame done_ t bs tx msg fence first Exit)))).
destruct(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _).
assert(Tables:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first)
by(exists h0,o0,f0,w0;exact Lay0).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations mark bs tx msg fence first base X Tables RX)as Joined.
apply(runtime_table_restriction marked bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(readable_storage_mark_owned mark marked bs tx msg fence first addr val Ow Mm Rk A Write Joined
ltac:(left;left;left;left;split;reflexivity) ltac:(left;left;right;split;reflexivity)
ltac:(left;right;split;reflexivity))). }
split;[exact(rows_frame_step done_ t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Rt)|].
exists next;split;[exact(placed_frame_eq done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H.
destruct(proj1 Cache)as(h0 & Hp & _ & Limit & _).
unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Init:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite Entry;exact H).
destruct(returning_marked_heap_floor (function_body guestFn_record_pre_state_read) mark marked(w2n hp)val (proj1 Mm) eq_refl eq_refl eq_refl
(ex_intro _ hp(conj Init(conj(N.le_refl _)Limit)))Write)as(top & Ptr & BoundTop).
assert(Top:heap_ptr_at before top)by(change(heap_ptr_at(state_frame before)top);rewrite Next;exact Ptr).
intros u len Lo Sz Fit;exact(Grow top Top u len Lo Sz ltac:(lia)).
Qed.
End Qcfx.

Module QbYV.
Import Qbag Qgk Qg2.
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
Import QkM QhU Qalp Qabi QFl QakA QLQ QU QpJ QaT Qak QaE QQ Qa6 Qab Qai QJ Qc9 Qkf QnH QdyE Qcfx Qaa QN Qam Qar Qa7 QG Qaz Qbv Qad.
Import Qc1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem storage_get_rows input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let body:=read_storage_body in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->remaining_links c tx ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
floored_rows c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner ->
(forall u len,instance_segments item u len ->segment_apart log journal_bytes u len) ->
(forall r,List.In r inner ->apart_from(instance_segments item)r) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
Qgk.account_snapshot c t bs tx /\
preserves_reservations c t bs tx msg fence first /\
floored_rows t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner /\
exists next,placed_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\forall hp,heap_ptr_at c hp ->cache_separation_step hp item next.
Proof.
intros D start body Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)as Mc.
assert(W88:88<=w2n ws)by(pose proof Work as(Sponge & _);change(2701132496<=w2n ws)in Sponge;lia).
destruct(storage_read_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb prior kbuf address low inner
K88 KB Gap L Rows W88 Placed Mc Addr Sk Order Links Cache Key Run)
as(mid & last & Lex & End & Exit & Arg & Readable & Prefix & Place & R & FromKey & Early & Grow).
destruct(storage_read_rows read_storage_suffix input ctxt s0 k lower sys mid last bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner
D (or_intror eq_refl) Sys (reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ Lex)) U P Work WS B L Prefix Place Loc Order Readable Arg K88 ltac:(lia)
R Log Sep End Cut)as(FromRead & Late & Last & post & Pc & Gaps & Step).
split;[exact(account_snapshot_frame c last t bs tx Exit(account_snapshot_trans c mid last bs tx FromKey FromRead))|].
split;[exact(preserve_reservations_trans c mid t bs tx msg fence first Early
(preserve_reservations_trans mid last t bs tx msg fence first Late
(preserve_reservations_frame last t bs tx msg fence first Exit)))|].
split;[exact(rows_frame_step last t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Last)|].
exists post;split;[exact(placed_frame_eq last t ws post kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H b len Low Sz Bound;destruct(Grow hp H)as(top & Ptr & Le).
exact(Step top Ptr b len Low Sz ltac:(lia)).
Qed.
End QbYV.

Module QcFg.
Import QaJ Qa0Q Qgk QaiA Qaw QajS Qxl.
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
Import panLang.
Import QFM Qalp Qabi Qa0s QaFS Qbp7 QFl QjU QY QT QaT Qaq QaE Qa4 QgO Qom Qef QQ Qa6 Qai QJ Qc9 Qkf QbYU QbTf QbYV Qaa QN Qam Qar Qa7 QG Qaz Qbv.
Import Qapw.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem load_handler_rows input ctxt s0 k lower sys h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sload) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word addr ->
(forall u len,instance_segments cache u len ->segment_apart log journal_bytes u len) ->
(forall r,List.In r items ->apart_from(instance_segments cache)r) ->
let P:=fun x=>load_prior x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
let Post:=fun x=>load_post x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_record_gaps bs tx msg cache ->P h ->
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(o,t) ->finish_or_error o ->Post t /\Qgk.account_snapshot h t bs tx.
Proof.
intros D start Sys At U Pair Work WS Cut Safe Ptr Cell Sep Inner P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Q Run Good.
refine(load_body_rows h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o ws cache prior kbuf address lo items addr base
Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames _ Q Run Good).
intros x z site args body ls rt v Lex Here En Body _ (Rows & Pl & Marks & Read & hp & H & Bound).
pose proof(proj2(sload_before_get h x (fun _=>True) site args (proj1 M) Logic.I
ltac:(unfold lexical_frame_calls;intros;exact Logic.I) Lex Here))as ->.
pose proof(proj1 Links)as(top & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n top<=scratchStart)in Lim;lia).
pose proof(sload_located_target h x ev cm addr kb M Fr Ev Kb Fit Safe Ptr Cell Lex)as Target.
destruct(sload_address_entry x addr args body ls rt (lreach_code _ _ _ _ (proj1 M)Lex) Target Here En)as(-> & Arg).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Hit.
destruct(placed_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pl)as(Place & Prefix).
destruct(storage_get_rows input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first kb addr ws cache v prior kbuf address lo items
D Sys (reached_trans _ _ _ _ _ _ At Hit) U Pair Work WS Before After Prefix Place Loc Order
(readable_block_frame x c bs addr eq_refl Read) Arg Lo Hi Buffer (proj2(call_records_frame x c tx msg eq_refl) Marks)
(All _ _ (lreach_reached _ _ _ _ Lex))
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows)
Sep Inner Body Cut)as(Snap & _ & Rz & next & Pc & Gaps & Step).
split;[|exact(account_snapshot_trans x c z bs tx
(account_snapshot_frame x x c bs tx eq_refl(account_snapshot_start x bs tx)) Snap)].
split;[exact Rz|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros p len Min Size End;exact(Step hp H p len Min Size ltac:(lia)).
Qed.
End QcFg.

Module Qc0h.
Import QaJ Qa0Q Qgk QaiA Qaw QajS Qxl.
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
Import QFM Qalp Qabi QiY QFl QLQ QY QT Qah QBA QAv QaHc QMy Qh3 Qiy QpJ QaT Qaq Qcq Qak Qbb Qtm QSC QaE Qom QuN QaUX Qef QQ Qab Qai Qdc QJ Qc9 Qac Qag Qkf QbYU QcFf QcFg QavZ QLx QnH Qaa QN Qam Qar QG Qaz Qbv Qad Qdp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Theorem load_dispatch_rows input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b
ws cache kb prior kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock t ->placed_frame_buffer s ev ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->w2n kb+128<=w2n ws ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->
cache_record_gaps bs tx msg cache ->
(forall u len,instance_segments cache u len ->segment_apart log journal_bytes u len) ->
(forall r,List.In r items ->apart_from(instance_segments cache)r) ->
Qgk.account_snapshot s t bs tx /\floored_rows t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\
exists next,placed_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\forall base,heap_ptr_at s base ->cache_separation_step base cache next.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner Links Target Kb Work WS Floor Before Buffer After Pl Rows Loc Sep Inner.
destruct(receipt_load_from_owner input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner)as(Head & _).
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb0 & Lo & Al & B & Key & Space).
unfold QMy.evm_key_name in Key;rewrite Kb in Key;injection Key as <-.
rename Kb into Key.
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
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first (proj1 L) Links ltac:(lia))as Ix.
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
destruct(Links bs tx Bs Ts)as(_ & Marks & _).
assert(Re:remaining_links s tx)by(split;apply Marks;cbn;tauto).
assert(Result:load_post t bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp /\Qgk.account_snapshot s t bs tx).
2:{ destruct Result as((R & next & Pc & Gaps & Step) & Snap).
split;[exact Snap|].
split;[exact R|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros base H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;exact Step. }
refine(load_dispatch_return s t ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp
Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Before After (proj2 Pl) _ Run).
intros g y r Hit E Act Flow.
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
pose proof(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)as Fg.
split.
- refine(load_handler_rows input ctxt s0 k lower s g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
ws cache prior kbuf address lo items addr hp cm D Site Hit U P Work WS _ Safe _ _ Sep Inner ltac:(lia) ltac:(lia) Before Buffer After Loc _
Mg Rg (proj1(proj1(proj1(proj1 Q)))) Fr Gap Kg LoK Space Sg Order Fg Q Act Flow).
+ rewrite Run;exact Time.
+ change(gas_cell(state_frame g)ev 112=Word cm);rewrite E;exact Ptr.
+ change(gas_cell(state_frame g)cm 32=Word addr);rewrite E;exact Cell.
+ refine(conj (rows_frame_step s g bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E Rows)
(conj (placed_frame_eq s g ws cache kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(conj (proj2(call_records_frame s g tx msg E) Re)(conj (readable_block_frame s g bs addr E Read)_)))).
exists hp;split;[change(heap_ptr_at(state_frame g)hp);now rewrite E|lia].
- refine(proj1(proj1(proj1(proj1(sload_frame (fun _=>True) g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg (proj1(proj1(proj1(proj1 Q)))) Fr Gap Kg LoK Space Sg Order Fg
(fun _ _ _ _=>Logic.I) _ (fun _ _ _ _ _ _=>Logic.I) Logic.I Q Act Flow))))).
intros site f args Stack Here x body ls rt o z At (Bank & _) En Body Good.
exact(conj(stack_inv_q _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Bank En Body Good) Logic.I).
Qed.
End Qc0h.

Module QaF1.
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
Import Qmi QlA QiY Qas QBA Qiy Qap QaT Qdl QaK Qcq Qak QaE QQ QcQ Qai QJ Qac Qkf QdyD Qra Qc0h QMx QpP Qqa Qrz Qags Qhf Qi0 QaQ QN QG Qdp.
Import Qyb.
Import QtK QIC Qc1 QY.
Import QWC.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem load_storage_head input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->
current_chain x ev rec tail ->payment_key_stack bs tx msg fence first x ->target_stack head bs msg x ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
placed_frame_buffer s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->caller_table_links s ->lower<=clock t ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
preserves_regions s t bs tx msg fence first ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations t p b len ->packet_allocations s p b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t ((ev,rec)::tail) /\cache_motion s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets (e & rr & aa & ak & _ & _ & _ & L) Buf Journal Stack (regions & Owned & All) Links Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(Order & ws & item & WS & Work & Floor & _ & Place & Cache & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(readable_target_frame bs tx msg fence first x s ev Eq Target)as T.
refine(storage_after_cache_read s t bs pl rows n bo arr tx log buf msg fence first _ ws item kb Old _ After (conj Place Cache) Reserved0 _ Back _).
- change(2701132496<=w2n bs)in Sponge;lia.
- exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros address lo items Prev Loc Sep Inner.
exact(proj2(load_dispatch_rows input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first tail l aa ak
ws item kb first (n2w 0) address lo items D Site Fetch Run X Fr Gap (proj2 L) U P Time Buf (proj1 Old) Links T Key Work WS Floor Before GapKey After
(conj Place Cache) Prev Loc Sep Inner)).
Qed.
End QaF1.

Module QaR0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qik Qcx QRH QarV QP1 QbnC QMv QY Qah QMy Qiy QdR QaT Qatx Qih QaK Qcq Qdh QQ QcQ QbO Qab QJ Qac Q09 QN Qam QG Qad Qay.
Import Qvb QhU QGm Qkf QpP QkM Qyb.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.



Import ListNotations.

Theorem receipt_log_cache {F}(start s t:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first ws item kb:
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
160<=op<=164 ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->placed_frame_buffer s ev ->guest_arenas s ->copy_ready s ->
reserved_log s bs tx msg fence first ev ->
packet_cache_gap msg s ((ev,rec)::tail) ->
w2n ws+40<=w2n bs ->cache_record_gaps bs tx msg item ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->evaluate(frame_dispatch_call,s)=(None,t) ->
cache_placed t ws bs /\live_cache t ws item.
Proof.
intros M Site Range Fetch N X Buf Arena Ready Res Clear Room Loc Cache Place Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof X as(((E & _) & _) & (Act & _) & _ & L88).
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & H64 & Gas & Align & _).
pose proof Cache as(Live & _ & _ & hp & old & fresh & warm & Layout & _).
assert(Storage:frame_log_storage s ev l hp (fun a=>w2n a+8<=w2n bs \/
exists base len,cache_regions ws item base len /\contained_word base len a)).
{ destruct(reserved_log_storage s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act L88 Res Layout)as(data & count & cap & H & Hi & Vec & Pos & Fit & Low & Top & Gap & _).
pose proof Layout as(_ & _ & _ & F1 & F2 & F3 & F4 & F5 & _).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
assert(Below:forall base len,cache_regions ws item base len ->w2n base+len<=w2n hp).
{ pose proof Live as(h & Hh & _ & _ & Ws & C).
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-.
intros b k I;exact(proj2(proj2(cache_regions_fit s hp ws item Ws C b k I))). }
intros a A.
assert(FitA:w2n a+8<=w2n hp).
{ destruct A as[| (b & k & I & W)];[lia|specialize(Below b k I);unfold contained_word in W;lia]. }
split;[exact FitA|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L88(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above & _).
destruct A as[|(b & k & I & W)];[lia|].
unfold contained_word in W;destruct I as[(-> & ->)|Seg];[lia|].
destruct(proj2(proj2(Loc b k Seg)))as[High|End];[|lia].
assert(Alloc:packet_allocations s ev data (8*cap)).
{ right;exists l,cap;exact(conj L88(conj(proj1 Vec)(conj(proj2(proj2 Vec))(conj Small(conj D eq_refl))))). }
specialize(Clear ws item Live ev rec (or_introl eq_refl) data (8*cap) Alloc b k Seg High).
unfold segment_apart in Clear;lia. }
destruct(log_protected_dispatch start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch
Ms N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)
as(_ & Bs & Ts & Keep & _ & stop & Ptr & Al & Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
split.
- refine(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros x _ Bound;apply Keep;now left.
- destruct Live as(h & H & _ & _ & Low & C).
pose proof(proj1 Layout)as H0;unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
exists stop;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(cache_regions_frame s t hp stop ws item C (proj1 Bounds) _ D B _).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Call).
+ intros base len a R W;apply Keep;right;exists base,len;auto.
Qed.
End QaR0.

Module Qatg.
Import QaQ.
Import QFm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qm9 BBCopy QaqY QarV QQJ QaIP Qc1 QGm QY QhB Qiy QdR QaT Qdl Qcq QQ QcQ Qab QsZ Qul QJ Qac Qag Qaql Q4j QUD QtK QIC Qhf Qi0 QN QG Qad Qay.
Import Qcx QhU QhY Qas QBA Qap QpJ QaE Qkf QpP QaEw QacE QaR0 QaI1 Qaxq QaeF QEO Qs3 QaR QkM Qdh Qam QlA QaHu.
Import extra.
Import ListNotations.
Import Qgu Qqi.
Import QWC.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem log_storage_head input ctxt s0 k (en u:S) root stack ev rec tail l op bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call en ->
160<=op<=164 ->eval en frame_opcode_fetch=Some(ValWord(n2w op)) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
current_chain en ev rec tail ->reserved_chain en bs tx msg fence first((ev,rec)::tail) ->
placed_frame_buffer en ev ->guest_arenas en ->copy_ready en ->reserved_log en bs tx msg fence first ev ->
receipt_order en ->w2n log+journal_bytes<=w2n tx ->
evaluate(frame_dispatch_call,en)=(None,u) ->observed_equal en u ev rec ->
preserves_regions en u bs tx msg fence first ->
storage_head bs pl rows n bo arr tx log buf msg fence first en ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) /\cache_motion en u.
Proof.
intros D start M Site Range Fetch N X Chain C Buf Arena Ready Res Order After Call Obs Move Old.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct(initialized_dispatch_key_bounds input ctxt s0 k en D Site)as(block & kb & Low & Al & B & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & item & W & _ & _ & Loc & Place & Cache & Sep).
pose proof Cache as(Live & _ & _ & hp & old & fresh & warm & Lay & _).
pose proof Lay as(Ptr & _ & Hi & _).
destruct(receipt_order_log en ev rec tail l Order Chain X)as(Tail & Big).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_ & Pen & _ & L).
destruct(copy_cells en ev Buf Arena (Ready ev(proj1(proj1(proj1 X)))))as(H32 & H64 & Gas & Align & _).
assert(Origin:log_range_origin en u ev rec tail l hp).
{ refine(log_dispatch_range start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call).
intros x more Eq Rtx Px.
assert(Top:heap_ptr_at x hp)by(change(heap_ptr_at(state_frame x)hp);rewrite Eq;exact Ptr).
assert(Lx:gas_cell x ev 88=panSem.Word l)by(change(gas_cell(state_frame x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:log_tail_apart x ev tail)by(change(log_tail_apart(state_frame x)ev tail);rewrite Eq;exact Tail).
exact(reserved_frozen_log x ev rec tail l bs tx msg fence first hp more Px Lx
(reserved_log_transfer en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi). }
assert(Room:w2n ws+40<=w2n bs).
{ specialize(Sep ws 40(or_introl(conj eq_refl eq_refl)));unfold segment_apart in Sep;lia. }
destruct(receipt_log_cache start en u root stack ev rec tail l op bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws item kb
M Site Range Fetch N X Buf Arena Ready Res (proj1(proj2(proj2 Old)) C) Room Loc Cache Place Call)as(Pl & Li).
split.
2:{ refine(cache_motion_witness en u ws item item Live Li _).
intros base T b len _ _ _ Clear;exact Clear. }
refine(proj1(storage_rows_growing en u bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _)).
- intros w q Curr _ _.
destruct(live_cache_unique en ws item w q Live Curr)as(-> & ->).
exact(conj Li Pl).
- intros address lo items Rows Clear.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(log_rows_storage en ev rec l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm items
(proj1 Pen) L Res Lay After Ext (Clear C ev rec (or_introl eq_refl)))as Storage.
pose proof(dispatch_counter_frame en u _ Men Fetch (log_counters op Range) Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(log_rows_post en u ev rec bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo hp old fresh warm items
Rows Lay After Dom Byte J _).
exact(log_protected_dispatch start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call).
- intros _ p r I b len Item.
pose proof Origin as(St & _ & stop & Top & _).
pose proof(log_packet_segments en u ev rec tail l hp stop root stack _ Chain N X Obs Top Origin Big
(chain_regions_seed en ev rec tail Chain))as More.
destruct(More ev rec tail (chain_regions_exit en u ev rec tail root stack Chain N (proj1(proj1 St)) Obs) p r I b len Item)as[Prev|(Fresh & _)].
+ left;exact(conj C Prev).
+ right;intros base A;unfold heap_ptr_at in A,Ptr;rewrite Ptr in A;injection A as <-;exact Fresh.
Qed.

Theorem log_storage_iteration input ctxt s0 k (x a u y:S) bs pl rows n bo arr tx log buf msg fence first (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call a ->
List.In(w2n op)log_bytes ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
banked_buffer_head start x ->protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
guest_arenas x ->copy_ready a ->w2n log+journal_bytes<=w2n tx ->
evaluate(frame_dispatch_call,a)=(None,u) ->preserves_regions a u bs tx msg fence first ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y /\cache_motion x y.
Proof.
intros D start M Site Hit Fetch Begin End Time
(ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _ & Buf & _)
(Full & Floor & Own & Order & Store) Arena Ready After Call Move.
pose proof(proj1 Exec)as(E & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X) & _).
pose proof(xinv_data x a root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
assert(C:current_chain a ev rec tail).
{ destruct Chain as(E1 & R1 & Ch).
rewrite <-(f_equal (@globals 64 _) Begin:globals a=globals x)in E1,R1.
exact(conj E1(conj R1(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Begin) Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(packet_owner_reserved start x bs tx msg fence first Full Floor Own)as(Res & Logs).
assert(R:reserved_chain a bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & Rt & All).
exists owns;split;[exact(preserve_reservations_frame x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(relocated_segment (state_frame x)p b len);rewrite <-Begin;exact Item. }
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Begin;exact Buf).
assert(Aa:guest_arenas a)by(change(guest_arenas(state_frame a));rewrite Begin;exact Arena).
pose proof(receipt_order_frame x a Begin Order)as Oa.
destruct(receipt_order_log a ev rec tail l Oa C Xa)as(Tail & Big).
destruct(packet_log_dispatch start a u root stack ev rec tail l (w2n op) bs tx msg fence first
M Site Range Fetch (path_mapped _ _ _ _ M Site) Nest Xa C R Ba Aa Ready
(reserved_log_transfer x a bs tx msg fence first ev Begin (Logs ev rec tail Chain ev rec (or_introl eq_refl)))
Tail Big (packet_stack_frame x a msg Begin Floor)(packet_owner_frame x a bs tx msg fence first Begin Own) Oa Call)
as(Xu & Obs & NewFloor & NewOwner & Ou).

enough(Post:storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) /\cache_motion a u).
{ exact(conj(stationary_chains start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Begin End Time Nest Spill Launch Xu Obs (proj1 Post))(cache_motion_frame x a u y Begin End (proj2 Post))). }
exact(log_storage_head input ctxt s0 k a u root stack ev rec tail l (w2n op) bs pl rows n bo arr tx log buf msg fence first
D M Site Range Fetch Nest Xa C R Ba Aa Ready
(reserved_log_transfer x a bs tx msg fence first ev Begin (Logs ev rec tail Chain ev rec (or_introl eq_refl)))
Oa After Call Obs Move (storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Begin (Store ev rec tail Chain))).
Qed.
End Qatg.

Module QdyJ.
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
Import QkH QbP QaA QkM QTO Qa66 QhU QRO QiY QaL4 QFl QT QU QaTP Qav Qap QpJ QaT Qak QaE Qi5 QQ QcP Qcy Qab Qai QbQ QJ Qc9 Qac QcFd Qey QfB Qpa Qaa QN Qmk QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Lemma reached_resident_rows input ctxt s0 k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
mapped start ->reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Map Root U P Tables B After Sponge Phase Block Addr Run Time.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E;exact(rows_frame_step a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(table_resident_key_frame s en tx 8 20 key E Phase)as Tx.
pose proof(table_resident_key_frame s en bs 72 20 key E Block)as Bs.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(resident_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D (Qaa.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge B After key Tx Bs (Ad _ Addr) GE). }
pose proof(reached_root (function_body guestFn_get_account)s)as Visit.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & _) & _) & _).
pose proof(Qaa.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
exact(rows_heap_step b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Tb Alloc
(fun k I=>empty_globals b u (path_mapped _ _ _ _ Map Site) Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate)) B After).
Qed.

Theorem dispatch_account_storage input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_key bs tx msg fence first s key ->has_word s(strlit "addr")key ->
let R:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
R s ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->R t /\cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge Before After Ix key Key Addr R Rows Prefix Placed.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(dispatch_account_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P Run Time Work Sponge key)as Cache.
destruct(readable_key_reads bs tx msg fence first s key Key (proj2(proj2 Ix)))as[Sep|Resident].
- assert(Mode:lookup_key s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
pose proof(key_facts_of_lookup s bs tx key (proj2(proj2 Ix))Mode)as Pair.
split;[|exact(Cache (or_introl Pair) Addr Prefix Placed)].
exact(get_account_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
D Root U P Run Time Sponge Before After key (proj1 Pair)(proj2 Pair) Addr Rows).
- split;[|exact(Cache (or_intror Resident) Addr Prefix Placed)].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qak.declaration_domain guestAst _ initial D)).
exact(reached_resident_rows input ctxt initial k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items key ret
D M Root U P Rows Before After Sponge (proj1 Resident)(proj2 Resident) Addr Run Time).
Qed.
End QdyJ.

Module Qc0i.
Import Qct.
Import QaoU Qcqc QaiA Qgk Qaw.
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
Import QRH Q1I QkM QhU Qvb QiY QaAh QaVA Qbz0 QFl QT QaBD Qh3 Qdm Qrb Qap QpJ QaT Qaq Q33 QKU Qak QaE Qi5 Qa4 QNH QQ QcP QbO Qab Qaf7 Qagr QawH Qai QJ Qc9 Qac Qag QdyJ Qaa QN QpO QaFY QG Qxl Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem self_dispatch_with_snapshot input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
let R:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
R a ->cache_placed a ws bs ->C a ->(R u /\cache_placed u ws bs /\C u) /\ Qgk.account_snapshot a u bs tx.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(executing_stack_floor a ev rec St)as Floor.
set(Inv:=fun x=>R x /\cache_placed x ws bs /\C x /\executing_stack_state x ev rec /\Qgk.account_snapshot a x bs tx).
assert(Same:forall x y,state_frame y=state_frame x ->Inv x ->Inv y).
{ intros x y F (Ry & Place & Cc & Stack & Snap).
split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Ry)|].
split;[exact(cache_placed_eq x y ws bs F Place)|].
split;[exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[|exact(account_snapshot_frame a x y bs tx F Snap)].
exact(executing_stack_data x y ev rec (f_equal (@memory_globals _) F) Stack). }
assert(BodyStep:forall h t r,reached frame_dispatch_call a (function_body guestFn_op_selfbalance) h ->
state_frame h=state_frame a ->evaluate(function_body guestFn_op_selfbalance,h)=(r,t) ->finish_or_error r ->Inv t).
2:{ assert(Return:R u /\dispatch_snapshot a bs pl rows n bo arr tx log builder msg fence first u /\ startup_stack u ev rec).
{ refine(placed_rows_dispatch _ (dispatch_snapshot_keep a bs pl rows n bo arr tx log builder msg fence first)
frame_dispatch_call a a u ev rec 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
(or_introl eq_refl) (reached_root _ _) Fetch M Fr Gap Floor Before After _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(H & _ & _ & X & Snap).
pose proof H as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
exact(conj H(conj (conj RM Snap)(proj1 X))). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(simple_placed_cache frame_dispatch_call a a u 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) (reached_root _ _) Fetch M Fr Floor Gap _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(_ & L & H & X & _);exact(conj(proj1 X)(conj L H)). }
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Same a h E(conj Rows(conj Placed(conj Cache(conj St(account_snapshot_start a bs tx))))))as I.
destruct(readable_target_frame bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & Top & _).
change(w2n heap_limit)with scratchStart in Cap;lia. }
refine(selfbalance_fee_body frame_dispatch_call a h t ev cm target r
Inv At Mh Fr Range Ptr Name (fun x Q=>proj1(proj1(proj1(proj2(proj2(proj2 Q)))))) Same _ _ I Body Good).
- intros stmt x y o fuel Check Mx (Ry & Place & Cc & Stack & Snap) Call Flow.
pose proof(proj1 Stack)as Sx.
split;[exact(rows_stack_step stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr Sx Call Flow Before After Ry)|].
split.
{ apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Place).
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_ & _ & Keep).
pose proof Cc as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Keep;change(w2n heap_limit)with scratchStart in Max;lia. }
split;[exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr Sx Call Flow Cc)|].
split.
2:{ destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_ & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
pose proof Ry as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(account_snapshot_trans a x y bs tx Snap
(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ W=>W) Dom Byte _)).
intros addr _ End _ _;exact(Keep addr End). }
exact(executing_stack_phrase stmt x y ev rec fuel o Check Mx Fr Sx (proj1(proj2 Stack))(proj2(proj2 Stack))Call Flow).
- intros en z v Site (mid & Fee & Eq) Arg (Ry & Place & Cc & Q & Snap) Get.
pose proof(balance_fee_outer h mid en ev Mh (proj1(proj1(proj1(proj2(proj2(proj2 I)))))) Fr Fee Eq)as Outer.
pose proof(outer_trans a h en ev(outer_data a h ev(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1 Q))as Ae.
destruct(All)as(Dom & B & Keys & Words).
pose proof(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_ & Live & _ & Reads).
pose proof(proj2(outer_effect h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(lookup_indexes_frame a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(readable_key_reads bs tx msg fence first en target
(readable_key_regions bs tx msg fence first h en target Pass Key) Reads)as Query.
assert(Phase:readable_phase true en tx target).
{ destruct Query as[[L|H]|[resident _]].
- left;right;exact(indexed_low_read en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact resident. }
destruct(executing_scratch_ptr en ev rec Q)as(sp & Sp & Bound & Cap).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)
by(intros x X;exact(readable_account_high input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia) ltac:(lia) U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_introl eq_refl)).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_introl eq_refl))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(get_account_returns_scratch en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(executing_stack_high_keys en z ev rec Fr Gap Gk High Q)as Stack.
destruct(dispatch_account_storage input ctxt s0 k a en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items
D Root Site U P Get ltac:(lia) Work Sponge Before After (proj2 EnIx) target
(readable_key_regions bs tx msg fence first h en target Pass Key) Arg Ry Cc Place)as(New & Pl & Ca).
refine(conj New(conj Pl(conj Ca(conj Stack(account_snapshot_trans a en z bs tx Snap _))))).
exact(get_account_snapshot input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Get
ltac:(lia) Sponge (proj2 EnIx) target (readable_key_regions bs tx msg fence first h en target Pass Key) Arg).
Qed.

Theorem self_dispatch_storage input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
let R:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
R a ->cache_placed a ws bs ->C a ->R u /\cache_placed u ws bs /\C u.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
exact(proj1(self_dispatch_with_snapshot input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items
D U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work Rows Placed Cache)).
Qed.
End Qc0i.

Module QaI4.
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
Import QlA Qcx QhU QhY QiY Qas QBA Qiy Qap QpJ QaT Qdl QaE QcQ Qai QJ Qac Qkf Qra QLx QZF QMx Qc0i QpP QaEw Qqa Qrz Qhf Qi0 QaH QaQ QN QG Qdp.
Import Qyb.
Import QWC.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem self_storage_head input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->
current_chain x ev rec tail ->payment_key_stack bs tx msg fence first x ->target_stack head bs msg x ->
runtime_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
caller_table_links s ->lower<=clock t ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
preserves_regions s t bs tx msg fence first ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations t p b len ->packet_allocations s p b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t ((ev,rec)::tail) /\cache_motion s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets R Links Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as((_ & Top) & ws & item & _ & Work & _ & _ & Place & Cache & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first R Links ltac:(lia))as Ix.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(readable_target_frame bs tx msg fence first x s ev Eq Target)as T.
assert(Step:forall address lo items,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items /\
cache_placed t ws bs /\live_cache t ws item).
{ intros address lo items Prev.
destruct(self_dispatch_storage input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws item kb first (n2w 0) address lo items
D U P Site Fetch Run Time (proj1 X) Fr Gap Ix T Sponge Before After Work Prev Place Cache)as(Post & Pl & Live & _).
exact(conj Post(conj Pl Live)). }
refine(storage_rows_motion s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q (proj1 Cache) Curr)as(-> & ->).
destruct Old as(_ & _ & _ & address & lo & prior & _ & Hist & Fl & _).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items & Prev & _).
destruct(Step address lo items Prev)as(_ & Pl & Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End QaI4.

Module Qavk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import Qm9 BBCopy QlA Qgu QhB Qiy QaT QZ QbF Qaq Qih Qdl Qcq Qb1 QbA QcQ Qpg QFz QJ Qac Qag QJJ QtK Qqi QpP Qhf Qi0 QN QG Ql7.
Import extra.
Import ListNotations.
Import Qyb Qavd QmO QY.
Import QWC.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma active_header_back (a out:S) ev rec:
frame_record ev ->full_packet a ev rec ->
(forall x,owned_packet_cell a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->
forall b len,packet_allocations out ev b len ->packet_allocations a ev b len.
Proof.
intros (Pf & Roof & _) Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab & keys & nodes & ord & max & size & stride & Name & _ & (O & NN & KK & T & Room) & (v & d & n & m & Slot & _ & Hv & Lv & _) & _).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply frame_slot_offset;lia).
intros b len [Del|(l & cap & S0 & D & Size & Rest)].
2:{ assert(Keep88:gas_cell out ev 88=gas_cell a ev 88).
{ apply K;[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]. }
rewrite Keep88,Slot in S0;injection S0 as <-.
assert(KeepV:forall i,List.In i [0;8;16] ->gas_cell out v i=gas_cell a v i).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;auto]|].
rewrite Off by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
rewrite KeepV in D by(cbn;tauto);rewrite KeepV in Size by(cbn;tauto).
right;exists v,cap;auto. }
left.
refine(relocated_back_five a out ev tab b len Name _ _ Del).
- apply K;[left;exists tab;split;[exact Name|right;now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i I;assert(Sm:i<88)by(cbn in I;intuition lia).
apply K;[left;exists tab;split;[exact Name|right;right;left]|];rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma stationary_back (a u:S) root stack ev rec tail l:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->
observed_equal a u ev rec ->
(forall x,owned_packet_cell a ev x ->scratchStart<=w2n x ->memory u x=memory a x) ->
forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations u p b len ->packet_allocations a p b len.
Proof.
intros Nest Xa Obs Keep p r I b len Rs.
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
destruct I as[Pair|I].
- injection Pair as <- <-;exact(active_header_back a u ev rec Fe (proj1(proj1(proj2 Xa))) Keep b len Rs).
- pose proof(proj1(proj2 Xa))as Ps.
destruct(nested_records_above _ _ _ _ _ Nest p r I)as(Above & Fr).
pose proof Ps as(_ & Tl & _).
refine(parked_allocations_high a u ev p r _ Fr Above (Tl p r I) b len Rs).
intros addr HighAddr;apply Obs;split;[right;exact HighAddr|].
intro Ex;subst addr;rewrite frame_slot_offset in HighAddr by(pose proof(w2n_lt r);lia);lia.
Qed.

 
Theorem stationary_storage (start head x y a u:S) lower bs pl rows n bo arr tx log buf msg fence first Live Covered (op:word 8):
packet_stationary_step start head lower bs tx msg fence first Live Covered ->
Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
preserves_regions a u bs tx msg fence first ->
((w2n op=60 \/List.In(w2n op)log_bytes) ->copy_ready a) ->Covered(w2n op) ->
banked_buffer_head start x ->protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
(forall root stack ev rec tail l,nested_frames root stack ((ev,rec)::tail) ->current_chain x ev rec tail ->xinv ev rec tail l a ->
placed_frame_buffer a ev ->reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first a ((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations u p b len ->packet_allocations a p b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) /\cache_motion a u) ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y /\cache_motion x y.
Proof.
intros Step Past On Time Lx Entry End Le Visit Fetch Call Low Move Copy Byte
(ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _ & Buf & _)
(Full & Old & Owned & Order & Store) Rule.
pose proof(proj1 Exec)as(E & Cur & _).
assert(Cx:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cx)as((l & X) & _).
pose proof(xinv_data x a root stack ev rec tail l Nest (f_equal(@memory_globals _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj1(packet_owner_reserved start x bs tx msg fence first Full Old Owned))as Res.
destruct(Step x Past On Time Lx a u op Entry Visit Fetch Call Low Move Copy root stack ev rec tail l Nest Cx Res Xa Buf Byte)as(Xu & Obs & Keep).
enough(Post:storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) /\cache_motion a u).
{ exact(conj(stationary_chains start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Le Nest Spill Launch Xu Obs (proj1 Post))(cache_motion_frame x a u y Entry End (proj2 Post))). }
refine(Rule root stack ev rec tail l Nest Cx Xa _ _ _
(stationary_back a u root stack ev rec tail l Nest Xa Obs Keep)).
- change(placed_frame_buffer(state_frame a)ev);now rewrite Entry.
- exact(reserved_chain_mg x a bs tx msg fence first _ (f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)(proj2 Res ev rec tail Cx)).
- exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Entry (Store ev rec tail Cx)).
Qed.
End Qavk.

Module QcFh.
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
Import QiY QaVA QY QaBD Qdm Qrb QaT QZ Qaq Q33 QKU Qak Qi5 Qlo QNH QQ QcP QbO Qab Qaf7 Qagr QawH Qai QJ Qag QbS0 Qaa QN QpO QaFY QG Qqd Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem selfbalance_placement input ctxt s0 k lower (a u:S) ev rec l bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
placeP a ev rec l ->placeP u ev rec l.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Pl.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(simple_place_dispatch a u ev rec l 71 (or_introl eq_refl) Fetch M Fr Gap _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(placeP_data a h ev rec l (f_equal (@memory_globals _) E) Pl)as I.
destruct(readable_target_frame bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & Top & _).
change(w2n heap_limit)with scratchStart in Cap;lia. }
refine(selfbalance_fee_body frame_dispatch_call a h t ev cm target r
(fun x=>placeP x ev rec l) At Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q)))
(fun x y Eq=>placeP_data x y ev rec l (f_equal (@memory_globals _) Eq)) _ _ I Body Good).
- intros stmt x y o fuel Check Mx (X & Placement & Log) Step Flow.
exact(conj(executing_stack_phrase stmt x y ev rec fuel o Check Mx Fr (proj1 X)
(proj1(proj2 X)) (proj2(proj2 X)) Step Flow)
(stack_phrase_placement stmt x y ev rec l fuel o Check Mx Fr Gap X Placement Log Step Flow)).
- intros en z v Site (mid & Fee & Eq) Arg Q Get.
pose proof(balance_fee_outer h mid en ev Mh (proj1(proj1(proj1 I))) Fr Fee Eq)as Outer.
pose proof(outer_trans a h en ev(outer_data a h ev(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom & B & Keys & Words).
destruct(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as(_ & Live & _ & Reads).
pose proof(proj2(outer_effect h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(lookup_indexes_frame a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(readable_key_reads bs tx msg fence first en target
(readable_key_regions bs tx msg fence first h en target Pass Key) Reads)as Query.
assert(Phase:readable_phase true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(indexed_low_read en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(executing_scratch_ptr en ev rec(proj1 Q))as(sp & Sp & Bound & Cap).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)
by(intros x X;exact(readable_account_high input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia) ltac:(lia) U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_introl eq_refl)).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_introl eq_refl))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(get_account_returns_scratch en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(executing_stack_high_keys en z ev rec Fr Gap Gk High (proj1 Q))as Stack.
split;[exact Stack|].
assert(Same:forall i,i<=232 ->gas_cell z ev i=gas_cell en ev i).
{ intros i Small;unfold gas_cell;apply High.
pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+ intros base cap B0 C0;rewrite Same in B0,C0 by lia;exact(proj1(proj2 Q)base cap B0 C0).
+ rewrite Same by lia;exact(proj2(proj2 Q)).
Qed.
End QcFh.

Module Qc0j.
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
Import QlA Qamj Qbdo QiY QhB Qiy QaT Qaq Qcq Qak Qi5 QQ QcQ QbO Qpg Qab Qai QJ QcpV QcFh Qhf Qi0 QN Qam QaFY QG.
Import Qae Qap Q7Y.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.

Theorem packet_selfbalance input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first s ev ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
w2n sponge_frontier<=w2n bs ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Fetch Run Time X Fr Gap Ix T Nest Buf C Move Sponge.
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain _ _ _ D)]).
pose proof(proj1 Ix)as(hp & old & fresh & warm & Hp & _ & Lim & _).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(selfbalance_placement input ctxt s0 k lower s t ev rec l bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T (conj St Place))as Post.
destruct(selfbalance_light input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Buf Fr Gap Ix T)as((_ & Obs) & _).
assert(Keep:forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
exact(selfbalance_cell input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live (or_introl Above)). }
assert(Heap:(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment s p b len ->
forall x,contained_word b len x ->memory t x=memory s x)).
{ intros p r I b len Item addr Cell.
destruct C as(owns & R & O).
destruct(O p r I b len Item)as(Own & Big).
pose proof R as(hp0 & _ & _ & _ & _ & _ & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit b len Own)as(_ & _ & Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold contained_word in Cell;change(w2n heap_limit)with scratchStart in Cap;lia).
destruct(below_slot s ev rec addr Fr Gap St LowWord)as(Clear & Hand & Live).
refine(selfbalance_cell input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live (or_intror(or_intror(conj Sponge _)))).
exists owns,b,len;exact(conj R(conj Own(conj Big Cell))). }
pose proof(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End Qc0j.

Module QbTg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc1 Qd5 QbF Qcq Qeq QaR QcQ QJ Qg2 Qac QJJ QauH Qi0 QaH QN.
Import Qc0j Qrz QMx Qqa Qra QLx Qdp QNH Qaz QiY Qap QaQ Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma stationary_join (start head:S) lower bs tx msg fence first Live (A B:N->Prop):
packet_stationary_step start head lower bs tx msg fence first Live A ->
packet_stationary_step start head lower bs tx msg fence first Live B ->
packet_stationary_step start head lower bs tx msg fence first Live (fun v=>A v \/B v).
Proof.
intros Left Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf [Hit|Hit].
- exact(Left x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
- exact(Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
Qed.

Lemma packet_self_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->w2n sponge_frontier<=w2n bs ->
receipt_root_query head msg owns ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first /\caller_table_links x) ->
packet_stationary_step start head lower bs tx msg fence first
(fun x=>Live x /\payment_key_stack bs tx msg fence first x /\target_stack head bs msg x) (fun v=>v=71).
Proof.
intros D start U P Bound (_ & _ & _ & Limit & _) Sponge Query Tables x Prefix Enabled TimeX (LiveX & Keys & Targets) a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x LiveX)as(Rt & R & Links).
pose proof(receipt_lookup_indexes x bs pl rows n bo arr tx log builder msg fence first R Links ltac:(lia))as Ix.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail Targets Chain Missing)). }
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(packet_selfbalance input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D U P Site Fetch Run Time X Fr Gap (lookup_indexes_frame x a _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(readable_target_frame bs tx msg fence first x a ev Eq Target) Nest _ _ Move Sponge).
- change(placed_frame_buffer(state_frame a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(reservedRows & ResTables & All).
exists reservedRows;split;[exact(preserve_reservations_frame x a bs tx msg fence first Eq reservedRows ResTables)|].
intros p r I b len Item;apply(All p r I b len).
change(relocated_segment (state_frame x)p b len);rewrite <-Eq;exact Item.
Qed.
End QbTg.

Module QbTh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc1 Qd5 QbF Qcq Qeq QaR QcQ QJ Qg2 Qac QJJ QauH Qi0 QaH QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma packet_tstore_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
(forall x,Live x ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first) ->
packet_stationary_step start head lower bs tx msg fence first Live (fun v=>v=93).
Proof.
intros D start (Before & Bo & Arr & Tx & _) Journal Tables x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Journal x (buffer_prefix_reached head x Prefix))as(J & Cap).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Gl:globals a=globals x)by exact(f_equal (@globals 64 _) Eq).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(packet_tstore_ready input ctxt s0 k a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D Site Fetch Run X Fr Gap (runtime_msg_state_frame x a _ _ _ _ _ _ _ _ _ _ _ _ Eq (Tables x LiveX))
Before ltac:(lia) ltac:(now rewrite Gl) ltac:(now rewrite Gl) Nest _ _ Move).
- change(placed_frame_buffer(state_frame a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(owns & R & All).
exists owns;split;[exact(preserve_reservations_frame x a bs tx msg fence first Eq owns R)|].
intros p r I b len Item;apply(All p r I b len).
change(relocated_segment (state_frame x)p b len);rewrite <-Eq;exact Item.
Qed.
End QbTh.

Module Qayn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qd5 Qap QbF QaR Qai QJ QaCA QoC Qra QbqZ QaHv QbTg QbTh QJJ QZF Qqi QpP QaVJ Qqa Qrz QaH QaQ QN QG Qaz Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition steady_byte (v:N):=(v=93 \/v=71) \/(account_packet_byte v \/v=84).

Section Steady.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).
Definition steady_input x:=Live x /\
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x /\
storage_chains bs pl rows n bo arr tx log buf msg fence first x.
Definition steady_live x:=steady_input x /\payment_key_stack bs tx msg fence first x /\target_stack head bs msg x.

 
Lemma steady_load lower:
load_packet_site start head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first steady_live.
Proof.
intros x Past On Time ((Lx & (_ & _ & _ & J) & Store) & _) a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Eq (Store ev rec tail Chain))
as(Owner & Loc & High & Write).
destruct(access_registered a _ bs pl rows n bo arr tx log buf msg fence first 84 Owner Loc
(fun r w i c p v h b n d=>High r w i c p v h b n(or_introl d))
(fun _=>R) (fun E=>False_rect _ ltac:(discriminate E)))as[(ws & item & W & B & P & _)|(Read & _)].
- exact(load_from_low_cache _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P (proj1(J Past Lx a Eq)) R).
- exact(Read eq_refl).
Qed.
End Steady.

Theorem steady_packet input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->w2n sponge_frontier<=w2n bs ->
receipt_root_query head msg owns ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links x) ->
packet_stationary_step start head lower bs tx msg fence first
(steady_live start head bs pl rows n bo arr tx log buf msg fence first Live) steady_byte.
Proof.
intros D start U P Bound Geo Front Query Journal Tables.
set(Active:=steady_live start head bs pl rows n bo arr tx log buf msg fence first Live).
set(builder:=BuilderKeyBuffer buf).
refine(stationary_join start head lower bs tx msg fence first Active (fun v=>v=93 \/v=71) (fun v=>account_packet_byte v \/v=84)
(stationary_join start head lower bs tx msg fence first Active (fun v=>v=93) (fun v=>v=71)
(packet_tstore_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor Active D Geo Journal
(fun x H=>proj1(proj2(Tables x (proj1(proj1 H))))))
(packet_self_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns
(steady_input start head bs pl rows n bo arr tx log buf msg fence first Live) D U P Bound Geo Front Query
(fun x H=>Tables x (proj1 H))))
(stationary_join start head lower bs tx msg fence first Active account_packet_byte (fun v=>v=84)
(packet_account_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _)
(packet_load_step input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _
(steady_load start head bs pl rows n bo arr tx log buf msg fence first Live lower)))).
- intros x Past On Time ((Lx & (_ & _ & _ & J) & _) & _) a Eq.
destruct(J Past Lx a Eq)as(_ & Base & _ & _ & Act & Core & _).
exact(conj Base(conj Act Core)).
- intros x Past On Time ((Lx & (_ & _ & _ & J) & _) & _) a Eq.
destruct(J Past Lx a Eq)as(_ & _ & _ & _ & Act & _);exact Act.
Qed.
End Qayn.

Module Qbah.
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
Import Qcx QhY QVW Qbqc Qas QaE QWC Qrl QUO Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma motion_same_tail {F}(s x y:state 64 F) ws item:
live_cache x ws item ->live_cache y ws item ->cache_motion s x ->cache_motion s y.
Proof.
intros X Y Prior hp w old post H A B.
destruct(live_cache_unique y ws item w post Y B)as(-> & ->).
exact(Prior hp _ _ _ H A X).
Qed.

Lemma motion_operand (s x y:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
operand_heap x y ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
cache_motion s x ->
store_bundle y bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion s y.
Proof.
intros Before After Op Pre Prior.
split;[exact(store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
destruct Pre as(_ & item & address & inner & (Place & Prefix) & _).
pose proof Prefix as((hp & H & A & Cap & _) & _).
destruct Op as(G & D & Byte & K).
refine(motion_same_tail s x y ws item (proj1 Prefix) _ Prior).
refine(proj1(proj2(cache_heap_step x y ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp
Place Prefix H _ A (conj(N.le_refl _)Cap) _ D Byte _))).
- unfold heap_ptr_at;now rewrite G.
- intros;now rewrite G.
- intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
Qed.
End Qbah.

Module QdyK.
Import Qcqc Qg2.
Import Qgk QaiA Qaw.
Import Qre.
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
Import Qik Q1I Qvb QaAh QFl Qas QT Qah QU QaT Qaq QaE Qa4 Qa3l QQ QbO QaN Qct QJ Qac Qag Qrl Qlp QmC Qqy QN QEg QaF.
Import QWC QkM Qbah.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


 
Theorem history_floor_store_return (s t:S) ev rec bs pl rows n bo arr tx log buf msg fence first address lo:
let builder:=BuilderKeyBuffer buf in
let I:=fun x:state 64 HostMemory.HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\Qgk.account_snapshot s x bs tx in
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall h y r,reached frame_dispatch_call s (function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->finish_or_error r ->
(forall ret,r=Some(panSem.Return ret) ->state_frame t=state_frame y) ->
I y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Body Call.
set(en_d:=dispatch_entry s(n2w 85)).
pose proof(reached_dispatch_entry frame_dispatch_call s s t _(proj1 M)(reached_root _ _) Fetch Call)as Dispatch.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t _ k (proj1 M) Fetch Call W)as(z & j & J & Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\finish_or_error r).
{ destruct Result as[(rv & Run & _)|(exn & h & Run & _)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r & Run & Ok).
assert(Found:exists y,state_frame z=state_frame y /\I y /\startup_stack y ev rec).
{ assert(Hop:has_word en_d(strlit "op")(n2w 85)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen frame_dispatch_call s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv & R & -> & _)|(exn & hd & R & _)].
+ exact Fin.
+ fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(handler_exception_gen frame_dispatch_call s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl (fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y & SF & ((prior & (rn & inner & Data) & Bound) & Snap) & Stack).
pose proof Data as(_ & _ & _ & _ & RM & _).
pose proof(runtime_msg_state_frame y z _ _ _ _ _ _ _ _ _ _ _ _ SF RM)as Rz.
destruct(rows_dispatch_call bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo inner Before After (dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first) (dispatch_snapshot_keep s bs pl rows n bo arr tx log builder msg fence first) s t _ ev rec Fetch M Fe Low Gap
ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as <- <-;
split;[exact(rows_frame_step y z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo inner Before After SF (ex_intro _ prior(conj(ex_intro _ rn Data)Bound)))|];
split;[exact(conj Rz(account_snapshot_frame s y z bs tx SF Snap))|
exact(startup_stack_data y z ev rec (f_equal (@memory_globals _) SF) Stack)]) Call)
as((next & (count & RowsNext) & LowNext) & (_ & Finish) & _).
split;[|exact Finish].
exists next;split;[exists count,inner;exact RowsNext|exact LowNext].
Qed.
End QdyK.

Module QbtQ.
Import QVW Qa9.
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
Import QaGB Qa5D Qvb Qbe3 QayE QaOk QaDS QaO6 QaDQ QE7 Qas QT Qcm Qaq QaE Qa4 QH6 QQ Qa6 Qan QJ Qrl QUO QN Qa7 Qaz Qbv Qae.
Import QWC Qbah.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem store_bundle_flow_with (h t:state 64 HostMemory.HostMemory) ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r (J:state 64 HostMemory.HostMemory->Prop):
let I:=fun x=>(store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion h x) /\J x in
(forall x y,operand_heap x y ->J x ->J y) ->
(forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52 ->
J x ->J y) ->
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->I t.
Proof.
intros I Operand Buffer M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(sstore_flow h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op ((Pre & Motion) & Aux);split;[|exact(Operand x y Op Aux)].
exact(motion_operand h x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre Motion).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as((Pre & Motion) & Aux).
destruct Pre as(RT & item & address & inner & (Place & Prefix) & Loc & High & Clear & Rows & Sep).
set(builder:=BuilderKeyBuffer buf).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(cache_slot_below_block x ws bs item (proj1 Prefix) Place)as(_ & Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split.
2:{ destruct Eff as[S|W];[|exact(Buffer x z G D B W Aux)].
refine(Operand x z (conj G(conj D(conj B _))) Aux).
intros a EndA;apply S;intro Bad;pose proof(stack_cells_high ev a Fr Bad);change(w2n a+8<=w2n heap_limit)in EndA;lia. }
destruct Eff as[S|W].
+ refine(motion_operand h x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj G(conj D(conj B _))) (conj RT _) Motion).
* intros a EndA;apply S;intro Bad;pose proof(stack_cells_high ev a Fr Bad);change(w2n a+8<=w2n heap_limit)in EndA;lia.
* exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+ destruct(readable_storage_buffer_records_keep x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix G D B (or_intror W))as(_ & _ & _ & _ & Post).
split;[|exact(motion_same_tail h x z ws item (proj1 Prefix)(proj1 Post)Motion)].
split.
* refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _ X RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
* exists item,address,inner;refine(conj (conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++ exact(evm_buffer_rows x z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner kb
K88 ltac:(lia) Before After G D B Early Rows).
++ exact(key_buffer_rows x z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner
(proj1 Order) Gap After G D B Block Rows).
Qed.
End QbtQ.

Module QdyL.
Import Qgk QaiA Qaw.
Import QbtQ Qre QpJ.
Import QVW Qa9.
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
Import QaGB Qa5D Qvb Qbe3 QayE QaOk QaDS QaO6 QaDQ QE7 Qas QT Qcm Qaq QaE Qa4 QH6 QQ Qa6 Qan QJ Qrl QUO QN Qa7 Qaz Qbv Qae.
Import QWC Qbah.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem history_floor_store_flow (h t:state 64 HostMemory.HostMemory) ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r address lo:
let J:=fun x:state 64 HostMemory.HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo /\Qgk.account_snapshot h x bs tx in
let I:=fun x=>(store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion h x) /\J x in
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->I t.
Proof.
intros J I M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(store_bundle_flow_with h t ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r J _ _
M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time).
- intros x y Op ((reg & (rn & items & Facts) & Bound) & Snap).
split.
2:{ pose proof Facts as(_ & _ & _ & _ & RM & _).
pose proof Op as(_ & D & B & W).
refine(account_snapshot_trans h x y bs tx Snap
(interval_accounts x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) RM (fun _ _ R=>R) D B _)).
intros p Min End _ Safe;exact(W p End). }
destruct(operand_rows x y bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo items
Before After Op (ex_intro _ reg(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Result) & Low).
exists next;split;[exists count,items;exact Result|exact Low].
- intros x y G D B W ((reg & (rn & items & Facts) & Bound) & Snap).
split.
2:{ pose proof Facts as(_ & _ & _ & _ & RM & _).

refine(account_snapshot_trans h x y bs tx Snap
(interval_accounts x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) RM (fun _ _ R=>R) D B _)).
intros p Min End _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe (proj1 Order) Gap);lia. }
assert(Post:floored_rows y bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items).
{ destruct W as[Early|Block].
- exact(evm_buffer_rows x y bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo items kb
K88 ltac:(lia) Before After G D B Early (ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))).
- exact(key_buffer_rows x y bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo items
(proj1 Order) Gap After G D B Block (ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))). }
destruct Post as(next & (count & Result) & Low).
exists next;split;[exists count,items;exact Result|exact Low].
Qed.
End QdyL.

Module Qb6o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qc1 QLQ QE7 Qas Qgh Qc5 QT Qaq QaE QQ Qa6 Qcqd Qrl QN Qaz Qbv.
Import QWC Qbah.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Lemma store_warm_bundle (c t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf msg fence first ev fl a b v ws kb X:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
store_bundle c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,cache_motion origin c ->cache_motion origin t).
Proof.
intros M Fr Ev Sk Car Links Order K88 Fit Before Gap After Run
(RT & item & address & inner & (Place & Prefix) & Gaps & Loc & High & Rows & Sep).
pose proof(proj1(cache_slot_below_block c ws bs item (proj1 Prefix) Place))as Low.
destruct(load_warm_rows c t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev fl a b v ws item kb first(n2w 0)address(w2n tx)inner
M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run)
as(_ & Next & Cache & Placed & _ & Keep & _).
split;[|intro origin;exact(motion_same_tail origin c t ws item (proj1 Prefix)(proj1 Cache))].
split;[exact(Keep X RT)|].
exists item,address,inner;exact(conj(conj Placed Cache)(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End Qb6o.

Module Qbq3.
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
Import QkM Qas QT Qqq QsY Qaq QkO QaE Qef QQ Qa6 Qab Qan QJ Qbdr Qrl QUO Qb6o QN Qa7 Qaz Qbv.
Import QWC Qbah.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem store_warm_site (h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:
let builder:=BuilderKeyBuffer buf in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,cache_motion origin x ->cache_motion origin z).
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
refine(store_warm_bundle e z bs pl rows n bo arr tx log buf msg fence first ev fl c d v ws kb X
Mx Fr Name (All site x Lex) (child_access_rows_frame x e fl ev c d eq_refl Car) L Order
Low Fit Before Gap After Run _).
exact(store_operand x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre).
Qed.
End Qbq3.

Module QdyM.
Import Qgk QaiA Qaw.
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
Import QkM Qqq QsY QkO Qef Qab Qan QJ Qbdr QUO Qb6o Qa7.

Import Qc1 QLQ QE7 Qas Qgh Qc5 QT Qaq QaE QQ Qa6 Qcqd Qrl QN Qaz Qbv.
Import QWC Qbah.
Import Qre Qbq3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem history_floor_warm_site (h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:
let builder:=BuilderKeyBuffer buf in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall address lo,
floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
floored_live z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\Qgk.account_snapshot x z bs tx.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
intros address lo Live.
destruct(floored_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)
as(prior & (rn & items & Facts) & Bound).
destruct(store_operand x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre)
as(_ & item & _ & _ & (Place & Current) & _).
pose proof(proj1(cache_slot_below_block e ws bs item (proj1 Current) Place))as Small.
destruct(load_warm_rows e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws item kb first(n2w 0)address lo items
Mx Fr Name (All site x Lex) (child_access_rows_frame x e fl ev c d eq_refl Car) L Order Current Small Place
Low Fit Before Gap After (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) Run)
as(Snap & (next & (count & Result) & Floor) & _).
split;[|exact(account_snapshot_trans x e z bs tx
(account_snapshot_frame x x e bs tx eq_refl(account_snapshot_start x bs tx)) Snap)].
exists next;split;[exists count,items;exact Result|exact Floor].
Qed.
End QdyM.

Module QdyN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QkM Qc1 QayE QaOk QaDS QaO6 QFl QT Qcm Qaq QaE QgO QH6 Qef QQ Qa6 Qan QhL Qac QaRT QaLt QcZm QN Qa7 Qaz Qbv Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem tracked_before_original {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
I h ->forall x site args ls,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
I (set_locals ls(dec_clock x)).
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After I Init x site args ls Lex Here.
assert(Move:forall u z,state_frame z=state_frame u ->I u ->I z).
{ intros u z E ((Ix & prior & address & lo & items & OK & Rows) & Q).
split.
- split;[exact(read_indexes_state_frame u z bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(rows_frame_step u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E Rows).
- exact(setter_mode_keep u z bs tx msg fence first origin (preserve_reservations_frame u z bs tx msg fence first E) Q). }
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(Whole:lexical_frame_calls opcode h I original_calls).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
pose proof(Move (state_frame u) u eq_refl Pre)as Ready.
apply(Move z (state_frame z) eq_refl).
unfold original_calls in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active Visit))Ev)as E.
destruct(prefix_effect h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Prefix En Run E (All q u Visit))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb origin u z
Low Fit Order Gap After G D B _ (proj1 Ready)(proj2 Ready)).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- apply bool_decide_spec in Warm;subst f.
exact(setter_warm_site h u z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin
q argv bdy ls0 rt v M Links Ev Fr Kb Low Fit Order All Cache Gap After Visit Call Ready En Run). }
exact(Move (state_frame x) (set_locals ls(dec_clock x))eq_refl
(proj1(sstore_before_original h x I site args (proj1 M)(Move h (state_frame h)eq_refl Init) Whole Lex Here))).
Qed.
End QdyN.

Module Qbxs.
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
Import QkM QhU Qapw Qabi QayE QaNr QakA QLQ QjU QY QT QU QaT Qaq QaE Qef QQ Qa6 Qai Qan QJ Qc9 Qac QbbQ Qkf QcZl QcZj QavD QdyN QcpG QaRT QaLt Qaa QN Qa7 QG Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem current_from_tracked input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys opcode h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_record_gaps bs tx msg cache ->
mapped h ->remaining_links h tx ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed h ws bs ->w2n kb+128<=w2n ws ->
w2n(block_key_address bs)+64<=w2n log ->
separated_setter_rows h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->
tracked_setter h bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) ->
lreach opcode h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
body=read_storage_body /\
has_word(set_locals ls(dec_clock x))(strlit "addr")target /\
remaining_links (set_locals ls(dec_clock x)) tx /\
readable_block (set_locals ls(dec_clock x)) bs target.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Gap Sep Init Lex Call En.
pose proof(rows_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd
M Links Ev Fr Kb K88 KB Order All Cache B Gap L Sep)as Clear.
destruct(current_cache_from_original input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt Gd D Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW
ltac:(intros u p ol ort v z Visit Enter Read;exact(Clear u original_phrase read_args ol Visit ltac:(split;reflexivity))) Lex Call En)
as(-> & Addr & Post & _).
split;[reflexivity|split;[exact Addr|split;[exact Post|]]].
destruct(sstore_current_site h x site args Lex Call)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
destruct(store_original_layout h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target original_phrase read_args op ol ort
M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> & Pc & C & K & Arg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Visit)Called Enter)as Hit.
assert(E:state_frame(set_locals ls(dec_clock x))=state_frame z)by(rewrite Resume;reflexivity).
apply(readable_block_frame z _ bs target E).
apply(setter_readable z bs pl rows n bo arr tx log builder msg fence first kb h target Gd).
exact(setter_original input ctxt s0 k lower sys (set_locals ol(dec_clock u)) z bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) target ws cache value
D Sys (Qaa.reached_trans _ _ _ _ _ _ At Hit) U P Work WS B L C Pc Loc Order K Arg
(tracked_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache (h,target,Gd)
M Links Ev Fr Kb K88 KB Order All Cache B Gap L Init u original_phrase read_args ol Visit Called)
(Clear u original_phrase read_args ol Visit Called) Read Cut).
Qed.
End Qbxs.

Module Qc0k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qaw QbgE Qa5R QbD7 Qa26 Qa4k QaH1 QU QDu QFq QpJ QaE QaQH QQ QbL QaH QaQ QN Qam Qar QxA Qad.
Import Qae QaBt Qqy Qb2.
Import ListNotations.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

 
Theorem selected_before_log {F}(s t:state 64 F)tx floor log kb address lo items hp outer registry count target ret:
mapped s ->selected_storage s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n log ->contained_word b len x ->
memory t x=memory s x.
Proof.
intros M (Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice)
Low Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & Floor & Each & _) & _).
pose proof(ready_segments_below s hp outer (table_address outer) 88 (proj1 Ro) (or_introl(conj eq_refl eq_refl)))as Top.
set(owns:=fun (d:word 64)n=>(d=log /\n=journal_bytes) \/ (88<=w2n d /\24<=n /\w2n d+n<=w2n log)).
assert(JSize:24<=journal_bytes)by(vm_compute;discriminate).
assert(Bounds:forall d n,owns d n ->88<=w2n d /\24<=n /\w2n d+n<=w2n hp).
{ intros d n [[-> ->]|(Min & Sz & End)];lia. }
assert(Log:owns log journal_bytes)by(left;auto).
assert(Group:forall r,truncate_row s hp r ->w2n log+journal_bytes<=w2n(table_address r) ->
reusable_instance_group s hp owns [r]).
{ intros r Tr Bound;split;[|intros q u [<-|[]][<-|[]];congruence].
intros q [<-|[]];split;[exact(proj1 Tr)|].
intros d n c k [[-> ->]|(Min & Sz & End)] Seg.
- exact(earlier_region_apart s hp r log journal_bytes Tr Bound _ _ c k (conj eq_refl eq_refl) Seg).
- exact(earlier_region_apart s hp r d n Tr ltac:(lia) _ _ c k (conj eq_refl eq_refl) Seg). }
destruct Choice as[Miss|(r & I & W & Pair)].
- assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
destruct(mixed_miss_group s t hp log outer target kb ret owns []
M H Base Al Fit J Cap Ro Q Table Addr (Group outer Ro Floor) ltac:(intros q []) Bounds Log K Miss Run)
as(stop & row & src & Pt & Aligned & Grow & Eq & _ & New & _ & _ & Gt & Unique & Keep & _).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x (or_intror(conj Min(conj Size End))) (or_introl End) Cell).
- destruct(Each r I)as(Tr & Earlier & Above & _).
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns [] M H Fit J Cap Tr Q Pair K
(Group r Tr Above) ltac:(intros q []) Bounds Log Run)
as(stop & row & Pt & Aligned & Grow & Eq & _ & _ & Gt & Keep & _).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x (or_intror(conj Min(conj Size End))) (or_introl End) Cell).
Qed.
End Qc0k.

Module QdyO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import Qaw QbgE Qa5R QbD7 Qa26 Qa4k QaH1 QY QU QDu QFq QpJ QZ QaE QaQH QQ QbL QajS Qc0k Qgk Qads QaH QaQ QN Qam Qar QxA Qad.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Theorem selected_account_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
88<=w2n bs ->w2n bs+80<=w2n log ->
Qgk.account_snapshot s t bs tx.
Proof.
intros RX Away M Rows State Addr K Table Query Run Min Before.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _).
pose proof State as(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice).
pose proof Lay as(_ & _ & _ & BT & _ & _ & _ & _ & _ & _ & Bl & _ & _ & Group0 & ND & _).
destruct(selected_before_log s t tx floor log kb address lo items hp outer registry count target ret
M State ltac:(lia) Addr K Table Query Run)as(endhp & _ & _ & _ & Slab).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(sparse_account_snapshot s t bs tx top old Dom Byte Bl _ _).
- intros i J;unfold gas_cell;apply(Slab bs 80);try lia.
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt log);lia);lia.
- intros peer InOld.
assert(InA:List.In peer((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;now left).
split;[exact(proj1(proj1 Group0 peer InA))|].
intros b0 size a Seg Cell.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(reserved_before_write s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr & Bounds).
set(owns:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r & I & W & Pair)].
+ destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:mixed_query s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(mixed_miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peers).
refine(Peers peer b0 size a _ Seg Cell).
apply List.in_or_app;right;apply remove_spec;split;[exact InA|].
destruct(tx_outer_row s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(txRow & InTx & CellTx & _).
rewrite (proj2 Slot) in CellTx;injection CellTx as Eq.
rewrite Eq;unfold active in ND;rewrite <-List.app_assoc in ND.
exact(distinct_parts old (fresh++warm) peer txRow ND InOld (List.in_or_app _ _ _(or_introl InTx))).
+ destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=remove_address r items).
assert(Group:reusable_instance_group s hp owns(r::(rest++active))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(remove_spec _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->table_address r<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns (rest++active) M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & Peers).
exact(Peers peer b0 size a (List.in_or_app _ _ _(or_intror InA)) Seg Cell).
Qed.
End QdyO.

Module QdyP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qaw QbgE Qa5R QbD7 Qa26 Qa4k QaH1 QU QDu QFq QpJ QaE QaQH QQ QbL QaH QaQ QN Qam Qar QxA Qad.
Import panProps.
Import Qik Qcx QhU QmB QE7 Qah QY QbYn Qc0k Qae.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Theorem selected_receipt_cache {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X ws item:
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
88<=w2n log ->w2n bs<=w2n log ->
live_cache s ws item ->cache_placed s ws bs ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
(forall b len,instance_segments item b len ->w2n log<w2n b+len ->X b len) ->
live_cache t ws item /\cache_placed t ws bs.
Proof.
intros RX Away M Rows State Addr K Table Query Run Low Before Live Place Gap High.
destruct(selected_before_log s t tx floor log kb address lo items hp outer registry count target ret
M State Low Addr K Table Query Run)as(stop & Pt & Al & Grow & Earlier).
pose proof(selected_packet_words s t bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X
RX Away M Rows State Addr K Table Query Run)as Keep.
destruct(cache_slot_below_block s ws bs item Live Place)as(Min & End).
destruct Live as(h & H & _ & _ & Base & R).
pose proof State as(_ & _ & _ & (_ & _ & _ & _ & Hp & _) & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- exists stop;refine(conj Pt(conj Al(conj(proj2 Grow)(conj Base _)))).
refine(cache_regions_frame s t hp stop ws item R (proj1 Grow) _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (storage_selection_and_write,s) (proj1 M) eq_refl _ _ Run).
+ intros b len x Part Cell.
destruct(cache_regions_fit s hp ws item Base R b len Part)as(Lb & Size & _).
destruct(N.lt_ge_cases (w2n log)(w2n b+len))as[Large|Small].
* destruct Part as[(-> & ->)|Seg];[lia|].
refine(Keep b len x (High b len Seg Large) _ Cell).
destruct(Gap b len Seg);[right|left];assumption.
* exact(Earlier b len x Lb Size Small Cell).
- destruct Place as(l & u & Lo & P).
pose proof R as(_ & (_ & Slot) & _ & Room & _).
pose proof P as(tab & b & i & v & c & S & Bound & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Lo|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
intros x Lx Ux.
apply(Earlier ws (w2n bs-w2n ws) x Min ltac:(lia) ltac:(lia));unfold contained_word;lia.
Qed.
End QdyP.

Module QdyQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaH QcTY Qa5R QcTZ QcT0 QaH1 QU QpJ QoW QaE QQ QaQ Qar QxA.
Open Scope N_scope.


Theorem receipt_selected_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X:
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
mapped s ->selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/mixed_query s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
runtime_tables_owning t bs tx msg fence first X /\exists next,floored_rows t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next /\
(forall q,List.In q next ->apart_from X q).
Proof.
intros RX Sep M State Before L After Older Buf Hp Addr K Table Query Run RM Rows.
destruct(mixed_selected_reservations s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM
M Rows State Before L After Older Addr K Table Query Run)as(next & (Ext & RT & Saved) & Old & New).
pose proof(mixed_selected_owners s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(mixed_sstore_history s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
RX State L After Older Buf Hp Addr K Table Query Run)as(last & sources & C & Cap & Dir & Targets & Low & Change).
split;[exact RT|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Cover & _).
assert(Kept:forall p,registered_storage_table registry p ->exists q,List.In q next /\table_address q=p).
{ intros p R;destruct(Cover p R)as(r & I & <-);exact(Old r I). }
destruct Change as[(_ & ->)|(Two & fresh & A & _ & ->)];[exact Kept|].
intros p (src & [<-|I] & Id & Width).
- rewrite <-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End QdyQ.

Module Qb6p.
Import QE7 QdyO Qgk.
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
Import Qcx Qjw Qbs5 QhU Qa5R Qvb Qc1 QaJ4 QFl QY QU QpJ QaE QQ Qag QbL QdyP QdyQ QbNy QaH QaQ Qam Qar QayY QxA QaJ Qad Qbe QaS Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

 
Theorem receipt_lookup_rows_at {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item (lo:N):
(forall h,heap_ptr_at s h ->lo<=w2n h) ->mapped s ->floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning s bs tx msg fence first X ->
(forall q,List.In q items ->apart_from X q) ->
w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
live_cache s ws item ->cache_placed s ws bs ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
(forall b len,instance_segments item b len ->w2n log<w2n b+len ->X b len) ->
Qgk.account_snapshot s t bs tx /\live_cache t ws item /\cache_placed t ws bs /\
runtime_tables_owning t bs tx msg fence first X /\
exists next,floored_rows t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next /\
(forall q,List.In q next ->apart_from X q).
Proof.
intros Lower M R0 B A Addr Key Table Pos Run RX Away Ord Buf RM Live0 Place Gap High.
pose proof(storage_buffer_rows s bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia) R0)as R.
destruct(receipt_selection s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
pose proof(preserve_reservations_frame s en bs tx msg fence first Entry X RX)as RE.
assert(RF:runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first).
{ exact(preserve_reservations_frame t fin bs tx msg fence first (eq_sym Exit) _ RM). }
assert(HighLog:lo<=w2n hp).
{ pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & H & _) & _).
apply Lower;unfold heap_ptr_at;rewrite <-(f_equal (@globals 64 _) Entry:globals en=globals s);exact H. }
assert(Query:eval en storage_selection_guard=Some(ValWord(n2w 1)) ->
w2n target<=w2n log \/mixed_query en hp outer target).
{ intro Miss.
destruct Selected as(_ & _ & _ & Live & _).
pose proof Live as(_ & Slot & _ & _ & H & _ & _ & _ & (Ro & _) & _).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(created_outer_query en bs tx msg fence first hp outer target
(created_key_keep s en bs tx msg fence first target
(preserve_reservations_frame s en bs tx msg fence first Entry) Created) (proj2 Slot) H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(preserve_reservations_frame s en bs tx msg fence first Entry X RX)
as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _).
set(active:=(old++fresh)++warm)in *.
assert(Width:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell en tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique en hp top outer q (proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
}
split.
{ destruct(cache_slot_below_block s ws bs item Live0 Place)as(Low & Fit).
refine(account_snapshot_frame s fin t bs tx Exit _).
refine(account_snapshot_trans s en fin bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _).
exact(selected_account_snapshot en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X
RE Away Me Re Selected Ad K T Query Update ltac:(lia) B). }
destruct(selected_receipt_cache en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X ws item
RE Away Me Re Selected Ad K T Query Update ltac:(lia) ltac:(lia)
(live_cache_same s en ws item Live0 (f_equal(@memory_globals _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))
(cache_placed_eq s en ws bs Entry Place) Gap High)as(Curr & Placed).
split;[exact(live_cache_same fin t ws item Curr (f_equal(@memory_globals _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(cache_placed_eq fin t ws bs Exit Placed)|].
destruct(receipt_selected_rows en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X
RE Away Me Selected B ltac:(lia) A Ord Buf HighLog Ad K T Query Update RF Re)as(Own & next & Rows & Sep).
split;[exact(preserve_reservations_frame fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Sep].
refine(rows_frame_step fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B A Exit _).
apply(storage_buffer_rows fin bs pl rows n bo arr tx prior log kb (n2w 0)address builder msg fence first lo next);[|exact Rows].
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End Qb6p.

Module QcFi.
Import QaYb Qgk.
Import Qcf Qad.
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
Import Qcx Qjw QhU Qa4v Qa9M Qvb QOU Qalp Qc1 QaL4 QFl QaMF Qas QT QU Qsj Qap QpJ Qyb QaT Qak QaE QQ QcP Qtl Qp3 QTk Qab Qai QJ Qc9 QhL Qag QYd Qb6p QpP Qhf Qpa Qaa QaH QaQ QN Qam Qar QG QaJ Qdp Qae.
Import QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem set_storage_rows_at input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item (lo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->witness_cache_after_workspaces start ws ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall h,heap_ptr_at s h ->lo<=w2n h) ->
floored_rows s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
(forall p,gas_cell s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
(forall b len,instance_segments item b len ->w2n log<w2n b+len ->X b len) ->
Qgk.account_snapshot s t bs tx /\live_cache t ws item /\cache_placed t ws bs /\
runtime_tables_owning t bs tx msg fence first X /\
exists next,floored_rows t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next /\
(forall q,List.In q next ->apart_from X q).
Proof.
intros D start Sys FromSys Work U P Lower Rows RT Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr & (rn & Count & Cap & Dir & Hist & Tables & _) & _).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply Links;rewrite <-Id;exact Slot. }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(rt_same s account _ _ _ _ _ _ _ _ _ _ _ _ Tables (f_equal (@memory 64 _) Entry)
(f_equal (@globals 64 _) Entry)(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry))as Ta.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>floored_rows x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items).
pose proof(rows_frame_step s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Entry Rows)as Rc.
destruct(placed_frame_eq s account ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(Place & Prefix).
assert(Mode:account_key_phase true account tx target /\account_block_key account bs target \/
table_resident_key_at account tx 8 20 target /\table_resident_key_at account bs 72 20 target).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- right;exact(created_key_reads account bs tx msg fence first target
(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)
(read_indexes_state_frame s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block)). }
destruct(dispatch_optional_cache input ctxt s0 k sys account after v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys (Qaa.reached_trans _ _ _ _ _ _ FromSys At) U P Read ltac:(lia) Work Sponge target Mode Arg Prefix Place)as(Placed & New).
pose proof(proj2(read_optional_snapshot input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge Ta target Mode Arg))as Sacc.
assert(Both:R after /\packet_reservations account after bs tx msg fence first (fun _ _=>True) /\
(created_key en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)as Ca.
destruct(created_key_reads account bs tx msg fence first target Ca
(read_indexes_state_frame s account bs tx Entry Ix))as(Kp & Kb).
pose proof(resident_packet (fun _ _=>True) input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target Kp Kb Arg Ta)as Pass.
split.
{ exact(resident_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items
D (Qaa.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge B L target Kp Kb Arg Rc). }
split;[exact Pass|left].
apply(created_key_keep after en bs tx msg fence first target
(preserve_reservations_frame after en bs tx msg fence first Frame)).
exact(created_key_keep account after bs tx msg fence first target (fun Y R=>proj1(Pass Y R)) Ca).
- split.
{ exact(optional_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items
D (Qaa.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge B L target
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Rc). }
split;[|right;exact Pos].
exact(optional_packet (fun _ _=>True) input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Ta). }
destruct Both as(Ra & Pass & Pos).
destruct(Pass X (preserve_reservations_frame s account _ _ _ _ _ Entry X RT))as(RaX & Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn2 & _ & _ & (hp & outer & members & _ & _ & Id & (Ts2 & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(rows_frame_step after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Frame Ra)as Re.
assert(EnFloor:forall h,heap_ptr_at en h ->lo<=w2n h).
{ intros h Ptr.
destruct Ta as(hp & _ & _ & _ & H & _ & Lim & _).
assert(Bound:lo<=w2n hp).
{ apply Lower;unfold heap_ptr_at;rewrite <-(f_equal (@globals 64 _) Entry:globals account=globals s);exact H. }
destruct(returning_marked_heap_floor (function_body guestFn_get_account_optional) account after lo v (proj1(path_mapped _ _ _ _ M At))
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
(ex_intro _ hp(conj H(conj Bound Lim))) Read)as(top & Pt & Enough & _).
unfold heap_ptr_at in Ptr;rewrite (f_equal (@globals 64 _) Frame:globals en=globals after) in Ptr.
rewrite Ptr in Pt;now injection Pt as <-. }
destruct(receipt_lookup_rows_at en fin bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item
lo EnFloor Me Re B L Ad K Ox Pos Tail (preserve_reservations_frame after en _ _ _ _ _ Frame X RaX)
Away Ord Buf (preserve_reservations_frame t fin _ _ _ _ _ (eq_sym Exit) _ RM)
(live_cache_same after en ws item (proj1 New) (f_equal(@memory_globals _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))
(cache_placed_eq after en ws bs Frame Placed) Disjoint Track)as(Slookup & Live & Pl & Own & next & Result & Gap).
split.
{ refine(account_snapshot_frame s fin t bs tx Exit _).
refine(account_snapshot_trans s account fin bs tx
(account_snapshot_frame s s account bs tx Entry(account_snapshot_start s bs tx)) _).
exact(account_snapshot_trans account en fin bs tx (account_snapshot_frame account after en bs tx Frame Sacc) Slookup). }
split;[exact(live_cache_same fin t ws item Live (f_equal(@memory_globals _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(cache_placed_eq fin t ws bs Exit Pl)|].
split;[exact(preserve_reservations_frame fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Gap].
exact(rows_frame_step fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B L Exit Result).
Qed.

Theorem set_storage_rows input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->witness_cache_after_workspaces start ws ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
floored_rows s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
(forall p,gas_cell s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
(forall b len,instance_segments item b len ->w2n log<w2n b+len ->X b len) ->
live_cache t ws item /\cache_placed t ws bs /\
runtime_tables_owning t bs tx msg fence first X /\
exists next,floored_rows t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)next /\
(forall q,List.In q next ->apart_from X q).
Proof.
intros D start Sys FromSys Work U P Rows RT.
intros Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
refine(proj2(set_storage_rows_at input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item
(w2n tx) D Sys FromSys Work U P _ Rows RT Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track)).
intros h H.
destruct RT as(top & _ & _ & _ & Pt & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H,Pt;rewrite Pt in H;injection H as <-;lia.
Qed.
End QcFi.

Module QaJF.
Import Qgk QaiA Qaw.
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
Import QkF Qcx Qjw Qc1 Qim Qas QT QU Qap QaT QaE Qtl Qp3 Qai QJ Qc9 QhL QcFi Qrl QaH QaQ QG Qdp Qae.
Import QY QaLt.
Import QWC Qbah.
Import QN QbRC QbzO Qre QpJ QoW Qar QbL Qv6.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qad.
Local Opaque guestAst.

 
Lemma history_bundle_subset {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first (w2n tx) L ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
exists keep,floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo keep /\
forall q,List.In q keep ->List.In q L.
Proof.
intros (prior & (rn & A) & _) (other & Live & Floor).
destruct(intersect_storage s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other
(ex_intro _ rn(ex_intro _ L A)) Live)as(small & Meet & Spec).
destruct Meet as(m & all & Key & Cap & Dir & Hist & RM & OH & _).
destruct A as(_ & _ & _ & _ & _ & _ & Ext & Cv).
destruct(registered_sublist small L)as(keep & I).
exists keep;split.
- exists small;split;[exists m|intros p Reg;exact(Floor p(proj2(proj1(Spec p)Reg)))].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
+ intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each & Pair) & Ne).
assert(Sub:forall q,List.In q(keep++(old++fresh)++warm) ->List.In q(L++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
* intros q Hit;exact(Each q(Sub q Hit)).
* intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
* intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
+ intros p Reg;destruct(Cv _ (proj1(proj1(Spec p)Reg)))as(q & Hit & Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
- intros q Hit;exact(proj1(proj1(I q)Hit)).
Qed.

Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem history_set_storage_bundle input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws address (lo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->witness_cache_after_workspaces start ws ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall p,gas_cell s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall h,heap_ptr_at s h ->lo<=w2n h) ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo ->
floored_live t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo /\Qgk.account_snapshot s t bs tx.
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM Lower
(RT & item & addr & inner & Cache & Gaps & Disjoint & High & Rows & Away) Prior.
assert(addr=address).
{ pose proof Rows as(_ & (_ & _ & _ & (hp & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _) & _).
pose proof Prior as(_ & (_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/cache_regions ws item b len).
assert(RX:runtime_tables_owning s bs tx msg fence first Full).
{ refine(runtime_subset s bs tx msg fence first Full _ (join_reservations s bs tx msg fence first _ _ RT
(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)) _).
intros b len [Pkt|Part];[now left|right;now right]. }

destruct(history_bundle_subset s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)
as(keep & Start & Sub).
destruct(set_storage_rows_at input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address keep target kb ret Full sys ws item lo
D Sys FromSys Work U P Lower Start RX (fun q Hit=>Away q(Sub q Hit)) Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint
(fun b len Seg _=>or_intror(or_intror Seg)))as(Snap & _ & _ & _ & next & (reg & (count & Result) & Floor) & _).
split;[|exact Snap];exists reg;split;[exists count,next;exact Result|exact Floor].
Qed.
End QaJF.

Module Qbos.
Import Qgk QaiA Qaw.
Import QaJF Qre.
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
Import Qalp Qabi Qc1 QakA QLQ QE7 Qas QT QU QpJ QaT QaE Qa6 Qai QJ Qc9 QWC Qkf QbYV QnH Qcfx Qrl QUO QN Qam Qar QG Qaz Qbv Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem store_read_motion_floor body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_key_order bs tx ->readable_block c bs addr ->has_word c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=function_body guestFn_get_storage_original \/
(body=read_storage_body /\w2n(block_key_address bs)+64<=w2n log /\remaining_links c tx /\
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
store_bundle c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall address lo,
floored_live c bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo ->
floored_live t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo /\Qgk.account_snapshot c t bs tx) /\
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
set(builder:=BuilderKeyBuffer buf).
enough(Read: (forall lo item address inner,
placed_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_record_gaps bs tx msg item ->
floored_rows c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(forall r,List.In r inner ->apart_from(instance_segments item)r) ->
Qgk.account_snapshot c t bs tx /\preserves_reservations c t bs tx msg fence first /\
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner /\
exists post,placed_prefix t ws post kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg post /\forall hp,heap_ptr_at c hp ->cache_separation_step hp item post)).
{ split.
{ intros address lo Prior.
destruct Init as(_ & item & active & inner & Cache & Gaps & Loc & High & Rows & Sep).
assert(active=address).
{ pose proof Rows as(_ & (_ & _ & _ & (hp & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _) & _).
pose proof Prior as(_ & (_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst active.
destruct(history_bundle_subset c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)
as(keep & Start & Sub).
assert(Clear:forall r,List.In r keep ->apart_from(instance_segments item)r).
{ intros q I b len u size Seg;exact(Sep q (Sub q I) b len u size (or_intror(or_intror Seg))). }
destruct(Read lo item address keep Cache Gaps Start Loc Clear)as(Snap & _ & (reg & (count & Result) & Floor) & _).
split;[|exact Snap];exists reg;split;[exists count,keep;exact Result|exact Floor]. }
pose proof(fun i a l p g r j o=>proj2(Read (w2n tx) i a l p g r j o))as Only;clear Read;rename Only into Read.
split.
- exact(store_bundle_read c t bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia) L Init Read).
- destruct Init as(_ & item & address & inner & Cache & Gaps & Loc & High & Rows & Sep).
assert(Clear:forall r,List.In r inner ->apart_from(instance_segments item)r).
{ intros q I b len u size Seg;exact(Sep q I b len u size (or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(_ & _ & it & Pc & _ & Grow).
exact(cache_motion_witness c t ws item it (proj1(proj2 Cache))(proj1(proj2 Pc))Grow). }
- intros lo item address inner (Place & Prefix) Loc Rows Log Sep.
pose proof(cache_slot_below_block c ws bs item (proj1 Prefix) Place)as(_ & Bound).
destruct Choice as[->|(-> & Gap & Links & Sk)].
+ exact(storage_read_rows (function_body guestFn_get_storage_original) input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner
D (or_introl eq_refl) Sys At U P Work ltac:(lia) B L Prefix Place Loc Order Key Addr K88 ltac:(lia) Rows Log Sep Run Cut).
+ exact(storage_get_rows input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner
D Sys At U P Work ltac:(lia) B L Prefix Place Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut).
Qed.

Theorem store_read_motion_bundle body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_key_order bs tx ->readable_block c bs addr ->has_word c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=function_body guestFn_get_storage_original \/
(body=read_storage_body /\w2n(block_key_address bs)+64<=w2n log /\remaining_links c tx /\
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
store_bundle c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
exact(proj2(store_read_motion_floor body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)).
Qed.
End Qbos.

Module Qbxt.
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
Import Qik Q1I Qvb QaAh QFl Qas QT Qah QU QaT Qaq QaE Qa4 Qa3l QQ QbO QaN Qct QJ Qac Qag Qrl Qlp QmC Qqy QN QEg QaF.
Import QWC QkM Qbah.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem store_bundle_return (s t:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
let I:=fun x=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X /\cache_motion s x in
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall h y r,reached frame_dispatch_call s (function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->finish_or_error r ->
(forall ret,r=Some(panSem.Return ret) ->state_frame t=state_frame y) ->
I y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Ws Body Call.
set(en_d:=dispatch_entry s(n2w 85)).
pose proof(reached_dispatch_entry frame_dispatch_call s s t _(proj1 M)(reached_root _ _) Fetch Call)as Dispatch.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t _ k (proj1 M) Fetch Call W)as(z & j & J & Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\finish_or_error r).
{ destruct Result as[(rv & Run & _)|(exn & h & Run & _)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r & Run & Ok).
assert(Found:exists y,state_frame z=state_frame y /\I y /\startup_stack y ev rec).
{ assert(Hop:has_word en_d(strlit "op")(n2w 85)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen frame_dispatch_call s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv & R & -> & _)|(exn & hd & R & _)].
+ exact Fin.
+ fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(handler_exception_gen frame_dispatch_call s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl (fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y & SF & ((RT & item & address & inner & (Place & Prefix) & Loc & High & Clear & Rows & Sep) & Motion) & Stack).
set(Q:=fun x:S=>memaddrs x=memaddrs y /\be x=be y /\
(forall name,List.In name catalog_opcode_keys ->FLOOKUP(globals x)name=FLOOKUP(globals y)name) /\
(forall a,w2n a+8<=scratchStart ->memory x a=memory y a)).
assert(Keep:forall u v,dispatch_return_frame u v ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) ->Q u ->Q v).
{ intros u v Frame Write (Dom & Byte & Keys & Words).
assert(Data:memaddrs v=memaddrs u /\be v=be u /\
(forall name,List.In name catalog_opcode_keys ->FLOOKUP(globals v)name=FLOOKUP(globals u)name)).
{ destruct Frame as[E|(_ & D & B & K & _)];[|exact(conj D(conj B K))].
split;[exact(f_equal (@memaddrs 64 _) E)|split;[exact(f_equal (@be 64 _) E)|]].
intros;now rewrite(f_equal (@globals 64 _) E:globals v=globals u). }
destruct Data as(D & B & K).
split;[now rewrite D|split;[now rewrite B|split]].
- intros name A;now rewrite K,Keys by exact A.
- intros a H;now rewrite Write,Words by exact H. }
destruct(rows_dispatch_call bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner Before After Q Keep s t _ ev rec Fetch M Fe Low Gap
ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as <- <-;
split;[exact(rows_frame_step y z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner Before After SF Rows)|];
split;[refine(Keep y z (or_introl SF) _ _);[intros;now rewrite(f_equal (@memory 64 _) SF:memory z=memory y)|unfold Q;repeat split;intros;reflexivity]|
exact(startup_stack_data y z ev rec (f_equal (@memory_globals _) SF) Stack)]) Call)
as(Next & (Dm & Byte & Keys & Words) & _).
assert(PC:cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first y t _ _ Dm Byte Words Prefix).
+ intros name A;apply Keys;apply in_or_app;now left.
+ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 M) eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)).
}
split;[|exact(motion_same_tail s y t ws item (proj1 Prefix)(proj1 PC)Motion)].
split;[exact(runtime_tables_heap_frame y t bs tx msg fence first X RT Dm Byte Keys Words)|].
exists item,address,inner;refine(conj (conj _ PC)(conj Loc(conj High(conj Clear(conj Next Sep))))).
- apply(cache_placed_slab y t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
Qed.
End Qbxt.

Module QdyR.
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
Import QT Qax QaL QlH Qan QkA Qa7 Qb34.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Definition no_setter:=excludes_site (fun _=>false)(fun f=>negb(bool_decide(f=strlit "set_storage"))).
Lemma setter_not_absent {F} p(s:state 64 F) q u args:
lreach p s q u ->calls_here q(strlit "set_storage")args ->no_setter p=true ->False.
Proof.
intros Lex Here Absent.
assert(B:no_setter q=true).
{ clear Here;induction Lex as[|a b c d L IH Step];[exact Absent|].
destruct Step;unfold no_setter in *;cbn[excludes_site]in IH;
try apply andb_true_iff in IH as[_ IH];try apply andb_true_iff in IH as[U V];
try exact IH;try assumption;destruct(negb _);assumption. }
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
unfold no_setter in B;cbn[excludes_site]in B;repeat match type of B with context[match ?o with _=>_ end]=>destruct o end;discriminate B.
Qed.

Fixpoint setter_tail(p:prog 64):option(prog 64):=
if storage_call_mark p then Some p else match p with
|Dec _ _ _ b=>setter_tail b
|DecCall _ _ f _ b=>if bool_decide(f=strlit "set_storage")then None else setter_tail b
|Seq a b=>if no_setter a then setter_tail b else None
|_=>None end.

Lemma setter_suffix {F} p:forall(s x:state 64 F) q args,setter_tail p=Some storage_call_tail ->
lreach p s q x ->calls_here q(strlit "set_storage")args ->
caller_path storage_call_mark storage_call_tail x p s /\
q=panLang.Call(Some(None,None))(strlit "set_storage")storage_actual_args.
Proof.
assert(Base:forall a(s x:state 64 F)q args,a=storage_call_tail ->
lreach a s q x ->calls_here q(strlit "set_storage")args ->
caller_path storage_call_mark storage_call_tail x a s /\
q=panLang.Call(Some(None,None))(strlit "set_storage")storage_actual_args).
{ intros a s x q args -> Lex Here.
destruct(lreach_seq_inv _ _ _ _ _ Lex)as[[-> _]|[L|(u & _ & L)]];[contradiction| |].
- destruct(lreach_call_inv _ _ _ _ _ _ L)as[[-> ->]|(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Bad & _)];[split;[constructor|];reflexivity|discriminate Bad].
- exfalso;exact(setter_not_absent _ _ _ _ _ L Here eq_refl). }
induction p;intros st sx prog0 actual Check Lex Here;cbn[setter_tail]in Check;
try discriminate Check.
all: try (destruct(storage_call_mark _)eqn:Mark in Check;
[apply (f_equal (fun o=>match o with Some v=>v|None=>storage_call_tail end)) in Check;cbn in Check;rename Check into E;exact(Base _ _ _ _ _ E Lex Here)|]).
all: try discriminate Check.
- destruct(lreach_dec_inv _ _ _ _ _ _ _ Lex)as[[-> _]|(v & E & Sh & L)];[contradiction|].
destruct(IHp _ _ _ _ Check L Here)as(Path & Eq).
split;[eapply after_dec; eassumption || reflexivity|exact Eq].
- destruct(no_setter p1)eqn:No in Check;[|discriminate Check].
destruct(lreach_seq_inv _ _ _ _ _ Lex)as[[-> _]|[L|(u & A & L)]];[contradiction|exfalso;exact(setter_not_absent _ _ _ _ _ L Here No)|].
destruct(IHp2 _ _ _ _ Check L Here)as(Path & Eq).
split;[eapply after_seq; eassumption|exact Eq].
- destruct(bool_decide _)eqn:No in Check;[discriminate Check|].
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Lex)as[[-> _]|(b & ls & rt & v & u & E & Run & Sh & Rt & L)].
+ destruct Here as[Eq _];rewrite Eq in No;discriminate No.
+ destruct(IHp _ _ _ _ Check L Here)as(Path & Eq).
split;[eapply after_bind; eassumption || reflexivity|exact Eq].
Qed.

Lemma sstore_tail_check:setter_tail(function_body guestFn_op_sstore)=Some storage_call_tail.
Proof. vm_compute;reflexivity. Qed.
End QdyR.

Module QdyS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q5T QSP QG1 QXZ QiX QcB QaO Qai Qbb Qbv Qaf QG Qav.
Import QoP Qms Qaj0 Qdr QfV QZ.
Import Qb4 QfE QaE Qazv Qayy Qdi QaJ Qbw QaS QaG.
Import Qaze Qbj QawT QaX Qar.
Import Qyg Qcr Qe3 Qn8 Qah.
Import Qfl QbI.
Import Qfx.
Import Qat4 Qax5 Qhr Qab.
Import QaIz Qar5 Qau Qaj QY.
Import QtO Qbx Qa1.
Import QLE QNK QaGo Qbl Qag QbQ QfB.
Import Qwb Qhy Qb7 QaY Qaa QlX.
Import Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk QaPK.
Import SourceSemantics.
Import Qcc.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k ws_member)(functions guestAst)&&keeps_key k ws_member after_block_read)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Import Qak.
Local Opaque guestAst guest_table.
Import QAZ QtD Qrt Qhw Qb2 QaH.
End QdyS.

Module QdyT.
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
Import QT QN Qad Qae QbT QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaCW QaW Qa1.
Import list.
Import QaN2 QJ Qah Qij Qax Qju Qcd Qcv Qm8 QcC QaP QbR Qc2 Qan Qao ProtectedGlobal QbK QaL Qau.
Import extra.
Import Parameters.
Import QhX Qis Qkt QbW Qay QpY Qbc QG Qa1 Qk2 Qao.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QAK.
Import QMy.
Import Q09 Qmo.
Import QU Qaf Q8l Qb29 Qbx Qaa Qac.
Import QY Qb34 QaD Qat.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
End QdyT.

Module Qbai.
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
Import QT QN Qad Qae QbT QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaCW QaW Qa1.
Import list.
Import QaN2 QJ Qah Qij Qax Qju Qcd Qcv Qm8 QcC QaP QbR Qc2 Qan Qao ProtectedGlobal QbK QaL Qau.
Import extra.
Import Parameters.
Import QhX Qis Qkt QbW Qay QpY Qbc QG Qa1 Qk2 Qao.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QAK.
Import QMy.
Import Q09 Qmo.
Import QU Qaf Q8l Qb29 Qbx Qaa Qac.
Import QY Qb34 QaD Qat.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Import QdyT QaU Qjr QfB Qta.
Local Opaque guestAst.




Definition sstore_epilogue:=Seq(discard "pc_add"[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))):prog 64.
End Qbai.

Module QdyU.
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
Import Qajr QagT Qbw Qa2 Qbj QaX Qar QaH Qbh Qeh Qbx QaD Qae QT QU QQ QN Qga Q7l Qac QaJ Qan QaS QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qanh QVt Qvq Qdj Qg9.
Import Qat6 Qaj6 QaeD.
Import QUH QOl QuV.
Import QqW Qq5 Qa7 QgO QarH.
Import Permutation.
Import QarI QakT Qdt QdA.
Import Qac8 Qal0 Qeh QcF.
Import lemmas.
Import Qeb QZt Qpd Qdt Qcg.
Import Qhr Qfx QaE Qagz Qb4 QY QaG.

Import QwR.
Import QAY Qb2 QYP Qj4 QkQ.
Import QoW Qoy QlT Q0p QRF Qjz QwG Q14.
Import QakU Qhw Qd4 QAU Qg4 Qab.
Import QsM Qjm.
Import QA8 QyX QaOb.
Import QbQ QaA QxA.
Import QaGs QayY.

Import QaOc.
Import Qau8 Q8l Q09 QMy Qcf QbR QcC Qax QgR QaP QG.
Import QtD QaGu.
Import Qrt Qke QfE Qah.
Import QAZ Qyc QtO Qau.
Import QaFs QdyS Qwb Qhy Qb7 QfB QpH Qh4 Qbb QaY QlX Qdu Qbx QxM Qiq QaPK Qcc.
Import SourceSemantics.
Import Qou QbG Qai Qap Qak Qa1 QcG.
Local Opaque guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import QaQ Qav.
Import Qbai Qaj QaC QaI Qfn Qta.
Lemma sstore_epilogue_words {F}(s t:state 64 F)frame ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord frame) ->
evaluate(sstore_epilogue,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,a<>frame ->memory t a=memory s a.
Proof.
intros C Ev Run;destruct(literal_call_then_return _ _ _ _ _ _ s t ret C(proj2 jumpdest_lookups)Run)as(rv & u & Pc & Finish).
pose proof(direct_return_frame _ _ _ _ Finish)as Frame.
lazymatch type of Pc with evaluate(_,?x)=_=>set(en:=x)in * end.
change(FLOOKUP(globals en)(strlit "ev")=Some(ValWord frame))in Ev.
unfold function_body in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(return_after_store _ _ _ _ _ _ Pc)as(v & Write & Return).
destruct(stored_value _ _ _ _ Write)as(value & V);destruct(addition_inputs _ _ _ _ V)as(x & y & _ & _ & ->).
destruct(stored_word _ _ _ _ _ _(gas_address_eval en _ frame 0 Ev)V Write)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Write)as(_ & G).
pose proof(direct_return_frame _ _ _ _ Return)as Exit.
assert(E:state_frame t=state_frame v)by exact(eq_trans Frame Exit).
split;[change(globals(state_frame t)=globals en);rewrite E;exact G|].
intros a Ne;change(memory(state_frame t)a=memory en a);rewrite E;apply Keep;rewrite(proj1 WORD_ADD_0);congruence.
Qed.
End QdyU.

Module Qbxu.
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
Import Qjr QT QaI Qaj QaK Qa4 Qta QeT Qaf Qan QJ Qg2 Qac QdyR QfB Qbh QaH QN Qa7 QdyU Qb34 Qbai Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma setter_epilogue {F}(h x z y:state 64 F)site args body ls rt v r:
code h=guest_table ->evaluate(opcode,h)=(r,y) ->finish_or_error r ->
lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
exists ret u fin,r=Some(panSem.Return ret) /\state_frame u=state_frame z /\
code u=guest_table /\evaluate(sstore_epilogue,u)=(Some(panSem.Return ret),fin) /\
state_frame y=state_frame fin.
Proof.
intros C Run Good Lex Here En Writer.
destruct(setter_suffix _ _ _ _ _ sstore_tail_check Lex Here)as(Path & Eq).
subst site;destruct Here as(_ & <-).
pose proof(path_code _ _ C _ _ (lreach_reached _ _ _ _ Lex))as Cx.
destruct(evaluate(storage_call_tail,x))as[out fin]eqn:Tail.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Tail)as(last & Eval & Exit).
rewrite Run in Eval;injection Eval as <- <-.
unfold storage_call_tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
rewrite fix_clock_evaluate in Tail.
destruct En as(vs & Args & Look & Tick).
match type of Tail with context[evaluate(?call,x)]=>rewrite(evaluate_eqn call)in Tail end.
cbn[evaluate_body]in Tail;rewrite Args,Look in Tail.
destruct(clock x=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Writer in Tail.
destruct(negb _)in Tail;[injection Tail as Bad _;subst r;contradiction|].
set(u:=set_locals(locals x)z).
change(evaluate(sstore_epilogue,u)=(r,fin))in Tail.
assert(Cu:code u=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Writer)Cx)).
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- exists ret,u,fin;exact(conj eq_refl(conj eq_refl(conj Cu(conj Tail Exit)))).
- change(tag=strlit "EvmErr")in Good;subst tag.
exfalso;exact(evm_free_sound(sstore_epilogue,u)Cu ltac:(vm_compute;reflexivity) _ _ Tail exn eq_refl).
Qed.

Lemma setter_tables_back {F}(z u fin t:state 64 F)ret ev bs pl rows n bo arr tx log builder msg fence first:
state_frame u=state_frame z ->code u=guest_table ->
evaluate(sstore_epilogue,u)=(Some(panSem.Return ret),fin) ->state_frame t=state_frame fin ->
active_child fin ev ->scratchStart<=w2n ev ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros U C Run T Act Low Tables.
assert(G:globals fin=globals u).
{ destruct(literal_call_then_return _ _ _ _ _ _ u fin ret C(proj2 jumpdest_lookups)Run)as(rv & endpc & Pc & Finish).
unfold function_body in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(return_after_store _ _ _ _ _ _ Pc)as(v & Write & Return).
pose proof(eq_trans(direct_return_frame _ _ _ _ Finish)(direct_return_frame _ _ _ _ Return))as Eq.
change(globals(state_frame fin)=globals u);rewrite Eq;exact(proj2(store_keeps_bindings _ _ _ _ Write)). }
unfold active_child in Act;rewrite G in Act.
destruct(sstore_epilogue_words u fin ev ret C Act Run)as(_ & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(runtime_msg_state_frame u z bs pl rows n bo arr tx log builder msg fence first (eq_sym U) _).
pose proof(runtime_msg_state_frame t fin bs pl rows n bo arr tx log builder msg fence first (eq_sym T) Tables)as Post.
pose proof Post as(hp & old & fresh & warm & Ptr & A & Bound & _).
refine(runtime_message_frame fin u bs pl rows n bo arr tx log builder msg fence first hp hp
Post Ptr _ A (conj(N.le_refl _)Bound) _ _ (eq_sym D)(eq_sym B) _).
- unfold heap_ptr_at;rewrite <-G;exact Ptr.
- now rewrite G.
- now rewrite G.
- intros a H;symmetry;apply Words;change(w2n hp<=scratchStart)in Bound;intro E;subst a;lia.
Qed.
End Qbxu.

Module Qb6q.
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
Import QkF Qcx Qjw Qc1 Qim Qas QT QU Qap QaT QaE Qtl Qp3 Qai QJ Qc9 QhL QcFi Qrl QaH QaQ QN QG Qdp Qae.
Import QY QaLt.
Import QWC Qbah.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Theorem set_storage_bundle input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->witness_cache_after_workspaces start ws ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall p,gas_cell s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,cache_motion origin s ->cache_motion origin t).
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM
(RT & item & address & inner & Cache & Gaps & Disjoint & High & Rows & Away).
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/cache_regions ws item b len).
assert(RX:runtime_tables_owning s bs tx msg fence first Full).
{ refine(runtime_subset s bs tx msg fence first Full _ (join_reservations s bs tx msg fence first _ _ RT
(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)) _).
intros b len [Pkt|Part];[now left|right;now right]. }
destruct(set_storage_rows input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address inner target kb ret Full sys ws item
D Sys FromSys Work U P Rows RX Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint
(fun b len Seg _=>or_intror(or_intror Seg)))as(Live & Placed & Own & next & Result & Gap).
split;[|intro origin;exact(motion_same_tail origin s t ws item (proj1 Prefix) Live)].
split;[exact(runtime_subset t bs tx msg fence first X Full Own (fun b len Pkt=>or_introl Pkt))|].
exists item,address,next;refine(conj(conj Placed _)(conj Gaps(conj Disjoint(conj High(conj Result Gap))))).
destruct Prefix as(_ & Sep & KeyGap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first Live Sep KeyGap _).
refine(runtime_subset t bs tx msg fence first _ _ (join_reservations t bs tx msg fence first _ Full RM Own) _).
intros b len [Part|Part];[now left|right;now right].
Qed.

Lemma guarded_outer_floor {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:
guarded_input s bs pl rows n bo arr tx log builder msg fence first kb (fun addr _=>w2n tx+72<=w2n addr) ->
forall p,gas_cell s tx 32=Word p ->w2n tx+72<=w2n p.
Proof.
intros (_ & prior & addr & lo & inner & Floor & reg & (rn & _ & _ & Dir & _) & _) p At.
destruct Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
rewrite At in Slot;injection Slot as Eq;now rewrite Eq,Id.
Qed.
End Qb6q.

Module Qbq4.
Import Qgk QaiA Qaw.
Import QaJF Qad Qre.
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
Import QkH QaBA Qjw Qapw Qc1 QaUN QjU Qas QY QT Qap QaT Qaq Qq1 QaE Qi5 QQ Qtl Qp3 Qai Qan QJ Qc9 QhL QaRT QaLt Qrl QUO Qb6q Qaa QaH QN Qa7 QG Qae.
Import QWC Qbah.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem store_write_site_with_floor input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n kb+128<=w2n log ->
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall address lo,(forall hp,heap_ptr_at x hp ->lo<=w2n hp) ->
floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
floored_live z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\Qgk.account_snapshot x z bs tx) /\
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,cache_motion origin x ->cache_motion origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L (Input & Mode0) Run Time RM Bundle.
destruct(located_write_entry h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
pose proof(store_operand x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Bundle)as Init.
pose proof Init as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & Tables & _) & _) & _).
pose proof(read_indexes_state_frame x s bs tx eq_refl (proj1 Input))as Ix.
pose proof(proj2(setter_mode_keep x s bs tx msg fence first (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard))
(preserve_reservations_frame x s bs tx msg fence first eq_refl) Mode0))as Query.
change(separated_block_account_key bs target \/created_key s bs tx msg fence first target)in Query.
assert(ModeKey:(created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qi5.lookup_key s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(key_facts_of_lookup s bs tx target Ix Mode)as(T & Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
{ intros address lo Lower Live.
destruct(history_set_storage_bundle input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws address lo
D Sys (reached_trans _ _ _ _ _ _ Path Visit) Work U Pair
(guarded_outer_floor x bs pl rows n bo arr tx log builder msg fence first kb Input)
Room Low B L Addr Key ModeKey Run Time RM Lower Init
(floored_live_frame x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live))as(Next & Snap).
exact(conj Next(account_snapshot_trans x s z bs tx
(account_snapshot_frame x x s bs tx eq_refl(account_snapshot_start x bs tx)) Snap)). }
exact(set_storage_bundle input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws
D Sys (reached_trans _ _ _ _ _ _ Path Visit) Work U Pair
(guarded_outer_floor x bs pl rows n bo arr tx log builder msg fence first kb Input)
Room Low B L Addr Key ModeKey Run Time RM Init).
Qed.

Theorem store_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n kb+128<=w2n log ->
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,cache_motion origin x ->cache_motion origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle.
exact(proj2(store_write_site_with_floor input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle)).
Qed.
End Qbq4.

Module Qbxv.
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
Import HostMemory.
Import Qcx Qju QT Qax Qcv QbR Qcd Qf2 QgR Qan QJ QWC QaP QN Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition store_read_mark (p:prog 64):bool:=
match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "get_storage" \/ f=strlit "get_storage_original")
|_=>false end.

Local Example store_floor_checks:
forallb(excluded_entry store_read_mark writer_family)(functions guestAst)=true /\
check_marks [] opcode=true /\writes_other_heap opcode=true /\
excludes_site mem_init_mark after_memory_init opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem store_read_floor {F}(s x:state 64 F) low site f args:
code s=guest_table ->allocated_through low(globals s) ->reached opcode s site x ->
calls_here site f args ->(f=strlit "get_storage" \/ f=strlit "get_storage_original") ->
allocated_through low(globals x).
Proof.
intros Code Init At Here Name.
destruct store_floor_checks as(Table & Marks & Pure & NoInit).
assert(NoReset:forall p z a,reached opcode s p z ->calls_here p(strlit "mem_init")a ->False).
{ intros p z a Visit Hit;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[calls_here]in Hit;try contradiction;destruct Hit as[-> _];discriminate Off. }
refine(runtime_heap_floor opcode s low Code NoReset store_read_mark Table Marks Pure Init site x At _).
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];destruct Name as[->| ->];reflexivity.
Qed.

Lemma store_read_motion {F}(s x y:state 64 F) site f args ws mid:
code s=guest_table ->reached opcode s site x ->calls_here site f args ->
(f=strlit "get_storage" \/ f=strlit "get_storage_original") ->
FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
live_cache x ws mid ->cache_motion s x ->cache_motion x y ->cache_motion s y.
Proof.
intros Code At Call Name Same Mid First Second hp w item next H A B.
pose proof Mid as(h & Ptr & Rest).
pose proof A as(h0 & P & Al & Cap & Data).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(store_read_floor s x (w2n hp) site f args Code
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap))) At Call Name)as(h1 & PH & Low & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in PH;injection PH as <-.
assert(Eq:w=ws).
{ destruct Data as(_ & K & _).
destruct Rest as(_ & _ & _ & Kx & _).
rewrite Same,K in Kx;now injection Kx. }
subst w.
intros b len Min Size Bound Clear.
exact(Second h ws mid next Ptr Mid B b len Min Size (N.le_trans _ _ _ Bound Low)
(First hp ws item mid H A Mid b len Min Size Bound Clear)).
Qed.
End Qbxv.

Module Qa4H.
Import Qgk QaiA Qaw.
Import Qct Qa4.
Import QdyK QdyL QdyM Qre Qad.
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
Import Qaw Qmi QlA QRH QFM QhY Qvb Qabi QiY Qc1 Qim QaJ4 QFl QakA QLQ QjU Qas QY QT QBA QajR Qh3 Qiy Qap Qyb QaT Qaq QaK Qcq Qak Qtm QSC QaE Qlo QuN Qef QQ QcP Qab QxZ Qai Qan QJ QhL Qac Qag QbbQ Qkf Qbxs QLx QavD QaRT QaLt QpP QacE Qrl QbtQ QUO Qbos Qbxt Qbxu QbEN Qbq3 Qbq4 QavY Qhf Qaa QaH QaQ QN Qa7 QG Qaz Qbv QvH QaJ Qdp.
Import QWC Qbxv.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem store_dispatch_floor input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
lower<=clock t ->store_memory lower s ev rec ->placed_frame_buffer s ev ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,packet_allocations s p b len ->owns b len /\w2n msg+176<=w2n b) ->
reserved_chain s bs tx msg fence first frames ->
w2n sponge_frontier<=w2n bs ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
(forall h site x args,reached frame_dispatch_call s opcode h ->lreach opcode h site x ->
calls_here site(strlit "set_storage")args ->forall hp,heap_ptr_at x hp ->low<=w2n hp) ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low ->
(floored_live t bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low /\Qgk.account_snapshot s t bs tx) /\
((forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames /\cache_motion s t).
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge RuntimeEnd LowAt LiveS.
set(P0:=fun x:state 64 HostMemory.HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low).
pose proof X as(St & (Act & _) & Place).
pose proof(store_sites_warm input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
change(w2n hp<=scratchStart) in Lim.

destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Storage) Key)
as(Order & ws & item & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first frames ws item kb Storage Owner Res ltac:(lia) Cache)as Init.
pose proof(proj1 Cache)as(_ & _ & _ & _ & _ & Name & _).
enough(Branch:forall h z r,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,z) ->finish_or_error r ->
(forall ret,r=Some(panSem.Return ret) ->state_frame t=state_frame z) ->
((store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames) /\cache_motion s z) /\P0 z /\Qgk.account_snapshot h z bs tx) /\
startup_stack z ev rec).
{ split.
- refine(history_floor_store_return s t ev rec bs pl rows n bo arr tx log buf msg fence first addr0 low
Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Before After _ Run).
intros h z r At E Body Flow Returned.
destruct(Branch h z r At E Body Flow Returned)as((_ & Post & Snap) & Stack).
exact(conj(conj Post(account_snapshot_trans s h z bs tx
(account_snapshot_frame s s h bs tx E(account_snapshot_start s bs tx)) Snap)) Stack).
- intro Back.
destruct(store_bundle_return s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames)
Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Before After Name
(fun h z r At E Body Flow Returned=>let Q:=Branch h z r At E Body Flow Returned in conj(proj1(proj1 Q))(proj2 Q)) Run)as(Post & Motion).
split;[|exact Motion].
refine(store_bundle_exit t bs pl rows n bo arr tx log buf msg fence first frames ws kb (chain_regions s frames) Post _).
intros p r In b len Alloc;exists p,r;exact(conj In(Back p r In b len Alloc)). }
intros h z r At E Body Flow Returned.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(function_body guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal (@globals _ _) E:globals h=globals s)).

assert(Start:store_scratch s ev rec l z).
{ refine(store_scratch_body s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia) ltac:(lia) All (Frames h At E) _ Body Flow ltac:(lia)).
split;[exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l (f_equal (@memory_globals _) E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _ (f_equal (@memory_globals _) E) Cell). }

assert(Writers:forall site args x body ls rt v y,
lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first).
{ intros site args x body ls rt v y Lex Here En Writer.
destruct(setter_epilogue h x y z site args body ls rt v r (proj1 Mh) Body Flow Lex Here En Writer)
as(ret & u & fin & Result & U0 & Cu & Ep & Z).
refine(setter_tables_back y u fin t ret ev bs pl rows n bo arr tx log builder msg fence first U0 Cu Ep
(eq_trans(Returned ret Result)Z) _ _ RuntimeEnd).
- unfold active_child;rewrite <-(f_equal (@globals 64 _) Z:globals z=globals fin).
exact(proj1(proj1(proj1(proj1(proj1 Start))))).
- pose proof(executing_stack_floor s ev rec St);lia. }
split;[|exact(proj1(proj1(proj1(proj1 Start))))].
enough(Post:(store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames) /\cache_motion h z) /\P0 z /\Qgk.account_snapshot h z bs tx).
{ destruct Post as((Out & Motion) & LiveZ);exact(conj(conj Out(cache_motion_frame s h z z E eq_refl Motion))LiveZ). }
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal (@globals _ _) E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
refine(history_floor_store_flow h z ev bs pl rows n bo arr tx log buf msg fence first kb ws (chain_regions s frames) lower r addr0 low
Mh Ev Fr K ltac:(lia) Space ltac:(lia) Order Before Buffer After
(fun site x Lex=>All site x (lreach_reached _ _ _ _ Lex))
_ _ Body Flow ltac:(lia)).
{ intros site f args x body ls rt v y Choice Lex Here ((Pre & Prior) & LiveX & SnapX) En RunY EndY.
set(BundleY:=store_bundle y bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames)).
assert(Still:BundleY /\ (forall origin,cache_motion origin x ->cache_motion origin y) ->BundleY /\cache_motion h y).
{ intros(R & T);exact(conj R(T h Prior)). }
assert(ReadStep:(f=strlit "get_storage" \/ f=strlit "get_storage_original") ->
((forall ad lo,floored_live (set_locals ls(dec_clock x)) bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->
floored_live y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo /\Qgk.account_snapshot (set_locals ls(dec_clock x)) y bs tx) /\
BundleY /\cache_motion x y) ->(BundleY /\cache_motion h y) /\P0 y /\Qgk.account_snapshot h y bs tx).
{ intros NameF (Next & R & Transfer).
split.
2:{ destruct(Next addr0 low (floored_live_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl LiveX))as(Ry & Sy).
exact(conj Ry(account_snapshot_trans h (set_locals ls(dec_clock x)) y bs tx
(account_snapshot_frame h x (set_locals ls(dec_clock x)) bs tx eq_refl SnapX) Sy)). }
destruct Pre as(_ & nowitem & _ & _ & (_ & Prefix) & _).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Wsx & _).
assert(Wsh:FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal (@globals _ _) E:globals h=globals s);exact Name. }
exact(conj R(store_read_motion h x y site f args ws nowitem (proj1 Mh)
(lreach_reached _ _ _ _ Lex) Here NameF (eq_trans Wsx (eq_sym Wsh)) (proj1 Prefix) Prior Transfer)). }
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev aa ak
(f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Lh.
pose proof(cache_frame_eq s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- split;[apply Still|].
+ refine(store_warm_site h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
(chain_regions s frames) site args body ls rt v Mh Lh Ev Fr K ltac:(lia) Space Order
(fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach)) Ch Before Buffer After Lex Here Pre En RunY).
+ destruct(history_floor_warm_site h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
(chain_regions s frames) site args body ls rt v Mh Lh Ev Fr K ltac:(lia) Space Order
(fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach)) Ch Before Buffer After Lex Here Pre En RunY addr0 low LiveX)as(Ry & Sy).
exact(conj Ry(account_snapshot_trans h x y bs tx SnapX Sy)).
- pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first (proj1 L) Links ltac:(lia))as Ix.
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
assert(Gas:forall p i,gas_cell h p i=gas_cell s p i)
by(intros p i;change(gas_cell(state_frame h)p i=gas_cell s p i);now rewrite E).
destruct(store_original_layout h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt
Mh Lh Ev Fr K ltac:(lia) Space Order (fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(readable_block_frame s h bs addr E Read) Ch (cache_placed_eq s h ws bs E Placed) PW Lex Here En)
as(-> & _ & _ & Ready & Arg).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Visit.
apply(ReadStep(or_intror eq_refl));refine(store_read_motion_floor (function_body guestFn_get_storage_original) input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v (chain_regions s frames)
D Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Before After Order Ready Arg ltac:(lia) Space
(or_introl eq_refl) RunY _ _).
+ rewrite Run;exact Time.
+ exact(store_operand x c bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames)
Before After (conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre).
- pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first (proj1 L) Links ltac:(lia))as Ix.
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
assert(Gas:forall p i,gas_cell h p i=gas_cell s p i)
by(intros p i;change(gas_cell(state_frame h)p i=gas_cell s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:store_source s bs pl rows n bo arr tx log builder msg fence first Gd /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_ & it & address & inner & (_ & C0) & _ & Log & _ & Rows & Sep).
destruct(live_cache_unique s ws item ws it (proj1 Cache)(proj1 C0))as(_ & ->).
pose proof Rows as(pr & (rn & _ & _ & Dir & _) & _).
destruct Dir as(hp0 & outer & members & _ & _ & Id & (_ & (_ & Slot) & _ & _ & _ & _ & J & _) & _).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite <-Id;exact Slot].
- split;[exact Rows|intros q I p len c sz Part;exact(Sep q I p len c sz (or_intror(or_intror Part)))]. }
assert(L0:remaining_links h tx).
{ apply(proj2(call_records_frame s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_ & Marks & _).
split;apply Marks;cbn;tauto. }
assert(Initial:separated_setter_rows h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_ & it & address & inner & (_ & C0) & _ & Log & _ & Rows & Sep).
destruct(live_cache_unique s ws item ws it (proj1 Cache)(proj1 C0))as(_ & ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr & (rn & _ & _ & Dir & _) & _).
destruct Dir as(hp0 & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite <-Id;exact Slot].
- split.
+ exact(rows_frame_step s h bs pl rows n bo arr tx first log kb address builder msg fence first (w2n tx) inner Before After E
(storage_buffer_rows s bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first (w2n tx) inner ltac:(lia) Rows)).
+ intros q I p len c sz Part;exact(Sep q I p len c sz (or_intror(or_intror Part))). }
assert(Tracked:tracked_setter h bs pl rows n bo arr tx log builder msg fence first kb (h,addr,Gd)).
{ split.
- split;[exact(read_indexes_state_frame s h bs tx E (proj2(proj2 Ix)))|].
destruct Initial as(_ & prior & a & lo & inner & OK & Rows & _).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(preserve_reservations_frame h h bs tx msg fence first eq_refl)|].
destruct(readable_target_frame bs tx msg fence first s h ev E Target)
as(p & value & Pm & Cm & KeyAt & _).
rewrite Gas,Ptr in Pm;injection Pm as <-.
rewrite Gas,Cell in Cm;injection Cm as <-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:active_warm_driver bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(executing_stack_floor s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:live_lookup_core s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(store_row_calls_from_reads input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site (proj1(proj1 St)) Warm Core Links Target U Pair Cut Ms (proj2 Source) (proj1 Source) h At E kb cm addr K
(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Join:((forall ad lo,(forall hp,heap_ptr_at x hp ->lo<=w2n hp) ->
floored_live x bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->
floored_live y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo /\Qgk.account_snapshot x y bs tx) /\
BundleY /\ (forall origin,cache_motion origin x ->cache_motion origin y)) ->(BundleY /\cache_motion h y) /\P0 y /\Qgk.account_snapshot h y bs tx).
{ intros(Next & Old);destruct(Next addr0 low (LowAt h site x args At Lex Here) LiveX)as(Ry & Sy).
exact(conj(Still Old)(conj Ry(account_snapshot_trans h x y bs tx SnapX Sy))). }
apply Join;refine(store_write_site_with_floor input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first (chain_regions s frames) addr kb ws ev cm site args body ls rt v
D Site At U Pair Work ltac:(lia) Mh Fr Ev K ltac:(lia) Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
Lex Here En Sponge Before After _ RunY EndY (Writers site args x body ls rt v y Lex Here En RunY) Pre).
refine(setter_prefix h z ev bs pl rows n bo arr tx log builder msg fence first kb (h,addr,Gd) lower r site x args
Mh Ev Fr K ltac:(lia) Space ltac:(lia) Order Buffer After (fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
_ Tracked Body ltac:(lia) Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0) Tx). }
destruct(current_from_tracked input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd
D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia) Space Order
(fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(readable_block_frame s h bs addr E Read) Ch (cache_placed_eq s h ws bs E Placed) PW Buffer Initial Tracked Lex Here En)
as(-> & Arg & Rem & Ready).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Visit.
apply(ReadStep(or_introl eq_refl));refine(store_read_motion_floor read_storage_body input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v (chain_regions s frames)
D Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Before After Order Ready Arg ltac:(lia) Space
(or_intror(conj eq_refl(conj Buffer(conj Rem (All site x (lreach_reached _ _ _ _ Lex)))))) RunY Cut _).
exact(store_operand x c bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames)
Before After (conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre).
}
split;[|split;[|exact(account_snapshot_start h bs tx)];exact(floored_live_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E LiveS)].
split.
2:{ intros hp0 ww prev0 post0 H0 AA0 BB0.
destruct(live_cache_unique h ww prev0 ww post0 AA0 BB0)as(_ & ->).
intros b0 len0 Min0 Size0 Bound0 Clear0;exact Clear0. }
refine(store_operand s h bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames) Before After _ Init).
split;[exact(f_equal (@globals 64 _) E)|split;[exact(f_equal (@memaddrs 64 _) E)|split;[exact(f_equal (@be 64 _) E)|]]].
intros;now rewrite(f_equal (@memory 64 _) E:memory h=memory s).
Qed.

Theorem store_dispatch_rows input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
lower<=clock t ->store_memory lower s ev rec ->placed_frame_buffer s ev ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,packet_allocations s p b len ->owns b len /\w2n msg+176<=w2n b) ->
reserved_chain s bs tx msg fence first frames ->
(forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
w2n sponge_frontier<=w2n bs ->
preserves_regions s t bs tx msg fence first ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames /\cache_motion s t.
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Back Sponge Regions.
pose proof Storage as(_ & _ & _ & addr0 & low & prior & _ & R & _).
destruct(Regions (message_table_regions bs pl rows n bo arr tx log builder fence first)(proj1 L))as(more & Rt & Sub).
refine(proj2(store_dispatch_floor input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 0
D Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge
(runtime_subset t bs tx msg fence first _ more Rt Sub) _ (ex_intro _ prior(conj R _))) Back).
- intros;apply N.le_0_l.
- intros q H;apply N.le_0_l.
Qed.
End Qa4H.

Module QaF2.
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
Import Qmi QlA QiY Qc1 Qas Qiy Qap Qyb QaT Qdl QaK Qcq Qak QaE QQ QcQ Qai QJ Qac Qra QtK QMx QIC QpP Qa4H Qqa Qrz Qags Qhf QaQ QN QG QvH Qdp.
Import QWC.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem store_storage_head input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->
current_chain x ev rec tail ->payment_key_stack bs tx msg fence first x ->target_stack head bs msg x ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
placed_frame_buffer s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->caller_table_links s ->lower<=clock t ->store_memory lower s ev rec ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
preserves_regions s t bs tx msg fence first ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
packet_allocations t p b len ->packet_allocations s p b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t ((ev,rec)::tail) /\cache_motion s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets (e & rr & aa & ak & _ & _ & _ & L) Buf Journal Stack (regions & Owned & All) Links Time Memory Fetch Run Move Nest X Reserved0 Old Back.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(readable_target_frame bs tx msg fence first x s ev Eq Target)as T.
refine(store_dispatch_rows input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
D Site Fetch Run X Fr Gap (proj2 L) U P Links T Time Memory Buf Before GapKey After Old _ Reserved0 Back Sponge Move).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
Qed.
End QaF2.

Module QaF3.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qmi QlA QiY QFl Qas QhB Qiy Qap QaT Qdl QaK Qcq Qak QaE QQ QcQ Qpg Qab QxZ Qai QJ Qac QSd Qra QavD QayF QtK Qboq QZF QMx QIC QpP QaVJ QaAR Qqa Qrz Qags QavY QaPk Qhq Qhf QaQ QN QG QvH Qdp.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem store_storage_packets input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
receipt_root_query head msg owns ->runtime_tables_owning x bs tx msg fence first owns ->
current_chain x ev rec tail ->payment_key_stack bs tx msg fence first x ->target_stack head bs msg x ->
live_lookup_core s ->active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
placed_frame_buffer s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->caller_table_links s ->lower<=clock t ->store_memory lower s ev rec ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
preserves_regions s t bs tx msg fence first ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets IxLive ActWarm Buf Journal Stack Owner Links Time Memory Fetch Run Move Nest X Reserved0 Old.
pose proof ActWarm as(e & rr & aa & ak & _ & _ & _ & L).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg x ev rec tail Targets Chain Missing)). }
set(builder:=BuilderKeyBuffer buf)in *.
assert(Clear:high_cache_gap s msg ((ev,rec)::tail)).
{ intros ws it Live p r I base len Rel;exact(proj1(proj2(proj2 Old)) Reserved0 ws it Live p r I base len (or_introl Rel)). }
assert(Source:store_source s bs pl rows n bo arr tx log builder msg fence first (write_guard s bs tx msg fence first ((ev,rec)::tail))).
{ destruct Old as(Cache & Loc & High & Write).
assert(Access:QSd.access_evidence bs pl rows n bo arr tx log builder msg fence first s ((ev,rec)::tail) 85).
{ refine(access_registered s _ bs pl rows n bo arr tx log buf msg fence first 85 Cache Loc (fun _=>Clear) (fun _=>Reserved0) _).
intros _;destruct Write as(address & lo & prior & BelowPrior & State & Floor & Gap0).
exists address,lo,prior;refine(conj (N.le_trans (w2n log) (w2n tx) lo ltac:(lia) BelowPrior)(conj State(conj Floor _))).
intros hp0 q Hp Ready Reg b0 len c sz Watch Seg;apply(Gap0 hp0 q Hp Ready Reg b0 len c sz);[|exact Seg].
destruct Watch as[(Rsv & p & r & I & Rel)|Cache0];[left|now right].
split;[exact Rsv|exists p,r;split;[exact I|left;exact Rel]]. }
destruct Access as[(ws & it & W & Low & Place & Case)|(_ & Case)];[|exact(proj1(Case eq_refl))].
destruct(Case eq_refl)as(floor & kb & address & lo & inner & Guard & Rows).
exact(store_from_low_cache s bs pl rows n bo arr tx log builder msg fence first ws it floor kb address lo inner _
W Low Place ltac:(lia) Rows Guard). }
pose proof(proj1 X)as Entry.
pose proof(dispatch_store_duties input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard s bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive
(readable_target_frame bs tx msg fence first x s ev Eq Target) U P (path_mapped _ _ _ _ M Site)
Sponge Before After
(store_driver_from_source input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard s bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive Links
(readable_target_frame bs tx msg fence first x s ev Eq Target) U P (path_mapped _ _ _ _ M Site)
Journal ltac:(rewrite Run;exact Time) Source))as Duties.

refine(packet_sstore input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fetch Run X Fr Gap (proj2 L) U P Time Memory Nest Buf Reserved0 Move
(handler_table_duties input ctxt s0 k lower s ev rec msg D Site U P ltac:(rewrite Run;exact Time)
(path_mapped _ _ _ _ M Site) (ordinary_store_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first (write_guard s bs tx msg fence first ((ev,rec)::tail)) Duties))
_).
intros p r I base len Rel watch Cell.
refine(store_sites_with_original s lower ev rec msg watch
(packet_at_original input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first ((ev,rec)::tail)
D Site ActWarm (proj1 Source) Reserved0 Clear p r I base len Rel watch Cell)
_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH) site args x' body ls rt v z Lex Call Q En Run' Time') watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard Reserved0 p r I base len Rel)as Away.
destruct Reserved0 as(owns0 & RT & Above).
destruct(Above p r I base len Rel)as(Own0 & High).
exists (watched_region base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(runtime_table_restriction s bs tx msg fence first owns0 _ _ RT).
intros b0 n0 (-> & ->);exact Own0.
- refine(conj (conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(rows_frame_step x' (set_locals ls(dec_clock x')) bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before After eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(readable_target_frame bs tx msg fence first x s ev Eq Target)as Ta.
destruct(dispatch_store_seed input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site AtH EqH (proj1(proj1 Entry)) ActWarm IxLive Ta (proj1 Source))
as(_ & kb & cm & target & _ & _ & Kb & _ & _ & PtrH & CellH & _).
exact(proj2(store_row_calls_from_reads input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first (write_guard s bs tx msg fence first ((ev,rec)::tail))
D Site (proj1(proj1 Entry)) ActWarm IxLive Links Ta U P ltac:(rewrite Run;exact Time)
(path_mapped _ _ _ _ M Site) Journal Source
h AtH EqH kb cm target Kb PtrH CellH site (strlit "get_storage") args x' body ls rt v z
(or_intror(or_intror eq_refl)) Lex Call En Run' Time') eq_refl watch).
Qed.
End QaF3.

Module Qc0l.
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
Import QlA Qcx QmB QhY QE7 QY QaE QjS QpP Qkf QhU QaQ QN Qam Qar Qaz QaX Qdo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition same_cache {F}(s t:state 64 F) bs tx msg :=
forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs.

Definition cache_high_word {F}(s:state 64 F)bs tx log msg fence first a:=
(exists owns b len,runtime_tables_owning s bs tx msg fence first owns /\
owns b len /\w2n(block_key_address bs)+64<=w2n b /\
segment_apart log journal_bytes b len /\contained_word b len a).

Definition cache_watch {F}(s:state 64 F)bs tx log msg fence first a:=
(exists ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
w2n ws<=w2n a /\w2n a+8<=w2n bs) \/
cache_high_word s bs tx log msg fence first a.

 
Theorem watched_cache {F}(s t:state 64 F) bs pl rows n bo arr tx log buf msg fence first frames:
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
preserves_regions s t bs tx msg fence first ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,cache_watch s bs tx log msg fence first a ->memory t a=memory s a) ->
same_cache s t bs tx msg.
Proof.
intros ((ws & item & Gaps & Place & Cache & Tables) & Loc & _) Move G Dom Byte Keep w q C _ _.
destruct(live_cache_unique s ws item w q Cache C)as(-> & ->).
destruct(Move _ Tables)as(more & Rt & Sub).
destruct Rt as(stop & _ & _ & _ & Pt & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
specialize(Loc _ _ Cache).
pose proof(cache_slot_below_block s _ bs _ Cache Place)as(_ & Span).
destruct Cache as(hp & H & A & Max & Low & R).
pose proof R as(Bind & (_ & Slot) & _ & Room & Ready).
split.
- assert(Frame:witness_storage_cache t hp ws item).
{ refine(cache_regions_frame s t hp hp ws item R (N.le_refl _) G Dom Byte _).
intros b len addr Seg Cell;apply Keep.
destruct Seg as[(-> & ->)|Seg].
- left;exists ws;split;[exact Bind|unfold contained_word in Cell;lia].
- destruct(proj1(Gaps b len Seg))as[Below|Above].
+ pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg).
left;exists ws;split;[exact Bind|unfold contained_word in Cell;lia].
+ right;eexists;exists b,len;exact(conj Tables(conj (or_intror(or_intror Seg))(conj Above(conj(Loc b len Seg)Cell)))). }
exists stop;refine(conj Pt(conj Al(conj Cap(conj Low _)))).
destruct Frame as(B & WordAt & Size & Old & Base & Width & Wide & Min & Ak & An & Ao & End & Shape).
do 11 (split;[assumption|]);split;[|exact Shape].
assert(Last:more (array_order(table_arrays_at item)) ((array_capacity(table_arrays_at item)+1)*8)).
{ apply Sub;right;right;right;right;right;split;reflexivity. }
exact(proj2(proj2(Bounds _ _ Last))).
- destruct Place as(l & u & Min & P).
pose proof P as(tab & b & i & v & c & S & Bound & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
intros addr Lo Hi;apply Keep;left;exists ws;split;[exact Bind|lia].
Qed.
End Qc0l.
