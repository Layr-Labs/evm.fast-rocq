From Candidate Require Import ProofBatch0034 ProofBatch0084 ProofBatch0054 ProofBatch0132 ProofBatch0130 ProofBatch0047 ProofBatch0096 ProofBatch0077 ProofBatch0076 ProofBatch0127 ProofBatch0053 ProofBatch0075 ProofBatch0131 ProofBatch0129 ProofBatch0126 ProofBatch0120 ProofBatch0016 ProofBatch0036 ProofBatch0013 ProofBatch0124 ProofBatch0043 ProofBatch0018 ProofBatch0066 ProofBatch0052 ProofBatch0057 ProofBatch0125 ProofBatch0095 ProofBatch0099 ProofBatch0079 ProofBatch0000 ProofBatch0056 ProofBatch0009 ProofBatch0058 ProofBatch0001 ProofBatch0062 ProofBatch0089 ProofBatch0080 ProofBatch0023 ProofBatch0121 ProofBatch0042 ProofBatch0024 ProofBatch0014 ProofBatch0065 ProofBatch0005 ProofBatch0128 ProofBatch0091 ProofBatch0015 ProofBatch0094 ProofBatch0097 ProofBatch0004 ProofBatch0055 ProofBatch0123 ProofBatch0086 ProofBatch0069 ProofBatch0027 ProofBatch0081 ProofBatch0083 ProofBatch0033 ProofBatch0122 ProofBatch0108 ProofBatch0103 ProofBatch0110 ProofBatch0074 ProofBatch0082 ProofBatch0093 ProofBatch0098 ProofBatch0046 ProofBatch0045 ProofBatch0060 ProofBatch0092 ProofBatch0022 ProofBatch0019 ProofBatch0059 ProofBatch0088 ProofBatch0071 ProofBatch0100 ProofBatch0007 ProofBatch0102 ProofBatch0026 ProofBatch0119 ProofBatch0068 ProofBatch0063 ProofBatch0051 ProofBatch0044 ProofBatch0073 ProofBatch0107 ProofBatch0078 ProofBatch0105 ProofBatch0012 ProofBatch0037 ProofBatch0072 ProofBatch0006 ProofBatch0029 ProofBatch0064 ProofBatch0061 ProofBatch0113 ProofBatch0112 ProofBatch0101 ProofBatch0114 ProofBatch0067 ProofBatch0030 ProofBatch0070 ProofBatch0020 ProofBatch0087 ProofBatch0041 ProofBatch0035 ProofBatch0021 ProofBatch0085 ProofBatch0003 ProofBatch0118 ProofBatch0115 ProofBatch0104 ProofBatch0111 ProofBatch0039 ProofBatch0109 ProofBatch0025 ProofBatch0038 ProofBatch0028.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
From Stdlib Require List.

Module Qz3500.
Import Qz45e Qz1ccd.
Import Qz1ccf Qz34d5 Qz33e9 Qza01 Qz22cc.
Import Qz34c6 Qz34cf Qz34b8 Qz34bc Qz190f Qz18bb Qz18b3 Qz3206 Qzd7d Qzd80 Qz1847.
Import Qz34d0 Qz34d2 Qz34bf Qz3427 Qz33ed Qz3342 Qz3302 Qz31cd Qz2ef7 Qz200 Qz490 Qz1a0 Qz30e6 Qz819 Qz257 Qz13fa Qz13fc Qzc8c Qzf20 Qza12.
Import Qz31df Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz22cc Qz226d Qz2276 Qz2448 Qz1a70 Qz2272 Qzd77 Qz1cbe Qzf1f Qzd Qze93 Qz13e3 Qz200 Qz136 Qzd9f Qz490 Qzfc5 Qz26 Qzd6c Qz11a8 Qz483 Qz2efa Qz1f46 Qz1e Qz1abf Qz1abb Qz2ef Qz2f27 Qz2f5b Qz2f2e Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qz31e6 Qz31d8 Qz3284 Qz30e6 Qz205c Qz1e3 Qzd81 Qzf Qz15 Qz1e2 Qz1ae9 Qzaf.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz1cd0 Qz21dd Qz233f Qz2276 Qz2448 Qzd77 Qz12c Qzd Qz2f31 Qz2f30 Qz2f36 Qz2f3a Qze93 Qz45e Qz200 Qz96 Qz136 Qz26 Qzd6c Qz11a8 Qz1cc6 Qz1f40 Qz1f46 Qz1e Qze13 Qz1abf Qz1abb Qz2ef Qz2f00 Qz2f29 Qz7ca Qz30f Qz1d0 Qz489 Qz130e Qz32a0 Qz31d8 Qz3033 Qz31cf Qz205c Qz1e3 Qzf Qz1d85 Qz15 Qz1e2.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz32a1 Qz34fe Qz34dd Qz190f.
Lemma registered_creation_getter X q ws kb input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf site args cell dir floor packet (stop:word 64)(owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(function_body guestFn_op_create)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
w2n rec<=w2n q ->calls_here site(strlit "get_account")args ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns sel in
preserves_invocation(creation_prefix false)e(creation_registered_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor (w2n stop-w2n packet) owns sel)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Scan Level Here
(out & Init & Path) Nib Sp Pl Bounds KeyGap Room Cover Sub G x p ls rt r z At
((( (Watch & Cell) & Seed & Snap & Del) & Buf & Ga) & Words) Enter Body Fl.
assert(Owned:owns packet (w2n stop-w2n packet))by(apply Cover;right;auto).
destruct(creation_getter_bundle cacheTag X q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf site args
D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Scan Level Here x p ls rt r z At
(conj(conj(conj(conj Watch Cell)(conj Seed Snap))(conj Buf Ga))Words) Enter Body Fl)
as(((WatchZ & Pin & Step) & Placed) & Rec).
destruct(delay_force G (quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns sel Owned Room) x Del)as(Reg & Covered).
destruct Scan as(Ie & (Idx & Target) & _).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(cut_invocation_anchor a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time & Rp).
destruct(creation_sender_key start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key & Addr & Key & Phase).
destruct(creation_reached_cells start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom & Byte & Keys & Writes) & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs & _ & L & _);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(mapped_preserved _ _ _ _ Body Mx)as Mz.
refine(conj(conj(conj WatchZ(conj Pin(conj Step(delay_here G z Mz _))))Placed)Rec).
pose proof Bounds as(BL & LB & BA & AT & AF).
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)as Re.
split.
+ refine(registered_paid_getter bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia) ltac:(lia) Room ltac:(lia) c z rv key _ Body Time Addr Key Re).
exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Rp)).
+ pose proof(history_getter_tracked input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key (readable_key_reads bs tx msg fence first c key Key (proj2(proj2 Ic))) Addr Ic owns (proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Body)as(DomainZ & _ & ByteZ & _).
refine(covered_band dir tx (w2n arr+128) sel c z Mx (covered_same _ _ _ _ x c eq_refl Covered) _ DomainZ ByteZ _ _ _).
* intros h H.
pose proof(proj1(proj1 Re))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(get_account_heap_grows c z (w2n hp) rv (proj1 Mx) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max))) Body)as(topZ & Q & Span).
exists topZ;exact(conj Q(proj1 Span)).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_get_account,c)(proj1 Mx) _ _ _ Body);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_get_account,c)(proj1 Mx) _ _ _ Body);vm_compute;reflexivity.
* intros b len O LowZ _ addr CellZ;apply Frozen;split;[unfold contained_word in CellZ;lia|exists b,len;exact(conj(Sub b len O)CellZ)].
Qed.
End TrackCache.
End Qz3500.

Module Qz3501.
Import Qz31d4 Qz3169 Qz31df.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz21e0 Qz233f Qz2331 Qz237a Qz2448 Qz21e2 Qzd77 Qz2f3a Qz157f Qz45f Qz362 Qz1b30 Qz45e Qz200 Qz136 Qzfc5 Qz26 Qzd6c Qz483 Qz1c07 Qz1caf Qz428 Qz1cc6 Qz487 Qz2ef2 Qz2efa Qz1f40 Qz1e Qze13 Qz13b8 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz3298 Qz30aa Qz32a1 Qz32a0 Qz31cf Qz3296 Qz30a9 Qz30e6 Qz31ca Qz1e3 Qzf Qz15 Qz2f5e Qzaf Qzb4.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz34fe Qz34ff Qz3500 Qz34dd Qz34bf Qz190f Qz3206 Qz1847 Qzd7d Qzd80 Qza01.
Lemma registered_creation_setup X ws kb input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet (stop:word 64)(owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb X ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns sel in
G e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
forall q,copy_clear ev rec q ->handler_outside ev rec q ->cellP e ev rec q(memory e q) ->
creation_registered_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor (w2n stop-w2n packet) owns sel pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Under Nib Sp Pl Bounds KeyGap Room Cover Sub G Reg pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
assert(Owned:owns packet (w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub0:forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len)by(intros;apply Cover;now left).
assert(LowArr:w2n bs<=w2n arr+128)by(destruct Bounds as(A & B & L & _);lia).
set(Layout:=fun x:S=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\Qz3169.account_snapshot e x bs tx /\delayed_registration G x).
assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 (Old & Snap & Del);split.
- exact(pinned_operand cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (proj1 D0) Old).
- split;[|exact(delay_move G x z (proj1 D0) Del)].
destruct D0 as((_ & Dom & Byte & Below) & _).
exact(account_snapshot_trans e x z bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Old Dom Byte Below)). }
refine(checked_pair_watch e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _
(creation_registered_pair cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor (w2n stop-w2n packet) owns sel d false Sub0 LowArr Level M Scratch Floor Fr Gap Front Before After)
e r pre (reached_root _ _) _ Run Flow).
- intros site f args [->|(-> & ->)] Here.
+ intros x p ls rt rr z At I Enter Body Fl.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root At Here)as(w & V & Hw).
exact(registered_creation_expand cacheTag X ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf cell dir floor packet (w2n stop-w2n packet) owns sel Owned Room
Before After C V Hw (path_mapped _ _ _ _ M At) Fr Gap Clear I Enter Body Fl).
+ exact(registered_creation_getter cacheTag X q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf
site args cell dir floor packet stop owns sel D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here Under Nib Sp Pl Bounds KeyGap Room Cover Sub).
- destruct Seed as((_ & Buf & Ga) & (Ix & _) & _).
assert(Empty:preserves_regions e e ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(conj(account_snapshot_start e bs tx)(delay_here G e M Reg))))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.

Lemma registered_creation_prefix_at sel ws kb root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
G e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
pinned_bundle cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz3169.account_snapshot a pre bs tx /\G pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb (Floor & Order & Ix & _) Target Under Nib Sp Pl Bounds KeyGap Room Cover Sub G Reg pre r Run Flow.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(creation_site e ev rec 112 Fr Gap (proj1(proj1 I)) eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qzb4.offset_equal in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(registered_creation_setup sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet stop owns chosen
D Work Front Before After (pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)
U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed Under Nib Sp Pl Bounds KeyGap Room Cover Sub Reg pre r Run Flow _ Cls Hand Cell)
as(((_ & Stored & Snap & Del) & _) & _).
assert(Owned:owns packet (w2n stop-w2n packet))by(apply Cover;right;auto).
split;[exact Stored|split].
- exact(account_snapshot_trans a e pre bs tx (account_snapshot_frame a a e bs tx Ea(account_snapshot_start a bs tx)) Snap).
- exact(delay_force G (quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen Owned Room) pre Del).
Qed.
End TrackCache.
End Qz3501.

Module Qz3502.
Import Qz34f4 Qz2ff0 Qz1928 Qz13e3 Qz13e0 Qz1d85.
Import Qz34fd Qz3501 Qz34bf Qz34bc Qz3302 Qz190f Qz3206 Qz1847 Qzd7d Qzd80 Qz28e0 Qz260d.
Import Qz3169 Qz31d4.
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
Import HostMemory.
Import extra.
Import Qz2378 Qz22cc Qz2412 Qz29c2 Qz2448 Qz233d Qz21e1 Qzd77 Qz12c Qzb Qz1cc8 Qz2f5f Qz2f92 Qz1cc9 Qz1f43 Qz1b30 Qz17d9 Qz45e Qz200 Qzfc5 Qz26 Qz1c53 Qzd6c Qz483 Qz1c07 Qz1cc1 Qz487 Qz1f44 Qz2ef2 Qz2efa Qz1e Qz13b8 Qz2ef Qz7ca Qzf0e Qz1d0 Qz130e Qza0 Qza1 Qz3000 Qz30ad Qz31e1 Qz329f Qz30af Qz32a2 Qz2fee Qz31cf Qz2fa6 Qz30a5 Qz30e6 Qz1ba7 Qz1e3 Qzf Qz15 Qza01 Qz2f5e Qzaf.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Lemma covered_creation_handler sel ws kb root stack tail l input ctxt s0 k lower(a u e t:S) ev rec bs pl rows n bo arr tx log msg fence first buf d r cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
w2n(block_key_address bs)+64<=w2n log ->creation_journal_names a log ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
creation_pointer_context d e ev rec ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152) ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let Reg:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
Reg e ->
Reg t /\driver_stack_placed t.
Proof.
intros D start builder Work Front Before After Bundle High Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender
Under Nib Sp Pl Bounds Room Cover Sub Reg Held.
pose proof Ctx as(_ & _ & Setup).
assert(Shift:forall x y,state_frame y=state_frame x ->Reg x ->Reg y).
{ intros x y Eq (R & C).
exact(conj(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y Eq R)
(covered_same _ _ _ _ x y Eq C)). }
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(registered_creation_prefix_at cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet stop owns chosen
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Under Nib Sp Pl Bounds High Room Cover Sub Held)as EarlyB.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(Place:forall x:S,executing_stack_state x ev rec ->driver_stack_placed x).
{ intros x St;destruct(executing_scratch_ptr x ev rec St)as(sp & _ & L & H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))). }
assert(ErrStack:forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
{ intros ex E0.
destruct(creation_op_parent input ctxt s0 k lower a u e t d ev rec r D U P Site Handler Body Low
Me Fr Gap Ctx Run Flow)as[(((St & _) & _) & _)|((val & H) & _)].
- exact(Place t St).
- congruence. }
pose proof(creation_packet_prefix_at root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(creation_run e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
- split;[exact(proj2(proj2(EarlyB t _ Early eq_refl)))|].
destruct(Setup t _ Early eq_refl)as(((St & _) & _) & _);exact(Place t St).
- destruct(Prefix pre None Pre Logic.I)as(Fields & Cells & Words & Ix & Pass).
set(en:=set_locals ls(dec_clock caller))in *.
destruct(generic_entry_prefix d e en (proj1 Me) At)as(z & Exec & Eq).
rewrite Pre in Exec;injection Exec as <-.
assert(C:quiet_cells a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _ (f_equal (@memory_globals HostMemory.HostMemory) Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(lookup_indexes_frame pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(packet_reservations_trans a pre en _ _ _ _ _ _ Pass (packet_reservations_frame pre en _ _ _ _ _ _ Eq))as Pn.
destruct(EarlyB pre None Pre Logic.I)as(Bpre & Spre & Gpre).
pose proof(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)as Ben.
pose proof(account_snapshot_frame a pre en bs tx Eq Spre)as Sen.
assert(Step:forall rr,evaluate(gc_body,en)=(rr,mid) ->finish_or_error rr ->
Reg mid /\
(executing_stack_state mid ev rec \/ ((rr=Some(panSem.Return(ValWord(n2w 1))) /\driver_stack_placed mid) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks & Buffer & _) & Entry).
assert(Init:creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(qbb_frame e pre en ev rec Eq(conj Banks Buffer))(conj _ (conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(covered_creation_launch cacheTag sel ws kb input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet stop owns chosen
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Link Under Nib Sp Pl Bounds Room Cover Sub Journal (Shift pre en Eq Gpre) (conj Init(conj Ben Sen)) BodyRun Good)
as[(((((St & _) & _) & _) & _) & Done)|(h & z & w & last & v & V & Live & Zframe & Rest & Call & Iw & Test & Exit & Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:create_flow rr).
{ destruct Cases as[(_ & Ret)|(_ & Err)];[left;eexists;exact Ret|now right]. }
pose proof(receipt_child_launch input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V (proj1(proj1(proj1(proj1(proj1 Live))))) Call Rest F)as Launch.

assert(ChildCase:v=None \/exists ex,v=Some(Exception(strlit "EvmErr")ex)).
{ destruct Cases as[(-> & _)|(-> & Err)];auto. }
destruct(registered_creation_child cacheTag sel ws kb input ctxt s0 k lower a u w last e v ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen
D U P Nib Sp Pl Front Bundle Under (reached_trans _ _ _ _ _ _ Rh (reached_trans _ _ _ _ _ _ V Call))
Body Low (proj1 Journal) Bounds High Sub Room Cover Fr Gap (proj1 Iw) (proj2 Iw) Launch Test ChildCase)as(Done & Placed).
split;[exact(Shift last mid Exit Done)|right].
destruct Cases as[(H & Ret)|(_ & Bad)].
- left;exact(conj Ret(registered_stack_frame last mid Exit(Placed H))).
- now right. }
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
+ exact(conj(Shift mid t Back (proj1(Step _ Throw eq_refl))) (ErrStack err eq_refl)).
+ set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:state_frame post=state_frame mid)by exact(Qz1cc9.frame_set_var mid _ val _).
enough(Reg w /\driver_stack_placed w)as(Rw & Pw)by exact(conj(Shift w t Back Rw)(registered_stack_frame w t Back Pw)).
destruct(Step _ Call Logic.I)as(Gmid & Alt).
pose proof(Shift mid post F Gmid)as Gpost.
destruct Alt as[St|[(E & Sw)|(ex & E)]].
* assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ Me At)).
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
pose proof(executing_stack_data mid post ev rec (f_equal (@memory_globals _)F) St)as (Stack & Bank & Record).
split;[|exact(Place w(executing_stack_phrase _ post w ev rec 1 _ started_tail_checked Mp Fr Stack Bank Record Tail Go))].
pose proof(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr
Stack Tail Go)as Refund.
destruct(refund_read_frame post w Refund)as(Dom & Byte & Keys).
exact(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room post w Mp Dom Byte Keys (refund_below_scratch post w Refund) Gpost).
* injection E as H;subst val.
assert(Hs:has_word post(strlit "started")(n2w 1))
by(unfold has_word,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return post w _ Hs Tail)as(ret & ->).
assert(Ew:state_frame w=state_frame post)by(rewrite(Qz1c53.started_skip post w ret Hs Tail);reflexivity).
exact(conj(Shift post w Ew Gpost)(registered_stack_frame mid w (eq_trans Ew F) Sw)).
* discriminate E.
Qed.
End TrackCache.
End Qz3502.

Module Qz3503.
Import Qz34da Qz34de Qz34e0 Qz34b6 Qz2172 Qz23a7 Qz2456 Qz1a70 Qz2452 Qz2629.
Import Qz23ba Qz23fd Qz2460 Qz2459 Qz13c3 Qz45e Qz96 Qz377 Qza14 Qza1 Qz31cf Qz32a4 Qz32b8 Qz32a5 Qz32a6 Qz31ca Qz31d6.
Import Qz1d8a.
Import Qz34ec Qz34ed Qz34ee Qz24e Qz1cbe.
Import Qz22cc Qz226d Qz262a Qz245f Qz2448 Qzd77 Qz17f3 Qzf1f Qzd Qz1b30 Qz200 Qze0d Qz36a Qzd9f Qz490 Qzfc5 Qzd6c Qz483 Qz2efa Qz1e Qz95b Qz13b8 Qz2ef Qz7ca Qz1928 Qz1d0 Qza0 Qz32b6 Qz10c0 Qz3296 Qz3012 Qz30e6 Qz1e3 Qzd81 Qz1a68 Qzf Qz1197 Qz15 Qz982 Qz1a0 Qz209 Qz1ae9 Qzaf Qz9b.
Import Qz23a3.
Import Qz34ef Qz34f1 Qz34f2 Qz13e2 Qz363.
Import Qz34d3 Qz34e6 Qz34d2 Qz34e7 Qz3206 Qz190f Qz1847 Qzd7d Qzd80.
Import Qz26 Qz329b Qz130e Qza01.
Import Qz34e3 Qz34bf Qz34e4 Qz329a Qz487.
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz2388 Qz238a Qz1a70 Qz226a Qz2269 Qzfa9 Qzd77 Qz2093 Qzf1f Qz12c Qzd Qzf81 Qz2f24 Qzfa6 Qz2f3f Qz2f26 Qz2f25 Qz13e3 Qz1b30 Qz45e Qz200 Qz96 Qz136 Qz2da Qz11e8 Qz36a Qz490 Qzfc5 Qzd6c Qz2f40 Qz483 Qz2efa Qz2ef7 Qz1f40 Qz1e Qz95b Qz986 Qz13b8 Qzf9d Qz2091 Qz2ef Qz7ca Qz1928 Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qz3297 Qz3299 Qz3296 Qz30d2 Qz30d7 Qz30e6 Qz279 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qzf85 Qz2092 Qz209b Qz2090 Qz1ae9 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_paid_child input ctxt s0 k lower (s en t:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet (stop:word 64)(owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start frame_dispatch_call s ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n ws ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
let builder:=BuilderKeyBuffer buf in
reached frame_dispatch_call s begin_generic en ->lower<=clock t ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys en en bs tx msg fence first ->paid_layout_entry en t rec ->
executing_stack_state en ev rec ->guest_arenas en ->log_between en ev rec ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->G en ->G t /\driver_stack_placed t.
Proof.
intros bytes D start (o & Out & Path) Nib Sp Pl Bounds Cover U P Front Parent Sep Incl Room G builder Main Time Launch T J Rows Layout Stack Arena Between Seed Init.
pose proof(reached_trans _ _ _ _ _ _ Path Main)as Origin.
pose proof(reached_trans _ _ _ _ _ _ Out Origin)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(CutTime:lower<=clock(snd(evaluate(begin_generic,en))))by(rewrite Launch;exact Time).
split.
2:{ refine(registered_paid_stack input ctxt s0 k lower en t ev rec D M Root U P CutTime Me Arena Parent Sep Stack Between
(reached_message_site_mode false en t ev rec (proj1 Me) Arena Parent Sep Stack Between Logic.I Launch) _).
destruct Rows as(from0 & to0 & H);exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,from0,to0;exact(conj T(conj J H)). }
destruct Layout as(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & Globals).
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).

destruct(evaluate_invariants _ _ _ _ Launch)as(Dt & _ & Bt & _).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Started:G final).
2:{ refine(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room final t
(mapped_preserved _ _ _ _ Run Mi) _ Started).
exact(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi)))
(fun a _=>f_equal(fun d=>fst d a)End)))). }
refine(registered_paid_start bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns sel Owned Room entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ CutTime(reached_return_time _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(reached_return_time _ _ _ _ Pro))as TimeP.
destruct(readable_paid_entry_tables en en entry cm _ _ _ _ _ _ _ _ _ _ _ _ Me eq_refl Di Bi At Keys Older Args Rows T J)
as(_ & Te & Je & sender & recipient & From & To & A & C).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
assert(Initial:G p).
{ refine(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room en p Me
(eq_trans(f_equal (@memaddrs 64 _)E) Di) (eq_trans(f_equal (@be 64 _)E) Bi) _ _ Init).
- intros key I;rewrite(f_equal globals E:globals p=globals entry);exact(Keys key I).
- intros a B;rewrite(f_equal memory E:memory p=memory entry);apply Older;lia. }
destruct Seed as(_ & item & ad & inner & (Placed & Cache) & _).
destruct(cache_slot_below_block en ws bs item (proj1 Cache) Placed)as(_ & Bound).
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
assert(W:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals E:globals p=globals entry),Globals by(cbn;tauto);exact World. }
assert(Act:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
rewrite Body in TimeP;cbn[snd]in TimeP.
pose proof Bounds as(BL & LB & BA & AT & AF).
refine(registered_paid_prologue bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel
(fun b len H=>Cover b len(or_introl H)) ltac:(lia) Owned Room input ctxt s0 k p z child (cr+n2w 103)%w lower r ws
D Visit Act Fr ltac:(lia) _ _ Front ltac:(lia) W Initial Body Flow TimeP _).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High;exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(H:globals p=globals entry)by exact(f_equal globals E).
exact(registered_paid_switch buf cell dir floor packet stop owns sel input ctxt s0 k lower p r z child cm
bs pl rows n bo arr tx log msg fence first sender recipient D U P Visit
(ex_intro _ o(conj Out(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ At Pro))))
Nib Sp Pl Bounds Room Cover Incl Initial Body TimeP Act Fr (eq_trans(Cells _ _)Ptr)
(indexed_transfer_tables_same_data entry p _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _)E)(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)Te)
ltac:(now rewrite H) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C)).
Qed.
End TrackCache.
End Qz3503.

Module Qz3504.
Import Qz1d8a.
Import Qz34ec Qz34ed Qz34ee Qz24e Qz1cbe.
Import Qz22cc Qz226d Qz262a Qz245f Qz2448 Qzd77 Qz17f3 Qzf1f Qzd Qz1b30 Qz200 Qze0d Qz36a Qzd9f Qz490 Qzfc5 Qzd6c Qz483 Qz2efa Qz1e Qz95b Qz13b8 Qz2ef Qz7ca Qz1928 Qz1d0 Qza0 Qz32b6 Qz10c0 Qz3296 Qz3012 Qz30e6 Qz1e3 Qzd81 Qz1a68 Qzf Qz1197 Qz15 Qz982 Qz1a0 Qz209 Qz1ae9 Qzaf Qz9b.
Import Qz23a3.
Import Qz34ef Qz34f1 Qz34f2 Qz13e2 Qz363.
Import Qz34d3 Qz34e6 Qz34d2 Qz34e7 Qz3206 Qz190f Qz1847 Qzd7d Qzd80.
Import Qz26 Qz329b Qz130e Qza01.
Import Qz34e3 Qz34bf Qz34e4 Qz329a Qz487.
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz2388 Qz238a Qz1a70 Qz226a Qz2269 Qzfa9 Qzd77 Qz2093 Qzf1f Qz12c Qzd Qzf81 Qz2f24 Qzfa6 Qz2f3f Qz2f26 Qz2f25 Qz13e3 Qz1b30 Qz45e Qz200 Qz96 Qz136 Qz2da Qz11e8 Qz36a Qz490 Qzfc5 Qzd6c Qz2f40 Qz483 Qz2efa Qz2ef7 Qz1f40 Qz1e Qz95b Qz986 Qz13b8 Qzf9d Qz2091 Qz2ef Qz7ca Qz1928 Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qz3297 Qz3299 Qz3296 Qz30d2 Qz30d7 Qz30e6 Qz279 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qzf85 Qz2092 Qz209b Qz2090 Qz1ae9 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_paid_handler input ctxt s0 k lower (s u h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet (stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
under_output start frame_dispatch_call s ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
placed_frame_buffer s ev ->guest_arenas s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout s ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall b len,sel b len ->X b len) ->
(forall en mid,
reached frame_dispatch_call s begin_generic en ->lower<=clock mid ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys en en bs tx msg fence first ->paid_layout_entry en mid rec ->
executing_stack_state en ev rec ->guest_arenas en ->log_between en ev rec ->
Layout en ->G en ->G mid /\driver_stack_placed mid) ->
G t /\driver_stack_placed t.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms (_ & _ & Chain) N Inv Buf Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ Journal InX Push.
pose proof Origin as(out & O & Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Ah:guest_arenas h)by(change(guest_arenas(state_frame h));rewrite Eq;exact Arena).
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Body Run))as Time.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Kind:f0=guestFn_op_callcode \/f0=guestFn_op_call)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(registered_paid_setup cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel
D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap (proj1 Inv) Buf Ah Arena Incl Room
(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia) ltac:(lia) Eq Seed) Init RM Lay Links W1 W2 Targ InX)as Prefix.
refine(registered_paid_exit cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room input ctxt s0 k lower s h t f0 r ev rec ws kb X D Site Hit U P Time ltac:(tauto) Eq Run Flow Ms Fr Gap (proj1 Inv) _ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank & Q & R & L);exact(conj Bank(conj Q R)).
- intros pre v en mid val E (tgt & Path0) Data0 Ret Reach Act Same0 Call End Args Live (Q & Reg).
pose proof(proj2(proj2(proj2(Prefix pre None E I))))as LogEq.
pose proof(eq_trans Data0(eq_sym Same0))as Data.
pose proof Live as((Ex & Obs) & _).
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Ex)as St.
assert(Log:log_between en ev rec).
{ intros p Cell;apply(log_between_packet s ev rec (proj1(proj1(proj2 Inv))) p).
change(gas_cell s ev 88=panSem.Word p). rewrite <-(f_equal(fun x=>gas_cell x ev 88)Eq:gas_cell h ev 88=gas_cell s ev 88),<-LogEq.
unfold gas_cell;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:current_chain en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(transport_spill_links s en ev rec _ _ Chain (proj1(nested_link_cells _ _ _ _ _ N))).
intros q W;rewrite <-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(Ga:guest_arenas en).
{ unfold guest_arenas,arena_pointers;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj2(proj2 Live)). }
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
destruct(registered_sender_tables input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap (proj1 Inv) Arena Lay Links W1 W2 Buf RM Targ Journal h Hit Eq pre E (proj2(proj1 Reg)))as(Tables & LogName & Key).
assert(Knd:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Eq:globals h=globals s);exact(proj1(proj1(proj1 Inv)))).
destruct(paid_keys_from_path h pre v en ev f0 tgt bs tx msg fence first Knd (path_mapped _ _ _ _ Ms Hit) Fr Ev Path0 Data0 Args Key)
as(sender & recipient & From & To & Sender & Recipient).
pose proof(eq_trans Same0(eq_sym Data0))as Same.
destruct(evaluate_invariants _ _ _ _ E)as(D0 & _ & B & _).
assert(Pass:forall addr,readable_key bs tx msg fence first pre addr ->readable_key bs tx msg fence first en addr).
{ intros addr [K|K];[now left|right].
refine(created_key_keep pre en bs tx msg fence first addr _ K).
intros other R.
refine(runtime_tables_heap_frame pre en bs tx msg fence first other R _ _ _ _).
- rewrite D0;exact(reached_domain _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
assert(Ien:indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first).
{ refine(indexed_transfer_tables_same_data pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
- rewrite D0;exact(reached_domain _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach). }
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(now rewrite(f_equal snd Same:globals en=globals pre)).
assert(Keys:readable_paid_keys en en bs tx msg fence first).
{ exists sender,recipient;exact(conj From(conj To(conj (Pass sender Sender)(Pass recipient Recipient)))). }
assert(Heap:operand_heap pre en).
{ refine(conj(f_equal snd Same)(conj _(conj _ _))).
- rewrite D0;exact(reached_domain _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst Same:memory en=memory pre). }
refine(Push en mid At (N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Call)) Call Ien Jen Keys _ St Ga Log
(pinned_operand cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia) ltac:(lia) Heap Q)
(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre en
(mapped_preserved _ _ _ _ E (path_mapped _ _ _ _ Ms Hit)) Heap Reg)).
refine(paid_layout_opening en en mid ev rec tail root stack (path_mapped _ _ _ _ Ms At) Ga eq_refl Fr Gap St Cs N Log _ Call).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
exact(conj Ien(conj Jen(conj From(conj To(conj (Pass sender Sender)(Pass recipient Recipient)))))).
Qed.
End TrackCache.
End Qz3504.

Module Qz3505.
Import Qz23a3.
Import Qz34ef Qz34f1 Qz34f2 Qz13e2 Qz363.
Import Qz34d3 Qz34e6 Qz34d2 Qz34e7 Qz3206 Qz190f Qz1847 Qzd7d Qzd80.
Import Qz26 Qz329b Qz130e Qza01.
Import Qz34e3 Qz34bf Qz34e4 Qz329a Qz487.
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz2388 Qz238a Qz1a70 Qz226a Qz2269 Qzfa9 Qzd77 Qz2093 Qzf1f Qz12c Qzd Qzf81 Qz2f24 Qzfa6 Qz2f3f Qz2f26 Qz2f25 Qz13e3 Qz1b30 Qz45e Qz200 Qz96 Qz136 Qz2da Qz11e8 Qz36a Qz490 Qzfc5 Qzd6c Qz2f40 Qz483 Qz2efa Qz2ef7 Qz1f40 Qz1e Qz95b Qz986 Qz13b8 Qzf9d Qz2091 Qz2ef Qz7ca Qz1928 Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qz3297 Qz3299 Qz3296 Qz30d2 Qz30d7 Qz30e6 Qz279 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qzf85 Qz2092 Qz209b Qz2090 Qz1ae9 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_quiet_handler input ctxt s0 k lower (s u h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet (stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
under_output start frame_dispatch_call s ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
placed_frame_buffer s ev ->guest_arenas s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout s ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
G t /\driver_stack_placed t.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms (_ & _ & Chain) N Inv Buf Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2.
pose proof Origin as(out & O & Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Ah:guest_arenas h)by(change(guest_arenas(state_frame h));rewrite Eq;exact Arena).
assert(Bh:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Body Run))as Time.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(registered_quiet_setup cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel
D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap (proj1 Inv) Bh Ah Arena Incl Room
(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia) ltac:(lia) Eq Seed) Init RM Lay Links W1 W2)as Prefix.
refine(registered_quiet_exit cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room input ctxt s0 k lower s h t f0 r ev rec ws kb X D Site Hit U P Time Kind Eq Run Flow Ms Fr Gap (proj1 Inv) _ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank & Q & R & L);exact(conj Bank(conj(conj Q R)L)).
- intros pre en mid E Data At Args Launch Live (Q & Reg) LogEq Ret Fin.
pose proof Live as((Ex & Obs) & _).
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Ex)as St.
assert(Log:log_between en ev rec).
{ intros p Cell;apply(log_between_packet s ev rec (proj1(proj1(proj2 Inv))) p).
change(gas_cell s ev 88=panSem.Word p). rewrite <-(f_equal(fun x=>gas_cell x ev 88)Eq:gas_cell h ev 88=gas_cell s ev 88),<-LogEq.
unfold gas_cell;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:current_chain en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(transport_spill_links s en ev rec _ _ Chain (proj1(nested_link_cells _ _ _ _ _ N))).
intros q W;rewrite <-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
exact(registered_quiet_push cacheTag input ctxt s0 k op h pre en mid ev rec root stack tail bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel D (reached_trans _ _ _ _ _ _ Site Hit) Op E Data At Args Launch Live Fr Gap Log Cs N (proj1 Work) ltac:(lia) (fun b len W=>Cover b len (or_introl W)) Q Reg).
Qed.
End TrackCache.
End Qz3505.

Module Qz3506.
Import Qz1a0.
Import Qz3342.
Import Qz341a Qz34ba Qz338d Qz3302 Qz34bc Qz18bb Qz18b3 Qz1f3f Qzf0e Qz1f46 Qz20ed Qz224c Qz1aef Qz13fa Qz257 Qz13fc Qzd7d Qz136.
Import asm.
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
Import Qz1d87 Qz224e Qz21b0 Qz21a9 Qzd77 Qz12c Qzd Qzb Qzda6 Qz96 Qzd6c Qz1e Qz13b8 Qz2ef Qz30f Qz1d0 Qz31e6 Qz1a87 Qzf Qza12 Qz1029 Qz9b.
Import Qz326f Qz33ec Qz30e6 Qz21de Qzf20 Qzd80 Qz1c13 Qz18d2 Qz1abe Qz819.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step x:=(store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Context (cell dir:word 64)(floor:N)(packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun u:state 64 F=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u.
Let Reads:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=F).
Lemma registered_destruct_warm (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
(forall p len,message_table_regions bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->
(forall p len,X p len ->owns p len) ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz1d0.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->G x ->Reads x ->startup_stack x ev rec ->
Step z /\G z /\Reads z /\startup_stack z ev rec.
Proof.
intros Sub Incl M B At Here En Run Old Reg Rx Stack.
destruct(history_destruction_warm o bs pl rows n bo arr tx log buf msg fence first kb ws X Before After
h x z root stack ev rec tail l a b site args body ls rt v M B At Here En Run Old)as(Post & Keep).
split;[exact Post|].
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
assert(Key:has_word y(strlit "addr")(ev+n2w 240)%w)by reflexivity.

assert(BsO:owns bs 80)by(apply Sub;left;left;left;split;reflexivity).
assert(TxO:owns tx 72)by(apply Sub;left;right;split;reflexivity).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
destruct(registered_address bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y z ev a hp _ v Fr Mx Act S168 Row Hp Lim Key Run S152 Hi
ltac:(now rewrite Bytes) BsO TxO FenceO (warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns x y eq_refl (conj(proj1 Reg)(conj(proj2 Reg)(covered_incl x dir _ _ X owns Incl Rx)))))as(Rz & Lz & _).
split;[exact(conj Rz Lz)|].
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) X y z Mx (covered_same _ _ _ _ x y eq_refl Rx) _ Dom Byte _ _ _).
+ intros q H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(checked_success_heap_growth (function_body guestFn_warm_address) y z hp (Some(panSem.Return v))
ltac:(vm_compute;reflexivity) Mx Hp Al Lim Run Logic.I)as(top & Pt & _ & Grow & _).
exists top;auto.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_warm_address,y)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_warm_address,y)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ intros p len O _ _ q Cell;exact(Keep p len q O Cell).
- refine(startup_stack_above y z ev rec scratchStart Fr Pf _
(Qz20ed.warm_address_above y z ev a hp _ v Fr Mx Act S168 Row Hp Lim Key Run) (startup_stack_data x y ev rec eq_refl Stack)).
intros k In.
destruct(warm_address_event y z ev a _ v Fr Mx Act S168 Key Run)
as[Same|(entry & fin & ret & Start & End & T & K & V & SetCall)].
+ now rewrite(f_equal (@globals 64 _) Same:globals z=globals y).
+ rewrite(f_equal (@globals 64 _) End:globals z=globals fin).
assert(C:code entry=guest_table)by exact(eq_trans(f_equal (@code 64 _) Start)(proj1 Mx)).
rewrite(htab_set_frame_keys entry fin _ C SetCall k In).
now rewrite(f_equal (@globals 64 _) Start:globals entry=globals y).
Qed.
End Warm.
End Qz3506.

Module Qz3507.
Import Qz13b8.
Import Qz341c Qz1f3f.

Import Qzd81.
Import Qz341b Qz214a.
Import Qz34cc Qz3342 Qz3302 Qzc8c Qz13fa Qz257 Qz13fc Qz1a0 Qz1eda Qz161d.
Import Qz2448 Qz249b Qz2f01 Qz13eb Qz45e Qz200 Qz136 Qz1ccf Qz1ccc Qz26 Qz11a8 Qz1c07 Qz2ef2 Qz1e Qz95b Qzfa Qz2ef Qz2f2a Qz2f00 Qz2f29 Qz7ca Qz1d0 Qza1 Qz33e9 Qz2e8e Qz2e91 Qz1e3 Qzf20 Qzf Qz819 Qz1d85 Qz2fab Qz15 Qz9b.
Import Qz34c6 Qz34c7 Qz34c8 Qz3206 Qzd80 Qzd7d Qzd77 Qz18bb Qz18b3 Qz1847 Qz34bc Qz2ea6 Qz13fd Qz13fe Qza01 Qz265b Qzf0e Qz483 Qz190f Qza0 Qz13e3.

Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz1d87 Qz22cc Qz24d6 Qz2276 Qz2448 Qz1a70 Qz10bb Qzd77 Qzd Qzb Qz45e Qz200 Qz26 Qzd6c Qz11a8 Qz1e Qze13 Qz1abf Qz1abb Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qz31e6 Qz31d8 Qz205c Qz1e3 Qzf Qz1029 Qz15.
Import Qz326e Qz33e9 Qz2ffc Qz3033 Qz30e6 Qz1abe Qzf20 Qz1ccd.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem registered_destruction_getter input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet (stop:word 64)(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached Qz15.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz1d0.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
under_output start main sys ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
C x ->G x ->R x ->startup_stack x ev rec ->C z /\G z /\R z /\startup_stack z ev rec.

Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound G R (out & Init & Origin) Nib Sp Pl Bounds GapKey Room Cover Old Reg Covered Stack.
destruct(history_destruction_getter input ctxt s0 k sys h x z o root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old)as(Post & Keep).
split;[exact Post|].
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(readable_getter_inputs input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D (reached_trans _ _ _ _ _ _ Sys Hit) U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:has_word y(strlit "addr")key)by reflexivity.

pose proof Bounds as(_ & JB & BA & AT & AF).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Visit.
assert(O:under_output start (function_body guestFn_get_account) y)
by(exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Origin Path))).
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as Gy.
assert(K:readable_key bs tx msg fence first y key).
{ destruct Key as[Sep|New];[now left|right]. exact(created_key_keep x y _ _ _ _ _ _ (preserve_reservations_frame x y _ _ _ _ _ eq_refl) New). }
split.
- destruct K as[Sep|Created].
+ refine(linked_getter_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key
D U P Nib Sp Pl ltac:(lia) ltac:(lia) O Visit Run Bound Room Cover A _ (proj1 Gy)(proj2 Gy)).
intros call dst Rc Lc Slot.
exact(separated_account_query call bs pl rows n bo arr tx log builder msg fence first dst key
(runtime_subset call bs tx msg fence first _ owns Rc (fun p len H=>Cover p len(or_introl H))) Lc GapKey Slot Sep).
+ exact(created_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key
D U P Nib Sp Pl ltac:(lia) ltac:(lia) O Visit Run Bound Room Cover A Created (proj1 Gy)(proj2 Gy)).
- split.
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) X x z Mx Covered _ Dom Byte _ _ _).
* intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(returning_marked_heap_floor (function_body guestFn_get_account) y z (w2n hp) _ (proj1 Mx)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_get_account,y)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_get_account,y)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
* intros base len Own High _ watch Cell;apply Keep;split;[unfold contained_word in Cell;lia|exists base,len;auto].
+ destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
pose proof Stack as(_ & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Ptr & _ & _ & _ & Top).
pose proof(proj1 I)as Live.
pose proof(proj2(proj2 I))as Reads.
pose proof(readable_key_reads bs tx msg fence first y key K Reads)as Query.
assert(Phase:readable_phase true y tx key).
{ destruct Query as[[L|H]|[R0 _]].
- left;right;exact(indexed_low_read y bs pl rows n bo arr tx log builder msg fence first key Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R0. }
refine(startup_stack_above y z ev rec (w2n ev) Fr (N.le_refl _) _ _ (startup_stack_data x y ev rec eq_refl Stack)).
* intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
-- exact(get_account_frame_keys y z _ (proj1 Mx) Run _ (or_introl eq_refl)).
-- exact(get_account_frame_keys y z _ (proj1 Mx) Run _ (or_intror(or_introl eq_refl))).
-- exact(get_account_frame_keys y z _ (proj1 Mx) Run _ (or_intror(or_intror(or_introl eq_refl)))).
-- exact(get_account_frame_keys y z _ (proj1 Mx) Run _ (or_intror(or_intror(or_intror eq_refl)))).
-- pose proof(get_account_returns_scratch y z sp v Mx Ptr Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Ptr].
* intros q Big;exact(readable_account_high input ctxt s0 k y z v q sp lower bs pl rows n bo arr tx log builder msg fence first
D Visit Live key Phase A Ptr ltac:(lia) (N.le_trans _ _ _ (proj1 Fr)Big) U P Run Bound).
Qed.
End Qz3507.

Module Qz3508.
Import Qz13b8.
Import Qz341c Qz1f3f.

Import Qzd81.
Import Qz341b Qz214a.
Import Qz34cc Qz3342 Qz3302 Qzc8c Qz13fa Qz257 Qz13fc Qz1a0 Qz1eda Qz161d.
Import Qz2448 Qz249b Qz2f01 Qz13eb Qz45e Qz200 Qz136 Qz1ccf Qz1ccc Qz26 Qz11a8 Qz1c07 Qz2ef2 Qz1e Qz95b Qzfa Qz2ef Qz2f2a Qz2f00 Qz2f29 Qz7ca Qz1d0 Qza1 Qz33e9 Qz2e8e Qz2e91 Qz1e3 Qzf20 Qzf Qz819 Qz1d85 Qz2fab Qz15 Qz9b.
Import Qz34c6 Qz34c7 Qz34c8 Qz3206 Qzd80 Qzd7d Qzd77 Qz18bb Qz18b3 Qz1847 Qz34bc Qz2ea6 Qz13fd Qz13fe Qza01 Qz265b Qzf0e Qz483 Qz190f Qza0 Qz13e3.

Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz1d87 Qz22cc Qz24d6 Qz2276 Qz2448 Qz1a70 Qz10bb Qzd77 Qzd Qzb Qz45e Qz200 Qz26 Qzd6c Qz11a8 Qz1e Qze13 Qz1abf Qz1abb Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qz31e6 Qz31d8 Qz205c Qz1e3 Qzf Qz1029 Qz15.
Import Qz326e Qz33e9 Qz2ffc Qz3033 Qz30e6 Qz1abe Qzf20 Qz1ccd.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Import Qz1e81 Qz1d87 Qz2585 Qz2452 Qz2285 Qz24d8 Qz2448 Qz1a70 Qz10bb Qz1518 Qzd6e Qzd77 Qzd Qz257 Qzb Qz45f Qz45e Qz200 Qz342 Qz26 Qz9af Qz1eda Qzd6c Qzd1b Qzd02 Qz9b0 Qz1e Qze13 Qz2ef Qz7ca Qz9fa Qz1dd Qz1dcb Qz1d0 Qz130e Qza0 Qz30f Qza1 Qz31e6 Qz3270 Qz327b Qz1e3 Qzf Qz1197 Qz1029 Qz15 Qza01 Qz84f.
Import Qz2587.
Import Qz3418 Qz30e6 Qz1cd5 Qz819 Qzf20 Qza12 Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).

Import Qz3419 Qz34df Qz24de Qz2245 Qz2e00 Qza12 Qz788.
Theorem registered_destruction_transfer input ctxt initial k kb ws (X:word 64->N->Prop) cell dir floor packet stop (owns:word 64->N->Prop) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces boot ws ->
reached Qz15.entry_call boot main s ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
creation_journal_names s log ->startup_stack s ev rec ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
under_output boot main s ->input_nibble_order boot pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
G x ->R x ->startup_stack x ev rec ->
Qz1d0.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z /\startup_stack z ev rec.
Proof.
intros D boot main builder Work Sys U P Before After M Fetch B Loc Order Floor Time Init (Journal & Cap) AtStart G R (out & Out & Origin) Nib Sp Pl Bounds GapKey Room Cover.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
pose proof Bounds as(_ & JB & BA & AT & AF).
assert(Words:forall base len watch,X base len ->contained_word base len watch ->
w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch).
{ intros base len watch O C Above End.
exact(history_destruction_transfer input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work O C ltac:(lia) ltac:(destruct C;lia) Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split.
{ destruct Covered as(hp & parts & records & zones & index & H & Seed & Read).
destruct(Read (table_address index) 88 (or_intror(or_introl(conj eq_refl eq_refl))))as(O & Lo & Hi).
exact(proj1(Words _ _ (table_address index) O ltac:(unfold contained_word;lia) Lo Hi)). }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(indexed_transfer_tables_same_data s h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Init)as Ih.
destruct(readable_move_input input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq (bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")after_init_name opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ (proj1 Mh) Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
assert(Cx:FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity))).
{ assert(Keep:keeps_key(strlit "journal_cap")after_init_name opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj2 journal_globals_fixed)) _ _ _ _ (proj1 Mh) Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal_cap"))Eq)Cap). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate Read].
assert(Fn:FLOOKUP guest_table(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Seg.
pose proof(reached_trans _ _ _ _ _ _ Sys Seg)as Visit.
pose proof(readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR)as Sy.
split.
{ pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as Gy.
exact(destruct_move_registered input ctxt initial k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key (ev+n2w 240)%w
D U P Nib Sp Pl ltac:(lia) ltac:(lia) (ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ Origin Seg))) Visit Room Cover
eq_refl eq_refl Sy RR (conj Jx Cx) Bounds GapKey (proj1 Gy) Call Bound (proj2 Gy)). }
split.
+ destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) X x z Mx Covered _ Dom Byte _ _ _).
* intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(returning_marked_heap_floor (function_body guestFn_move_ether) y z (w2n hp) _ (proj1 Mx)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Call)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_move_ether,y)(proj1 Mx) _ _ _ Call);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_move_ether,y)(proj1 Mx) _ _ _ Call);vm_compute;reflexivity.
* intros base len Own High End watch Cell;exact(proj2(Words base len watch Own Cell High End)).
+ destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
pose proof Stack as(_ & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Ptr & _).
pose proof AtStart as(_ & _ & _ & b0 & ht0 & cap0 & fp0 & sp0 & _ & _ & _ & _ & _ & _ & _ & P0 & F0 & _ & Le & Top).
destruct(readable_move_records input ctxt initial k lower y v z bs pl rows n bo arr tx log builder msg fence first key (ev+n2w 240)%w
D U P Visit Call Bound (indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl Sy RR)as(_ & _ & _ & _ & High).
refine(startup_stack_above y z ev rec (w2n ev) Fr (N.le_refl _) _ _ (startup_stack_data x y ev rec eq_refl Stack)).
* intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];try (apply(move_start_keys y z _ (proj1 Mx) Call);cbn[move_keys List.map List.In];tauto).
transitivity(Some(ValWord sp));[exact(move_start_scratch y z sp v Mx Ptr Call)|symmetry;exact Ptr].
* intros q Big;pose proof(N.le_trans _ _ _ (proj1 Fr)Big)as Hi.
refine(High q Hi (destruct_witness_cell input ctxt initial k h q lower D U P (reached_trans _ _ _ _ _ _ Sys Hit) Hi _ move y z _ Into Call Bound)).
rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exists fp0,sp0;repeat split;try assumption;lia.
Qed.
End Qz3508.

Module Qz3509.
Import Qz13fc Qz14fd.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3342.
Theorem registered_destruct_cells {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm sel:
mapped s ->owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
caller_table_links s ->covered_reads dir (w2n arr+128) (w2n tx) sel s ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a) ->
(forall a,w2n a+8<=w2n tx ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links t /\covered_reads dir (w2n arr+128) (w2n tx) sel t.
Proof.
intros M Layout (_ & Cat) Links C0 End Al Grow Keys Dom Byte Keep Low.
pose proof C0 as(h & parts & records & zones & ix & Ptr & Frozen & Span).
pose proof Layout as(H & _ & _ & _ & Fit & _ & _ & _ & Bs & Ts & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep.
destruct C as[B|[T|[MsgCell|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- split.
+ refine(keep_lookup_rows s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;now apply Keep.
+ refine(frozen_cold_catalog s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm
(w2n tx) parts records zones ix M Cat Layout Cold End (proj1 Grow) (Keys _ _) (Keys _ _) Dom Byte Frozen _).
* cbn;tauto.
* cbn;tauto.
* intros b len P a C;apply Low;pose proof(Span b len P)as(_ & _ & Hi).
unfold contained_word in C;lia.
- split;[exact(payment_cold_growth s t bs tx msg fence first hp top old fresh warm owns Layout Cold End (proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts) Dom Byte Links)|].
refine(covered_band dir tx (w2n arr+128) sel s t M C0 _ Dom Byte (Keys _ _) (Keys _ _) _).
+ intros h0 P0;unfold heap_ptr_at in H,P0;rewrite H in P0;injection P0 as <-;exists top;exact(conj End(proj1 Grow)).
+ cbn;tauto.
+ cbn;tauto.
+ intros base len Own High Hi watch Cell;apply Low;unfold contained_word in Cell;lia.
Qed.
End Qz3509.

Module Qz350a.
Import Qz3509.
Import Qz13fc Qz14fd.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.

Import Qz3344 Qz3342 Qz34bc Qz341f Qz22a8 Qz2242 Qzf0e Qz1f3f Qz2836.
Import Qz1cd1 Qz1cd5 Qz2580 Qz259c Qz2236 Qz2200 Qz259d Qz259e Qz259b Qz20d4 Qz21ce Qz24be Qz1f5d Qzd77 Qz12c Qzd Qz257 Qz258 Qz136 Qz1b20 Qzd9f Qzd6c Qz1210 Qz1e Qz2ef Qz1d0 Qz1a68 Qzf Qz819 Qz15 Qz1a0.
Import Qz96 Qz1a6c Qz1a75 Qz2202 Qz13fc Qz19b9 Qz118b Qz19c8.
Import Qz2726 Qz1a82.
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
Import Qz1d87 Qz2241 Qz227b Qz259a Qz2246 Qz24e0 Qz2448 Qz1a70 Qz1f6b Qz10bb Qzd77 Qz12c Qzd Qz257 Qz37d Qz45e Qz1f6e Qz200 Qz1b20 Qzd9f Qz26 Qzd6c Qz1e Qze13 Qz13b8 Qz2ef Qz7ca Qz1d0 Qz31e6 Qz3270 Qz3272 Qz1e3 Qzf Qz819 Qz1197 Qza12 Qz1029 Qz15.
Import Qz3273 Qz30e6 Qz2202 Qz259b Qz24e8 Qza0 Qz30f Qzf20 Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem registered_destruction_emit input ctxt initial k kb ws X cell dir floor packet (stop:word 64) (owns:word 64->N->Prop) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->

reached Qz15.entry_call boot main s ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
(forall p len,message_table_regions bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
G x ->R x ->startup_stack x ev rec ->
Qz1d0.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z /\startup_stack z ev rec.
Proof.
intros D boot main builder Res R0 Incl Sys U P Before After M Fetch B Loc Order Floor Time Init Journal G R Cover.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
assert(Words:forall watch,w2n watch+8<=w2n tx ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch).
{ intros watch End;exact(history_destruction_emit input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl End Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split;[exact(proj1(Words bs ltac:(lia)))|].
pose proof(reached_root frame_dispatch_call s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
pose proof(readable_emit_branch_covered input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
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

pose proof(emit_relocation_step input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.

pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into))as Visit.
assert(Pre:preserves_reservations s y bs tx msg fence first).
{ intros X0 RT;exact(preserve_reservations_frame x y _ _ _ _ _ eq_refl X0 (proj1(Rel X0 RT))). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as ((Runtime & Cat) & Links).
destruct Runtime as(hp & old & fresh & warm & Layout).
pose proof Layout as(H & Align & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tr & Wm & Gr & ND & Bounds).
assert(Lay:runtime_lookup_layout y bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(conj H(conj Align(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tr(conj Wm _))))))))))))).
split;[split;[|exact(proj2 Gr)]|split;[exact ND|intros p len O;exact(Bounds p len(Cover p len O))]].
intros r I;destruct(proj1 Gr r I)as(Ready & Apart).
exact(conj Ready(fun b1 len p bytes O=>Apart b1 len p bytes(Cover b1 len O))). }
destruct(transfer_log_frontier y z _ hp v (or_introl eq_refl) Mx H Align Lim Call)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals z)key=FLOOKUP(globals y)key).
{ intros key [<-|[<-|[<-|[<-|[]]]]];lazymatch goal with |- FLOOKUP _ ?key=_ =>
exact(full_globals_sound _ _ (preserves_key_sound key 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) y z _ (proj1 Mx) Call) end. }
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory z a=memory y a).
{ intros a0 Cell;exact(emitter_lookup_word input ctxt initial k s y z ev rec l hp v a0 bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M0 Visit Fr Ev Ex Packet Slot Header After Res Pre Lay (or_introl Cell) Call). }
destruct(registered_destruct_cells y z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) hp top old fresh warm X
Mx Layout (proj1(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg))
Links (covered_same dir (w2n arr+128) (w2n tx) X x y eq_refl Covered) Pt Al Span Keys Dom Byte Keep
(fun p H0=>proj2(Words p H0)))as(Gz & Lz & Rz).
split;[exact(conj Gz Lz)|split;[exact Rz|]].
- refine(startup_stack_above y z ev rec (w2n ev) Fr (N.le_refl _) _ _ (startup_stack_data x y ev rec eq_refl Stack)).
+ intros key [<-|[<-|[<-|[<-|[<-|[]]]]]];lazymatch goal with |- FLOOKUP _ ?key=_ =>
exact(full_globals_sound _ _ (preserves_key_sound key 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) y z _ (proj1 Mx) Call) end.
+ intros a0 Above;exact(emitter_band_word input ctxt initial k y z ev hp v a0 D M0 Visit Fr Ex H Lim
(or_intror(N.le_trans _ _ _ (proj1 Fr)Above)) (upper_vector_frame s x ev rec a0 Packet Fr Header Above) Call).
Qed.
End Qz350a.

Module Qz350b.
Import Qz13fc.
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
Import Qz2239 Qz227f Qz2241 Qz1a70 Qz24e8 Qz18c3 Qz1b0d Qz1038 Qz309 Qz12c Qzd Qzb Qz1b14 Qz1b03 Qz1b06 Qz1acd Qz1add Qz37d Qz170b Qz96 Qz136 Qz1b20 Qzd9f Qz1c45 Qz1c2e Qz1e Qz7f2 Qz2ef Qz36b Qz30f Qz1d0 Qz1ba7 Qz1b21 Qz19ce Qzf Qz1acb Qz7f5 Qz1029 Qz190 Qz12b Qz1a0 Qz1e2 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz24e9 Qz3509 Qzf0e Qz1f3f Qz3302 Qz18bb Qz18b3 Qz2836 Qz257 Qz258 Qzd74 Qzd9f.
Import ListNotations.
Theorem registered_deletion_step {F}(s x t:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key value ret pl rows n bo arr log buf cell dir floor owns packet bytes sel:
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
gas_cell s ev 136=Word tab ->scratch_table_order tab ok on oo ev stride oc ->
deletion_ready s tab ok on oo oc size stride ->
w2n rec+104<=w2n oo ->Qz2239.covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall a,bounded_deletion_cell s tab a ->memory x a=memory s a) ->
mapped x ->heap_in_range x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->
preserves_reservations s x bs tx msg fence first ->
(forall a,w2n a+8<=w2n tx ->memory t a=memory x a) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u in
let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=F) in
frame_record ev ->G x ->Read x ->startup_stack x ev rec ->G t /\Read t /\startup_stack t ev rec.
Proof.
intros Res H Msg Tx Pub Order R BoundRec Step Dom Keep M (h & P & Lo & Max & A) T K V Run.
destruct(Step hp H)as(z & Z & Le & Cover).
pose proof(heap_fold x h z P Z)as Id;subst z.
assert(Rx:deletion_ready x tab ok on oo oc size stride).
{ apply(bounded_deletion_frame s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q & Q & Bound & _);pose proof(heap_fold s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ Bound Le)Max)). }
destruct(setter_keeps_frontier (w2n h)x t _ M (ex_intro _ h(conj P(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(setter_keeps_heap_alignment x t _ M (ex_intro _ h(conj P A))Run Logic.I)as(q & Q & Al);rewrite Pt in Q;injection Q as <-.
intros Pre Low G Read Fr ((Tables & Cat) & Links) C0 Stack.
pose proof Tables as(h0 & old & fresh & warm & Layout).
pose proof(heap_fold x h h0 P (proj1 Layout))as Eq0;subst h0.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Keys:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)nm=FLOOKUP(globals x)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];lazymatch goal with |- FLOOKUP _ ?name=_ =>
exact(full_globals_sound _ _ (preserves_key_sound name 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) x t _ (proj1 M) Run) end. }
assert(Post:registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links t /\Read t).
{ refine(registered_destruct_cells x t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes h top old fresh warm sel
M Layout (conj Tables Cat) Links C0 Pt Al (conj More Cap) Keys D Byte _ Low).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & W & Gr & _).
intros a A0.
assert(Fz:frozen_lookup x h bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(frozen_lookup_below x h bs tx msg fence first owns Tables P a Fz)as Bound.
apply(deletion_step_low x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->gas_cell x tab off=gas_cell s tab off).
{ intros off Small;unfold gas_cell;apply Keep;left.
pose proof Order as(_ & _ & _ & _ & Room);pose proof(w2n_lt ev).
rewrite frame_slot_offset by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
exact(deletion_reserved_clear s x h owns ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a
Res H Pub Order R (N.le_trans _ _ _ Bound Max) Pre Fz keys nodes ord cap A1 A2 A3 A4 Small).
}
destruct Post as(Reg & L & New).
split;[exact(conj Reg L)|split;[exact New|]].
refine(startup_stack_above x t ev rec (w2n ev) Fr (N.le_refl _) _ _ Stack).
- intros nm [<-|[<-|[<-|[<-|[<-|[]]]]]];lazymatch goal with |- FLOOKUP _ ?name=_ =>
exact(full_globals_sound _ _ (preserves_key_sound name 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) x t _ (proj1 M) Run) end.
- intros p Big;refine(deletion_step_keep x t tab ok on oo key p oc size stride value ret Rx M T K V Run (N.le_trans _ _ _ (proj1 Fr)Big) _).
destruct Order as(Floor & O & N & Kt & Tab);unfold table_apart,seg_apart;lia.
Qed.
End Qz350b.

Module Qz350c.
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
Import Qz2239 Qz227f Qz2241 Qz1a70 Qz24e8 Qz18c3 Qz1b0d Qz1038 Qz309 Qz12c Qzd Qzb Qz1b14 Qz1b03 Qz1b06 Qz1acd Qz1add Qz37d Qz170b Qz96 Qz136 Qz1b20 Qzd9f Qz1c45 Qz1c2e Qz1e Qz7f2 Qz2ef Qz36b Qz30f Qz1d0 Qz1ba7 Qz1b21 Qz19ce Qzf Qz1acb Qz7f5 Qz1029 Qz190 Qz12b Qz1a0 Qz1e2 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz350b Qzf0e Qz3302 Qz18bb Qz18b3 Qz34bc Qz341e.
Import Qz1d87 Qz227c Qz2241 Qz227b Qz259a Qz2246 Qz24e0 Qz24e2 Qz2448 Qz1a70 Qz1f6b Qz24e8 Qz10bb Qzd77 Qz12c Qzd Qz257 Qz37d Qz45e Qz1f6e Qz200 Qz1b20 Qzd9f Qz26 Qz2eed Qzd6c Qz1e Qze13 Qz13b8 Qz2ef Qz7ca Qz1d0 Qz326c Qz3270 Qz1e3 Qz1a68 Qzf Qz819 Qz1197 Qza12 Qz1029 Qz15.
Import Qz341d Qz30e6 Qz24e9 Qz31e6 Qza0 Qz30f Qzf20 Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem registered_deletion_call(s h x t:S)ev rec tail bs tx msg fence first hp site args body ls rt ret pl rows n bo arr log buf cell dir floor owns packet (stop:word 64) sel:
mapped h ->active_child h ev ->frame_record ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->
Qz2239.covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz1d0.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
preserves_reservations s x bs tx msg fence first ->
(forall a,w2n a+8<=w2n tx ->memory t a=memory x a) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) /\caller_table_links u in
let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
G x ->Read x ->startup_stack x ev rec ->G t /\Read t /\startup_stack t ev rec.
Proof.
intros M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz1038.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.
intros Pre Low G Read Reg Covered Stack.
exact(registered_deletion_step s y t ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key (Word val) ret
pl rows n bo arr log buf cell dir floor owns packet (w2n stop-w2n packet) sel
Res H Msg Tx Pub Order R BoundRec Sy Dom (fun a D=>Keep tab Pub a (or_intror(or_intror D))) Mu Heap T K V Run
(preserve_reservations_trans s x y _ _ _ _ _ Pre (preserve_reservations_frame x y _ _ _ _ _ eq_refl)) Low Fr
(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)
(covered_same dir (w2n arr+128) (w2n tx) sel x y eq_refl Covered)(startup_stack_data x y ev rec eq_refl Stack)).
Qed.

Theorem registered_destruction_deletion input ctxt initial k kb ws X cell dir floor packet (stop:word 64) (owns:word 64->N->Prop) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->

reached Qz15.entry_call boot main s ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
forall h site args x body ls rt v z,reached main s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
G x ->R x ->startup_stack x ev rec ->
Qz1d0.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z /\startup_stack z ev rec.
Proof.
intros D boot main builder Log R0 Incl Sys U P Before After M Fetch B Loc Order Floor Time Init Journal G Read.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
assert(Words:forall watch,w2n watch+8<=w2n tx ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\memory z watch=memory x watch).
{ intros watch End;exact(history_destruction_deletion input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log R0 Incl End Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split;[exact(proj1(Words bs ltac:(lia)))|].
pose proof(reached_root frame_dispatch_call s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:preserves_reservations s x bs tx msg fence first).
{ refine(before_deletion h x site args (fun u=>preserves_reservations s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre own0 Rtmp.
refine(runtime_tables_heap_frame u w bs tx msg fence first own0 (Pre own0 Rtmp) Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path own0 Rtmp.
exact(proj1(emit_relocation_step input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path own0 Rtmp)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(readable_emit_branch_covered input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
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
destruct(indexed_readable_destruct_deletion_input input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.

pose proof(proj1(proj2(proj1(proj2 B))))as Chain.
pose proof(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))as Dom.
exact(registered_deletion_call s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
pl rows n bo arr log buf cell dir floor owns packet stop X
Mh Eh Fr Chain Ptr ltac:(lia) ltac:(lia) Packet Cov Dom Cells Hx At Here En Call Prev (fun p H0=>proj2(Words p H0))
Reg Covered Stack).
Qed.
End Qz350c.

Module Qz350d.
Import Qz2241 Qz1924 Qz1ff Qz4a1 Qz2e8 Qza0 Qz9c Qz96 Qz12c Qz9d.
Import Qz2165 Qz2184 Qz2183 Qzf0e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz505 Qz1d8a Qz2163 Qz2164 Qz10bb Qzd Qz257 Qz37d Qz136 Qz2da Qz483 Qz487 Qz1c45 Qz1974 Qz1e Qz95b Qz959 Qz2ef Qz95a Qza1 Qz30f Qz1d0 Qz1248 Qz1e3 Qzf Qz1029.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Lemma destruct_leaf_stack {F}(h x z:state 64 F) ev rec q r:
code h=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
destruct_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->launch_flow r ->startup_stack x ev rec ->startup_stack z ev rec.
Proof.
intros C Ev (Lo & Hi & _) Check At Run Flow Live.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qza1.read_only Qza0.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r (lreach_code _ _ _ _ C At) Run)as Eq.
exact(startup_stack_data x z ev rec Eq Live).
- destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
refine(sstore_stack_cells_keep x z ev rec (proj2(store_keeps_bindings _ _ _ _ Run)) _ Live).
intros j J;unfold Qz12c.gas_cell.
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro Eq.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
apply(f_equal w2n)in Eq;cbn[List.In]in J.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem destruct_joint_flow {F}(h t:state 64 F) ev rec (P:state 64 F->Prop) r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,mapped x ->operand_heap x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->startup_stack x ev rec ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z /\startup_stack z ev rec) ->
P h ->startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->P t /\startup_stack t ev rec.
Proof.
intros M Ev Fr Move Write Init Entry Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active L))Ev). }
refine(mapped_lexical_check opcode h (fun u=>P u /\startup_stack u ev rec) destruct_leaf destruct_calls M _ _ _ destruct_checked r t (conj Init Entry) Run _).
- intros x y Mx Eq D B (Px & Sx);split;[|exact(startup_stack_data x y ev rec Eq Sx)]. refine(Move x y Mx _ Px).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L (Px & Sx) Body Flow.
split;[|exact(destruct_leaf_stack h x z ev rec q o (proj1 M)(proj1 Sx)Fr Check L Body Flow Sx)].
exact(Move x z(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))
(destruct_leaf_heap h x z ev q o (proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L (Px & Sx) En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold destruct_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|exact(startup_stack_data x z ev rec Eq Sx)].
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ split;[|exact(sstore_frame_stack x z ev rec f args body ls rt o Mx Fr Sx Gas En Body Flow)].
exact(Move x z Mx(sstore_frame_call x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow)Px).
+ apply bool_decide_spec in Mask;subst f.
split;[exact(Move x z Mx(binding_heap x ev (strlit "to_address_masked") args 0 body ls rt o z eq_refl Mx Fr (Active site x L) En Body Flow)Px)|].
destruct(quiet_call_finishes_as_return x z (strlit "to_address_masked") args body ls rt o (proj1 Mx)
ltac:(vm_compute;reflexivity) En Body Flow)as(v & ->).
assert(Look:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En Look)as ->.
pose proof Fr as(_ & Hi & _);change scratchEnd with 2965299200 in Hi.
destruct(to_address_masked_writes (set_locals ls(dec_clock x)) z ev v (proj1 Mx) (Active site x L)
ltac:(change(dimword 64)with 18446744073709551616;lia) Body)as(G & W).
refine(sstore_stack_cells_keep x z ev rec G _ Sx).
intros j J;unfold Qz12c.gas_cell;apply W;left;cbn[List.In]in J.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))destruct_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qz350d.

Module Qz350e.
Import Qz350d Qz2241.
Import Qzf0e.
Import Qz2ef.
Import Qzd81 Qzd80 Qz34bd.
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
Import Qz24a0 Qz1f2f Qz2118 Qz24ad Qz214d Qz2150 Qz2165 Qz2151 Qz1f2b Qz2172 Qzd77 Qzd Qz37d Qz136 Qzd6c Qz483 Qz1c45 Qz1e Qze13 Qz30f Qz1d0 Qz30e6 Qz31ca Qzf Qz1029 Qza01 Qz84f Qz9b.
Import Qz31cc Qz3249.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import Qz13fd Qz2ea6 Qz322b Qz34be Qz34bc Qz3342 Qz3302 Qzd77 Qz18bb Qz18b3 Qz190f Qzd7d Qz1a0 Qz9b Qza0 Qz819.

Import Qz34b8 Qz192d Qz1a8a Qz1d8a.
Theorem registered_destruct_flow (h t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first kb ws lower r
cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
let I:=fun x=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\G x /\Read x in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->mapped h ->frame_record ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->
lreach opcode h site x ->calls_here site f args ->I x ->startup_stack x ev rec ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z /\startup_stack z ev rec) ->
I h ->startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->I t /\startup_stack t ev rec.
Proof.
intros builder G Read I Sub Room M Fr Before After Writers Init Stack Run Good Time.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 HostMemory.HostMemory,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y /\(Read x -> Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split;[exact(payment_below_heap bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys (fun a Bound=>W a (N.le_trans _ _ _ Bound Max)) Rx)|].
intro C;refine(covered_band dir tx (w2n arr+128) sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q (_ & Eq);apply W;lia. }
assert(Move:forall x y,mapped x ->operand_heap x y ->I x ->I y).
{ intros x y Mx Op (Pre & Rx & C).
pose proof Op as(Gl & D & B & W).
destruct(Older x y Mx D B ltac:(intros;now rewrite Gl) W Rx)as(Ry & Cy).
exact(conj(store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Op Pre)(conj Ry(Cy C))). }
exact(destruct_joint_flow h t ev rec I r lower M (proj1 Stack) Fr Move Writers Init Stack Run Good Time).
Qed.
End Qz350e.

Module Qz350f.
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
Import Qz1d87 Qz2241 Qz227b Qz259a Qz2246 Qz24e0 Qz2448 Qz1a70 Qz1f6b Qz10bb Qzd77 Qz12c Qzd Qz257 Qz37d Qz45e Qz1f6e Qz200 Qz1b20 Qzd9f Qz26 Qzd6c Qz1e Qze13 Qz13b8 Qz2ef Qz7ca Qz1d0 Qz31e6 Qz3270 Qz3272 Qz1e3 Qzf Qz819 Qz1197 Qza12 Qz1029 Qz15.
Import Qz3273 Qz30e6 Qz2202 Qz259b Qz24e8 Qza0 Qz30f Qzf20 Qz1a0.
Import Qz340d Qz3419 Qz341a Qz341b Qz341c Qz341e Qz341f Qz130e Qz1ccd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).

Import Qz3506 Qz34ea Qz3507 Qz3508 Qz350a Qz350c Qz350e Qz3206 Qz1847 Qz190f Qz3302 Qz18bb Qz18b3 Qzd7d Qzd80 Qz13b8 Qzf0e Qz483 Qza01 Qz2241.
Theorem registered_destruction_body input ctxt initial k kb ws (X:word 64->N->Prop) cell dir floor packet stop (owns:word 64->N->Prop) s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces boot ws ->
reached Qz15.entry_call boot main s ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
creation_journal_names s log ->startup_stack s ev rec ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
under_output boot main s ->input_nibble_order boot pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,X p len ->owns p len) ->
reserved_log s bs tx msg fence first ev ->
runtime_tables_owning s bs tx msg fence first X ->
(forall p len,packet_allocations s ev p len ->X p len) ->
forall h t r,reached main s opcode h ->state_frame h=state_frame s ->
store_bundle h bs pl rows n bo arr tx log buf msg fence first ws kb X ->
G h ->R h ->startup_stack h ev rec ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
G t /\startup_stack t ev rec.
Proof.
intros D boot main builder Cache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal Start G R Out Nib Sp Pl Bounds Gap Room Sub Incl Res R0 Pack.
intros h t r Hit Eq Seed Gh Rh Sh Run Good Cut.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
assert(Base:forall p len,message_table_regions bs pl rows n bo arr tx log builder fence first p len ->owns p len)
by(intros p len O;exact(Sub p len(or_introl O))).
refine((fun result=>conj(proj1(proj2(proj1 result)))(proj2 result))
(registered_destruct_flow h t ev rec bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop owns X
Sub Room Mh Fr Before After _ (conj Seed(conj Gh Rh)) Sh Run Good Cut)).
intros site f args x body ls rt v z Name At Here (Old & Reg & Covered) Stack En Call Bound.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- destruct(registered_destruct_warm s bs pl rows n bo arr tx log buf msg fence first kb ws X Before After cell dir floor packet (w2n stop-w2n packet) owns
h x z root stack ev rec tail l a b site args body ls rt v Base Incl Mh Bh At Here En Call Old Reg Covered Stack)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(registered_destruction_alive input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet stop owns D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call
Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(registered_destruction_getter input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet stop owns D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound
Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(registered_destruction_transfer input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Cache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal Start Out Nib Sp Pl Bounds Gap Room Sub
h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(registered_destruction_emit input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Pack Sys U P Before After M Fetch B Loc Order Floor Time Init (proj1 Journal) Base
h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(registered_destruction_deletion input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Pack Sys U P Before After M Fetch B Loc Order Floor Time Init (proj1 Journal)
h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post & Gz & Rz & Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
Qed.
End Qz350f.

Module Qz3510.
Import Qz2eaf Qz2eb0 Qz2e84 Qz200 Qz2129.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz1f06 Qz1da6 Qz1f05 Qz1dbb Qz1da3 Qz1dbc Qz1dba Qzd Qz169f Qz1e Qz2ef Qz7ca Qz7cd Qz1257 Qz13ec Qz30f Qz1d0 Qza14 Qz130e Qz11b1 Qz1e3 Qzf Qz1029 Qz15 Qz1f07 Qz13ed Qz1da0 Qz1a0 Qzc6 Qzaf Qz9b Qzc46.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.


Theorem dispatch_storage_world_above input ctxt s0 k sys s h lower ws item x z v sp floor bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->witness_storage_cache s h ws item ->
lower<=clock(snd(evaluate(after_storage_mark,s))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
reached after_storage_mark s world_body x ->scratch_value sp(globals x) ->scratchStart<=floor ->w2n sp<=floor ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->unchanged_above x z floor.
Proof.
intros D start main M Base Sys Pre U P Work Heap0 Lim WC Time Bs Limit At Ptr High Low Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Pre)as H.
pose proof(reached_trans _ _ _ _ _ _ H At)as RootX.
pose proof(reached_trans _ _ _ _ _ _ Pre At)as Visit.
pose proof(reached_return_time _ _ _ _ At)as T0;rewrite Run in T0;cbn[snd]in T0.
assert(EndX:lower<=clock z)by lia.
refine(world_high x z floor sp v (path_mapped _ _ _ _ M RootX) Ptr Low _ _ Run).
- intros site y args L Here.
pose proof(lreach_reached _ _ _ _ L)as LocalSite.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(reached_return_time _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:rlp_site site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
refine(paired_source_arena rlp_site start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)
eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
+ vm_compute;reflexivity.
+ destruct tag;reflexivity.
+ intros tag tail;destruct tag;reflexivity.
- assert(Trie:storage_trie_frames x sp lower floor).
{ intros site y args b ls rt zz val L Here En K T Body.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H Site))as My.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 My) En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qz1257.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in *.
pose proof(reached_trans _ _ _ _ _ _ H Call)as Path.
destruct(dispatch_cache_entries input ctxt s0 k sys s e h lower ws item D Sys Pre U P Work Heap0 Lim WC Time Call)as(hp & Heap & Ready).
assert(WS:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;refine(N.le_trans _ _ _ _ Floor);vm_compute;discriminate).
assert(A:guest_arenas e).
{ refine(paired_source_arena cache_entry_mark start e cache_body lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0 & fp & sp0 & Pt & O).
assert(E:heap_ptr_at e h0)by exact(proj1 Pt).
unfold heap_ptr_at in E,Heap;rewrite Heap in E;injection E as <-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a Big;exact(storage_trie_high e zz hp fp sp ws item val (path_mapped _ _ _ _ M Path)
Pt O WS Ready Body a (N.le_trans _ _ _ Low Big)). }
pose proof(world_read_writers input ctxt s0 k x floor D RootX High
(dispatch_reads_from_trie input ctxt s0 k sys x z sp lower v bs floor
D M Base Sys Visit U P Bs Limit Ptr EndX Run High Low Trie))as Writers.
intros q y f inputs body local sh u rv L Call Leaf Entry Body.
destruct Leaf as[Root|[Read|[Hash| ->]]].
+ exact(Writers q y f inputs body local sh u rv L Call (or_introl Root) Entry Body).
+ exact(Writers q y f inputs body local sh u rv L Call (or_intror(or_introl Read)) Entry Body).
+ exact(Writers q y f inputs body local sh u rv L Call (or_intror(or_intror Hash)) Entry Body).
+ intros a A;exact(dispatch_trie_frame input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
Visit Bs Limit q y L Entry Body a (N.le_trans _ _ _ High A)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz505 Qz2128 Qz1da3 Qz1bbb Qzd Qz170d Qz169f Qz1e Qz2ef Qz7ca Qz95a Qz1257 Qz13ec Qz1d0 Qz130e Qza1 Qz785 Qz1248 Qz11b1 Qz1e3 Qzf Qz1029 Qz15 Qz1a0 Qzc6 Qz9b Qzc46.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.


Import HostMemory.
Import ListNotations.
Theorem dispatch_storage_suffix_above input ctxt s0 k sys s h lower ws item t ret sp floor bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->witness_storage_cache s h ws item ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
scratch_value sp(globals s) ->scratchStart<=floor ->w2n sp<=floor ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->unchanged_above s t floor.
Proof.
intros D start main M Base Sys Pre U Pair Work Heap Lim WC Bs Limit Ptr Low Bound Run Time.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>unchanged_above s x floor).
assert(Same:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H a A;rewrite(f_equal fst Eq:memory y=memory x);exact(H a A). }
refine(checked_lexical_exit after_storage_mark s P Same suffix_read_allow _ Ms (proj1 suffix_read_check)
_ t (fun _ _=>eq_refl) Run Logic.I).
intros site f args Allowed Here x b ls rt r z L H En Body Flow a High.
pose proof(lreach_code _ _ _ _ (proj1 Ms)L)as C.
rewrite <-(H a High).
unfold suffix_read_allow in Allowed;apply orb_true_iff in Allowed as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- apply bool_decide_spec in Writer;subst f.
destruct(quiet_call_finishes_as_return x z (strlit "ws_get_storage") args b ls rt r C ltac:(vm_compute;reflexivity) En Body Flow)as(v & ->).
assert(Fn:FLOOKUP guest_table(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(world_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
pose proof(storage_cursor_at s x after_storage_mark sp site Ms Ptr (proj2 suffix_read_check)L)as K.
exact(dispatch_storage_world_above input ctxt s0 k sys s h lower ws item (set_locals ls(dec_clock x)) z v sp floor bs
D M Base Sys Pre U Pair Work Heap Lim WC ltac:(rewrite Run;exact Time) Bs Limit
(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ L)(Qz1257.call_child _ _ _ _ _ _ _ Here En)) K Low Bound Body a High).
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
Import Qz1f0e Qz1cdf Qz21ff Qz2248 Qz1f5c Qz22b2 Qz2118 Qz20f8 Qz212a Qz1a6c Qz2117 Qz24aa Qz24b0 Qz24ab Qz1a70 Qz1a82 Qz1f55 Qz1f3f Qz1d89 Qz1f3b Qz2127 Qz2129 Qz1ab8 Qz24a3 Qz1aba Qzd77 Qzd Qz258 Qzb Qz170d Qz45e Qz1a9c Qz136 Qz26 Qzd6c Qzeba Qz1e Qze13 Qz2ef Qz7ca Qz3bb Qzf0e Qz13ec Qz7d9 Qz1d0 Qza14 Qz130e Qzf2c Qza0 Qz11b1 Qz1e3 Qzd81 Qzf Qza12 Qz15 Qza01 Qz1f4d Qz84f Qz1a0 Qz1847 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem dispatch_marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start main sys ->
reached main sys after_storage_mark before ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
frame_record ev ->startup_stack mark ev rec ->mapped mark ->
runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block mark bs addr ->has_word mark(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->
state_frame before=state_frame marked ->
evaluate(after_storage_mark,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->
startup_stack done_ ev rec.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Fr Stack Mk Tk Cache Key K Write Next Read End.
pose proof(mark_startup_stack mark marked bs pl rows n bo arr tx log builder msg fence first ev rec value Mk Fr Stack Tk Write)as Live.
pose proof(startup_stack_frame_eq marked before ev rec Next Live)as Sb.
pose proof Sb as(_ & _ & _ & base & sp & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Ptr & _ & _ & _ & Bound).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cache Key Mk K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp & Heap & _ & Lim & _ & WC).
refine(startup_stack_above before done_ ev rec (w2n ev) Fr (N.le_refl _) _ _ Sb).
- exact(storage_suffix_keys before done_ top v (path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Visit)) Ptr Read).
- exact(dispatch_storage_suffix_above input ctxt s0 k sys before hp lower ws item done_ v top (w2n ev) bs
D Map Base Sys Visit U P Work Heap Lim WC Bs Limit Ptr (proj1 Fr) Bound Read End).
Qed.

Theorem dispatch_original_storage_stack input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start main sys ->
reached main sys original c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
frame_record ev ->startup_stack c ev rec ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->startup_stack t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Live R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(startup_stack_frame_eq c t ev rec Frame Live).
- apply(startup_stack_frame_eq done_ t ev rec Exit).
pose proof(reached_return_time _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(dispatch_marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec D Map Base Sys (reached_trans _ _ _ _ _ _ At AtWitness) U P Work Bs Limit Fr
(startup_stack_frame_eq c mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark) _
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(readable_block_frame c mark bs addr Entry Key) K Write Next Read ltac:(lia)).
exact(rt_same c mark _ _ _ _ _ _ _ _ _ _ _ _ R (f_equal (@memory 64 _) Entry)(f_equal (@globals 64 _) Entry)
(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry)).
Qed.
End Qz3510.

Module Qz3511.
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
Import lemmas.
Import alignment.
Import asm.
Import Qzd80 Qz24a0 Qz1f37 Qz1f0e Qz1cdf Qz1f19 Qz1a97 Qz1f11 Qz1aa9 Qz1f18 Qz1a6c Qz1a9e Qz1f13 Qz24aa Qz1a70 Qz1a82 Qz1f3f Qz1d89 Qz1f3c Qz1f3e Qz1f2b Qz1cdc Qz1f3d Qz24a1 Qz1cdd Qz1cdb Qz1f15 Qzd77 Qz12c Qzd Qz170a Qzb Qz197 Qz9a9 Qz1b8 Qz170d Qz172a Qz170b Qz1727 Qz45e Qz1a9c Qz136 Qz169f Qzd6c Qz1f46 Qz1e Qze13 Qz2ef Qzd78 Qzf0e Qz1d0 Qza0 Qz18d2 Qz1a69 Qzf Qz819 Qza12 Qz1029 Qza01 Qz84f Qz1726 Qz17b6 Qz1aef Qz1a0 Qze32 Qzc7 Qz12ce Qz9b.
Import Qzf20.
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
Import list.
Import Qz1f37 Qz1f0e Qz1cdf Qz22ae Qz22af Qz1f36 Qz1cdd Qz22b0 Qz1f5e Qz1cdb Qz12c Qzd Qz170a Qzb Qz197 Qz1b8 Qz170d Qz1727 Qz96 Qz169f Qz1e Qze13 Qz1abf Qz1ac1 Qza0 Qzd81 Qzf Qz1029 Qza01 Qz84f Qz1726 Qz848 Qz118b Qz89e Qzc7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem linked_stack_prefix {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb:
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record c tx ->remaining_links c tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
(forall ev rec,frame_record ev ->startup_stack c ev rec ->startup_stack mid ev rec) /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\
cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
runtime_message_tables mid bs pl rows n bo arr tx log builder msg fence first /\
gas_cell mid msg 32=gas_cell c msg 32 /\remaining_links mid tx.
Proof.
intros M Addr Sk Order Rc0 Fields Links Cache Key Run.
pose proof(proj1 M)as C.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- intros ev rec Fr Stack.
pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
assert(Bound:w2n(block_key_address bs)+52<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Site))as Mx.
destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & b2 & ls2 & rt2 & rv & y & A & D & E & _ & ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_ =>
assert(Enter:Qz1d0.entry_call x1(strlit "htab_set")xs b2 ls2 rt2) end.
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Mark))). }
pose proof(get_storage_rows c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _
M Rc0 Sk Order (N.le_refl _) (N.le_refl _) Site (conj eq_refl eq_refl)(or_introl eq_refl) Enter)as Ready.
refine(startup_stack_above c (set_locals (locals x1) y) ev rec scratchStart Fr (proj1 Fr) _ _ Stack).
+ intros key I.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Enter Qz1727.hset_lookup)as ->.
exact(eq_trans(htab_set_frame_keys (set_locals ls2(dec_clock x1)) y _ (proj1 Mx) E key I)
(f_equal (fun gs=>FLOOKUP gs key) G1)).
+ intros a High;exact(eq_trans(selected_mark_high x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High)
(U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+ destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
+ pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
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
assert(Fx:transaction_fields_after_record x1 tx).
{ apply(transaction_field_floor_frame c x1 tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
pose proof Rc0 as(hp & _ & _ & _ & _ & _ & _ & _ & TF & FM & Top & Fit0 & _).
unfold gas_cell;apply U1;right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct Order;lia. }
pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
split;[exact(linked_read_cache x1 mid bs pl rows n bo arr tx log builder msg fence first ws cache kb Rx Fx Lx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark)|].
destruct(storage_read_records x1 mid bs pl rows n bo arr tx log builder msg fence first (block_key_address bs)
Rx Fx Lx (proj2 Order) Mx (bind_same _ _ _) Mark)as(Rm & Same & Lm).
exact(conj Rm(conj(eq_trans Same(proj1 Keep))Lm)).
Qed.
End Qz3511.

Module Qz3512.
Import Qz170d.
Import Qz848.
Import Qz3510 Qz3511 Qz200 Qz18b3 Qz24aa Qzd81.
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
Import list.
Import Qz1a6c Qz1a82 Qz1d89 Qz1f3c Qz1cdd Qz1f47 Qz1f48 Qzd77 Qzd Qzb Qz1a9c Qzd6c Qz1e Qze13 Qz1abf Qz2ef Qz13ec Qz7d9 Qz1d0 Qza0 Qzf Qz1029 Qza01 Qz84f.
Import Qz1ac1.
Import Qz1f3e Qz1cdf Qz1f0e Qz1f37.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz212a Qz1f18 Qz136 Qzf0e Qz1e3 Qz15 Qz130e Qz7ca Qz9b Qza14.

Theorem dispatch_current_stack input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start main sys ->
reached main sys read_storage_body c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
frame_record ev ->startup_stack c ev rec ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->caller_table_links c ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->startup_stack t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Stack Addr Sk Order Cache Key Links Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & _ & _ & hp & o & f & w & R & _).
assert(RM:runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first)
by(exists hp,o,f,w;exact R).
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
destruct(Links bs tx B T)as(Fields & Rows & _).
destruct(linked_stack_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb
M Addr Sk Order RM Fields (conj (Rows (Build_record_table 24 52 56 32) ltac:(cbn;tauto)) (Rows (Build_record_table 56 20 24 8) ltac:(cbn;tauto))) Cache Key Run)
as(mid & last & L & End & Close & StackMid & A & Km & Cm & Rm & _).
apply(startup_stack_frame_eq last t ev rec Close).
pose proof(StackMid ev rec Fr Stack)as Live.
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ M Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(startup_stack_frame_eq mid last ev rec Frame Live).
- apply(startup_stack_frame_eq done_ last ev rec Exit).
pose proof(reached_return_time _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(dispatch_marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws cache kb ev rec D Map Base Sys (reached_trans _ _ _ _ _ _ At AtWitness) U P Work Bs Limit Fr
(startup_stack_frame_eq mid mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)
(rt_same mid mark _ _ _ _ _ _ _ _ _ _ _ _ Rm (f_equal (@memory 64 _) Entry)(f_equal (@globals 64 _) Entry)
(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry))
(cache_frame_eq mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(readable_block_frame mid mark bs addr Entry Km) K Write Next Read ltac:(lia)).
Qed.
End Qz3512.

Module Qz3513.
Import Qz1a0.
Import Qz18b3 Qz9b Qzd81.
Import Qz33fd Qz3342 Qz3302 Qz3262 Qz190f Qz18bb Qzd80 Qz265b Qzc8c Qz13fa Qz257 Qz2ef Qz13fc.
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
Import Qz1cd0 Qz228a Qz22cc Qz22ad Qz1a70 Qz22bc Qz10bb Qzd77 Qz12c Qzd Qz45e Qz200 Qz136 Qz1eda Qz11a8 Qz1e Qz1abf Qz1abb Qz7ca Qz30f Qz1d0 Qz130e Qz1170 Qz2ed1 Qz2ebf Qz30e6 Qz31ca Qz3261 Qz1e3 Qzd81 Qzf Qz1029 Qz15 Qz9b.
Import Qz31cc Qz3249.
Import Qz33fc Qzd6c Qz819 Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem registered_store_write_exit input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet (stop:word 64)(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n kb+128<=w2n log ->
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
Qz1d0.entry_call x(strlit "set_storage")args p ls rt ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
(forall a len,message_table_regions bs pl rows n bo arr tx log builder fence first a len ->owns a len) ->
creation_journal_bounds bs tx log bo arr floor ->
G x ->R x ->G z ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z.
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle
G R Sub Bounds Rx Reads Rz.
split.
{ exact(proj1(store_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time
(runtime_subset z bs tx msg fence first _ owns (proj1(proj1 Rz)) Sub) Bundle)). }
split;[exact Rz|].
pose proof(history_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle)as Hold.
destruct(located_write_entry h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
pose proof(path_mapped _ _ _ _ Map(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr0 & _ & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) X x z Mx Reads _ Dom Byte _ _ _).
- intros h0 H;unfold heap_ptr_at in H,Ptr0;rewrite Ptr0 in H;injection H as <-.
destruct(returning_marked_heap_floor (function_body guestFn_set_storage) s z(w2n hp)v (proj1 Mx)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Ptr0(conj(N.le_refl _)Max)))Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_set_storage,s)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_set_storage,s)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
- intros b len O Lo _ a WordAt;destruct Bounds as(_ & JB & BA & _);exact(Hold b len a O ltac:(lia) WordAt).
Qed.
End Qz3513.

Module Qz3514.
Import Qz22c3 Qz22cd Qz212a Qz214a Qz24c6 Qz2e7d Qzf0e Qz136.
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
Import Qz1cd5 Qz22cc Qz1f5c Qz2b6c Qz2147 Qz2118 Qz29c2 Qz21ad Qz1a70 Qz2359 Qz1d89 Qz212b Qzd77 Qzd Qzb Qz170d Qz45e Qz1a9c Qz1f6e Qz200 Qz26 Qzd6c Qz1e Qz95b Qz1abf Qz1abb Qz1ac1 Qz2ef Qz7ca Qz1d0 Qz130e Qz1170 Qza1 Qz31d7 Qz3256 Qz30e2 Qz1ba7 Qz205c Qz1e3 Qzd81 Qzf20 Qzf Qz819 Qza12 Qz15 Qz848 Qz18b3 Qz9b.
Import Qz12c.
Import Qz217c Qz33fa Qz33fb Qz1ccd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Import Qz34cc Qz3342 Qz3302 Qz34bc Qz190f Qz18bb Qzd80 Qzd7d Qzc8c Qz13fa Qz257 Qz13fc Qz1a0 Qz1eda Qz161d Qz3206 Qz1847 Qza01.
Theorem registered_write_rows input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first prior address items target kb ret X sys
cell dir floor packet (stop:word 64)(owns:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let C:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
floored_rows s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->
runtime_tables_owning s bs tx msg fence first X ->(forall q,List.In q items ->apart_from X q) ->
w2n kb+128<=w2n log ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(separated_block_account_key bs target \/created_key s bs tx msg fence first target) ->
under_output start body s ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
G s ->C s ->
(forall en fin,mapped en ->G en ->C en ->
floored_rows en bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->
has_word en(strlit "addr")target ->has_word en(strlit "key")kb ->has_word en(strlit "outer")address ->
(created_key en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(initial_inner_lookup,en)=(Some(panSem.Return ret),fin) ->G fin) ->
G t /\ (forall ev rec,frame_record ev ->startup_stack s ev rec ->four_word_value s ->startup_stack t ev rec).
Proof.
intros builder G C D start Sys FromSys U P Rows RT Away Room Sponge B L Addr Key Route Run Time
Query (out & Init & Origin) Nib Sp Pl Bounds Gap Space Sub Gs Cs Update.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr & (rn & Count & Cap & Dir & Hist & Tables & _) & _).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(rt_same s account _ _ _ _ _ _ _ _ _ _ _ _ Tables (f_equal (@memory 64 _) Entry)
(f_equal (@globals 64 _) Entry)(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry))as Ta.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>floored_rows x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items).
pose proof(rows_frame_step s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Entry Rows)as Rc.
assert(Mode:account_key_phase true account tx target /\account_block_key account bs target \/
table_resident_key_at account tx 8 20 target /\table_resident_key_at account bs 72 20 target).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- right;exact(created_key_reads account bs tx msg fence first target
(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)
(read_indexes_state_frame s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block)). }
pose proof(history_optional input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1e3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target Mode Arg Ta)as Pass.
assert(Both:R after /\
(created_key en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)as Ca.
destruct(created_key_reads account bs tx msg fence first target Ca
(read_indexes_state_frame s account bs tx Entry Ix))as(Kp & Kb).
split.
{ exact(resident_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D (Qz1e3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge B L target Kp Kb Arg Rc). }
left.
apply(created_key_keep after en bs tx msg fence first target
(preserve_reservations_frame after en bs tx msg fence first Frame)).
exact(created_key_keep account after bs tx msg fence first target (fun Y R=>proj1(Pass Y R)) Ca).
- split.
{ exact(optional_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D (Qz1e3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge B L target
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Rc). }
right;exact Pos. }
destruct Both as(Ra & Pos).
destruct(Pass X (preserve_reservations_frame s account _ _ _ _ _ Entry X RT))as(RaX & Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn2 & _ & _ & (hp & outer & members & _ & _ & Id & (Ts2 & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(rows_frame_step after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Frame Ra)as Re.
pose proof Bounds as(_ & JB & BA & _ & AF).
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns s account Entry Gs)as Ga.
assert(Next:G after).
{ refine(registered_optional_key input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns account after v target
D U P Nib Sp Pl ltac:(lia) ltac:(lia)
(ex_intro _ out(conj Init(Qz1e3.reached_trans _ _ _ _ _ _ Origin At)))
(Qz1e3.reached_trans _ _ _ _ _ _ Visit At) Read ltac:(lia) Space Sub Gap Arg _ (proj1 Ga)(proj2 Ga)).
destruct Query as[Sep|Cr];[now left|right].
exact(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Cr). }
assert(Ca:C after).
{ pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(proj1(proj1 Ga))as(hp & os & fs & wm & Ptr & _ & Max & _).
destruct(evaluate_invariants _ _ _ _ Read)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) X account after Ma (covered_same _ _ _ _ s account Entry Cs) _ Dom Byte _ _ _).
- intros h H;unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(returning_marked_heap_floor (function_body guestFn_get_account_optional) account after(w2n hp)v (proj1 Ma)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Read)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_get_account_optional,account)(proj1 Ma) _ _ _ Read);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_get_account_optional,account)(proj1 Ma) _ _ _ Read);vm_compute;reflexivity.
- intros base len Own High _ watch Cell;apply Keep;split;[unfold contained_word in Cell;lia|exists base,len;auto]. }
split.
2:{ intros ev rec Fr Stack Four.
assert(Live:startup_stack after ev rec).
{ pose proof(startup_stack_frame_eq s account ev rec Entry Stack)as LiveA.
destruct Mode as[(Phase & _)|(Resident & _)].
- exact(optional_startup_stack input ctxt s0 k account after target v lower bs pl rows n bo arr tx log builder msg fence first ev rec
D Map (Qz1e3.reached_trans _ _ _ _ _ _ Visit At) Ta Phase Arg Fr LiveA U P Read ltac:(lia)).
- exact(resident_startup_stack input ctxt s0 k account after target v lower bs pl rows n bo arr tx log builder msg fence first ev rec
D Map (Qz1e3.reached_trans _ _ _ _ _ _ Visit At) Ta Resident Arg Fr LiveA U P Read ltac:(lia)). }
destruct(receipt_selection en fin bs pl rows n bo arr tx log builder msg fence first prior kb address (w2n tx) items target ret
Me (storage_buffer_rows en bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first (w2n tx) items ltac:(lia) Re)
B L Ad K Ox Tail)as(u & w & hp & outer & registry & count & Width2 & Shift & Mu & Ru & Au & Ku & Tu & Selected & Write & Final).
apply(startup_stack_frame_eq w t ev rec (eq_trans Exit Final)).
pose proof(startup_stack_frame_eq after u ev rec (eq_trans Shift Frame) Live)as StackU.
destruct Pos as[Created|Pos].
- exact(proj1(created_stack_word u w bs pl rows n bo arr tx log buf msg fence first prior kb address (w2n tx) items hp outer registry count target ret ev rec
Mu Ru Selected L (created_key_keep en u bs tx msg fence first target (preserve_reservations_frame en u bs tx msg fence first Shift) Created)
Au Ku Tu (Width2(Width Four)) Fr StackU Write)).
- exact(proj1(selected_stack_word u w bs pl rows n bo arr tx log buf msg fence first prior kb address (w2n tx) items hp outer registry count target ret ev rec
Mu Ru Selected L Pos Au Ku Tu (Width2(Width Four)) Fr StackU Write)). }
refine(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns fin t Exit _).
exact(Update en fin Me (transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns after en Frame Next)
(covered_same _ _ _ _ after en Frame Ca)
(storage_buffer_rows en bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first (w2n tx) items ltac:(lia) Re)
Ad K Ox Pos Tail).
Qed.
End Qz3514.

Module Qz3515.
Import Qz9af Qz2ad0.
Import pan_commonProps.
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
Import Qzd80 Qz2134 Qz2569 Qz24b7 Qz2142 Qz2141 Qz213d Qzb Qz172f Qz1738 Qz1a9c Qzd6c Qz1628 Qz1e Qzf0f Qzd81 Qzf20 Qzf Qz819 Qza12 Qz161c Qz1a0.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Import Qz13fc Qz14fd.
Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3300 Qz2b8d.
Import Qz265b Qz1210 Qzd77 Qz13fa Qz257 Qz190f Qza0 Qz9b.
Import panProps.

(* A hit changes an inner storage row only. The caller can own more than
   the regions separated from that row. Frame its top-level tables. *)
Theorem registered_storage_hit {F}(s t:state 64 F)bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count ret
cell dir floor packet bytes (wide X:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes /\caller_table_links u in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->wide b len) ->
(forall b len,X b len ->wide b len) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped s ->G s ->covered_reads dir (w2n arr+128)(w2n tx)X s ->
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->
(forall q,List.In q items ->apart_from X q) ->
selected_storage s tx prior log kb address(w2n tx)items hp outer registry count ->
has_word s(strlit "key")kb ->
eval s storage_selection_guard<>Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G Sub Incl (B & JB & BA & AT & AF) M ((Wide & Cat) & Links) Read
(pr & (rn & _ & _ & _ & _ & _ & Owners & Ext & _) & _) Away
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) K Hit Run.
destruct Choice as[Bad|(r & I & W & Pair)];[contradiction|].
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Wide as(top & old & fresh & warm & Full).
change(owned_rollback_layout s bs tx msg fence first top old fresh warm wide)in Full.
pose proof Full as(P & _ & _ & BT & TF & FM & MF & FH & Bs & Ts & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(Lay:runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ destruct Full as(_ & Ah & L & _ & _ & _ & _ & _ & _ & _ & Block & Tx & Warm & (Gr & Sep) & ND & Size).
do 13(split;[assumption|]).
split;[split;[|exact Sep]|split;[exact ND|intros b len O;exact(Size b len(Sub b len O))]].
intros q Iq;destruct(Gr q Iq)as(A & C);split;[exact A|intros b len c k O;exact(C b len c k(Sub b len O))]. }
pose proof(Qz265b.runtime_subset s bs tx msg fence first X wide Wide Incl)as RX.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(reserved_before_write s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr & Bounds).
set(owns:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct(Each r I)as(Tr & Earlier & _).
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
as(stop & row & Pt & Align & Grow & HitId & _ & _ & Gt & Keep & Peers).
destruct Read as(h0 & parts & records & zones & ix & H0 & Frozen & Areas).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
assert(Cells:forall a,lookup_layout_cell bs tx msg active a ->memory t a=memory s a).
{ intros a [C|[C|[C|(q0 & b & len & InQ & Sg & C)]]].
- apply(Keep bs 80 a);[left;left;left;left;auto|left;lia|exact C].
- apply(Keep tx 72 a);[left;left;right;auto|right;lia|exact C].
- apply(Keep fence (w2n first-w2n fence) a);[left;right;auto|right;lia|unfold contained_word in *;lia].
- exact(Peers q0 b len a (List.in_or_app _ _ _ (or_intror InQ)) Sg C). }
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Cells.
destruct C as[A|[T|[MsgCell|(i & b & n0 & Ii & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply List.in_or_app;now left|auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ refine(run_keeps_key (strlit "bs") after_init_name _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")).
{ refine(run_keeps_key (strlit "ts") ts_allow _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
split.
- split.
+ exact(keep_lookup_rows s bs tx msg fence first hp old fresh warm wide Full t stop Pt Align Grow BG TG Dom Byte Cells).
+ refine(frozen_cold_catalog s t bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes hp stop old fresh warm
(w2n tx) parts records zones ix M Cat Full Cold Pt (proj1 Grow) _ _ Dom Byte Frozen _).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity.
* intros b len Pick a C;destruct(Areas b len Pick)as(O & Lo & _);refine(Keep b len a (or_intror O) _ C);right;lia.
- exact(payment_cold_growth s t bs tx msg fence first hp stop old fresh warm wide Full Cold Pt (proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts) Dom Byte Links).
Qed.
End Qz3515.

Module Qz3516.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd80 Qz12c Qz190f Qzed2 Qz1626 Qz19f Qz1733 Qz1a9c Qzd6c Qz162b Qzdec Qz1639 Qz1bd Qzc45 Qz1934 Qzd81 Qz1659 Qza12 Qz848 Qzd7b Qz89e Qz18c4.
Open Scope N_scope.

Import Qz1734 Qz1aa6 Qza0f Qza0c Qz819 Qz1a0.
Lemma mark_not_storage {F}(s:state 64 F)tx fresh address tab off:
List.Forall2(represents_block_row s tx)tx_rows fresh ->
List.NoDup(map table_address fresh) ->
gas_cell s tx 32=Word address ->List.In off[8;24;40;56] ->gas_cell s tx off=Word tab ->tab<>address.
Proof.
intros Tr Unique Cell I Slot.
assert(Row:exists i a,List.nth_error tx_rows i=Some a /\record_offset a=off /\i<>3%nat).
{ destruct I as[<-|[<-|[<-|[<-|[]]]]];[exists 0%nat,(Build_record_table 8 20 24 32)
|exists 2%nat,(Build_record_table 24 52 56 32)|exists 4%nat,(Build_record_table 40 52 56 8)|exists 6%nat,(Build_record_table 56 20 24 8)];
repeat split;discriminate. }
destruct Row as(i & a & A & <- & Diff).
destruct(bound_row_nth _ _ _ i a Tr A)as(u & U & (_ & Su) & _).
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8) Tr eq_refl)as(v & V & (_ & Sv) & _).
cbn[record_offset]in Sv;rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i 3%nat).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.

Lemma storage_field_separation {F}(s:state 64 F) tx old fresh warm address:
List.Forall2(represents_block_row s tx)tx_rows fresh ->
List.NoDup(map table_address ((old++fresh)++warm)) ->
gas_cell s tx 32=Word address ->
(forall r,List.In r old ->table_address r<>address) /\
(forall i,List.In i [8;24;40;56] ->gas_cell s tx i<>Word address).
Proof.
intros Tr Unique Slot.
rewrite List.map_app in Unique;apply nodup_app_inv in Unique as(U & _).
split.
- intros r I;destruct(row_binding_member s tx _ _ (Build_record_table 32 20 24 8) Tr ltac:(cbn[tx_rows List.In];tauto))
as(pre & item & post & Eq & (_ & V) & _).
cbn[record_offset]in V;rewrite Slot in V;injection V as ->.
exact(Qz1aa6.nodup_app_apart table_address old fresh r item U I ltac:(rewrite Eq;apply List.in_elt)).
- intros i I V;rewrite List.map_app in U;apply nodup_app_inv in U as(_ & N).
exact(mark_not_storage s tx fresh address address i Tr N Slot I V eq_refl).
Qed.

Lemma reusable_relocated_segment {F}(t:state 64 F)(hp top:word 64) r q:
reusable_instance_ready t top q ->table_address q=table_address r ->
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
forall b len,instance_segments q b len ->instance_segments r b len \/w2n hp<=w2n b.
Proof.
intros (_ & _ & _ & Live) Id [->|Low] b len Seg;[now left|].
destruct Live as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
destruct Lay as((F0 & N0 & O0) & K0 & K1 & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
End Qz3516.

Module Qz3517.
Import Qz172f.
Import Qz13fc Qz14fd.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qzd8b Qz2142 Qza12.
Import ListNotations.

Definition replace_at_address (row q:table_instance):=
if decide(table_address q=table_address row) then row else q.

Lemma replace_fields (row:table_instance) xs:
(forall q,List.In q xs ->table_address q=table_address row ->
table_bytes q=table_bytes row /\table_stride q=table_stride row) ->
List.Forall2 same_instance_field xs (List.map(replace_at_address row)xs).
Proof.
induction xs as[|q xs IH];intros Sizes;cbn;constructor.
- unfold same_instance_field,replace_at_address;destruct(decide _)as[E|E];[exact(conj E(Sizes q(or_introl eq_refl)E))|auto].
- exact(IH(fun r I=>Sizes r(or_intror I))).
Qed.

Lemma replaced_member row xs q:
List.In q (List.map(replace_at_address row)xs) ->
(q=row /\exists r,List.In r xs /\table_address r=table_address row) \/
(List.In q xs /\table_address q<>table_address row).
Proof.
intros M;apply List.in_map_iff in M as(r & <- & I);unfold replace_at_address.
destruct(decide _)as[E|E];[left;split;[reflexivity|exists r;auto]|right;auto].
Qed.

Lemma replace_lookup_rows {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns row:
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
forall (t:state 64 F) stop,heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a ->memory t a=memory s a) ->
(forall q,List.In q((old++fresh)++warm) ->table_address q=table_address row ->
table_bytes q=table_bytes row /\table_stride q=table_stride row) ->
reusable_instance_group t stop owns(row::remove_address row ((old++fresh)++warm)) ->
owned_rollback_layout t bs tx msg fence first stop
(List.map(replace_at_address row)old)(List.map(replace_at_address row)fresh)(List.map(replace_at_address row)warm)owns.
Proof.
intros(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
intros t stop Stop Al Span BG TG Dom Byte Keep Sizes Group.
pose proof(replace_fields row old(fun q I=>Sizes q (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))as O.
pose proof(replace_fields row fresh(fun q I=>Sizes q (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))as T.
pose proof(replace_fields row warm(fun q I=>Sizes q (in_or_app _ _ _ (or_intror I))))as W.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- refine(same_field_bindings t bs _ _ _ _ O). apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ _ _ _ T). apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* refine(same_field_bindings t msg _ _ _ _ W). apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;exact V]|exact Warm].
intros spec [<-|[<-|[]]];vm_compute;discriminate.
* split.
-- refine(group_sub t stop owns _ _ _ Group).
intros q I;rewrite <-!List.map_app in I.
destruct(replaced_member _ _ _ I)as[(-> & _)|M];[now left|right;now apply remove_spec].
-- split;[|intros b len P;specialize(Bounds b len P);lia].
rewrite <-!List.map_app,<-(same_field_addresses _ _ (replace_fields row _ Sizes));exact Unique.
Qed.
End Qz3517.

Module Qz3518.
Import Qz143e.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qz89e Qza0c Qzf20.
Import Qz1569 Qz1507 Qz1565.
Import Qz176e.
Import Qz1723 Qz1210 Qz176f Qz166d Qz14fe Qz14fd Qzd75.
Import Qz14ff.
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
Import Qz14d4 Qzd80 Qz265b Qz1a72 Qz13fc Qzd77 Qz14fe Qz14eb Qzd Qz258 Qzb Qz14fd Qz172c Qz1935 Qz176e Qz15fd Qz281 Qz1e Qz15da Qz1e64 Qza0 Qz32f6 Qz1a8c Qz1a8d Qz15d0 Qz18bb Qze00 Qzf12 Qz169b Qzf20 Qzf Qz819 Qza12 Qz1a0 Qza0c.
Import Qz1509 Qz1566 Qz18ca.
Import Qzc42 Qz14ff Qz2e80 Qz19b9 Qzd81 Qz1457 Qz190f Qza01 Qz9b.
Import Qz21dd Qzd6c.
Import Qzf0f Qz145a Qz14f9 Qz3301.

Import Qz2b8d Qz3302 Qz1565.
Open Scope N_scope.
(* A catalog may contain additional records not referenced by the
   directory. Frame just the common records and the unique index. *)
Import Qz3516 Qz3517 Qz1938 Qz1942 Qz1a69 Qz172f Qza0c.
Theorem registered_outer_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm ceiling more others zs ix row:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
owned_rollback_layout t bs tx msg fence first top
(List.map(replace_at_address row)old)(List.map(replace_at_address row)fresh)(List.map(replace_at_address row)warm)owns ->
gas_cell s tx 32=Word(table_address row) ->
(forall r,List.In r(old++fresh) ->table_address r=table_address row ->
row=r \/w2n hp<=w2n(array_keys(table_arrays_at row))) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall r,List.In r(old++fresh) ->table_address r<>table_address row ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->memaddrs t=memaddrs s ->be t=be s ->

history_frozen s dir ceiling more others zs ix ->
(forall b len,directory_read_piece s hp dir more others zs b len \/instance_segments ix b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M (h & parts & records & zones & os & fs & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Registered & IndexAway)
(Ptr & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds) Sub Post Slot32 Moves Cells RowWords Stop Grow Accounts Key Dom Byte (m & Alt & AltLimit & Id & Live) Keep.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Full:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
assert(EqB:os=old).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
destruct(storage_field_separation s tx old fresh warm (table_address row) Tx ND Slot32)as(NoBlock & NoMark).
pose proof Post as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & _ & PostGroup & _).
set(new:=List.map(replace_at_address row)old++List.map(replace_at_address row)fresh).
assert(ReadyNew:forall q,List.In q new ->reusable_instance_ready t top q).
{ intros q I;exact(proj1(proj1 PostGroup q (in_or_app _ _ _ (or_introl I)))). }
assert(Pick:forall q,List.In q new ->exists r,List.In r(old++fresh) /\table_address q=table_address r /\
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))).
{ intros q I;unfold new in I;rewrite <-List.map_app in I.
destruct(replaced_member _ _ _ I)as[(-> & r & Ir & IdR)|(Iq & _)].
- exists r;exact(conj Ir(conj(eq_sym IdR)(Moves r Ir IdR))).
- exists q;auto. }
pose proof(proj1 Alt)as A;unfold heap_ptr_at in A;rewrite Ptr in A;injection A as <-.
assert(ix=index).
{ refine(reusable_address_unique s hp hp ix index (fresh_instance_is_reusable _ _ _ Live)
(fresh_instance_is_reusable _ _ _ Ready) _);rewrite Name in Id;now injection Id. }
subst ix.
pose proof(history_protected_meet parts records others zones)as Shrink.
set(common:=fun v=>records v /\others v).
pose proof(history_directory_meet s hp dir parts records zones more others zs Dir Alt)as Both.
assert(Pieces:forall b len,directory_read_piece s hp dir parts common zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len P;apply Keep;left.
apply(directory_read_piece_origin s s hp hp dir more parts others zs Alt (fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ L] & N)|(v & k & [_ L] & Slot & N)]].
- now left.
- right;left;auto.
- right;right;exists v,k;auto. }
set(ext:=external_regions parts hp top).
assert(Shape:ext=parts \/ (ext=with_builder_region parts hp top /\w2n hp+24<=w2n top)).
{ unfold ext,external_regions;destruct(decide _);auto. }
pose proof(catalog_directory_piece_frame s t hp top dir parts ext common zones Both M Dom Byte Stop Grow Shape Accounts Pieces)as Dt.
assert(Extend:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region ext common zones b len).
{ intros b len P;destruct(Shrink b len P)as((p & size & Cover & L & R) & Separated).
split;[exists p,size;split;[unfold ext,external_regions;destruct(decide _);[left|];exact Cover|lia]|exact Separated]. }
exists top,ext,common,zones,(List.map(replace_at_address row)old),(List.map(replace_at_address row)fresh),index.
do 4(split;[assumption|]).
split.
- refine(group_owners_weaken t top _ owns _ (fun b len P=>Sub b len (or_introl P)) _).
refine(group_sub t top owns _ _ _ PostGroup);intros;apply in_or_app;now left.
- split.
+ intros q I Case.
assert(Pre:List.In q(old++fresh) /\table_address q<>table_address row /\
(List.In q old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address q))).
{ destruct Case as[Old|(i & Off & Slot)].
- destruct(replaced_member _ _ _ Old)as[(_ & r & Ir & Eq)|(O & Diff)].
+ contradiction(NoBlock r Ir Eq).
+ split;[apply in_or_app;now left|auto].
- assert(SlotS:gas_cell s tx i=Word(table_address q)).
{ unfold gas_cell in *;rewrite <-Slot;symmetry;apply Cells.
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite <-List.map_app in I.
destruct(replaced_member _ _ _ I)as[(-> & _)|(O & Diff)].
+ contradiction(NoMark i Off SlotS).
+ split;[exact O|split;[exact Diff|right;exists i;auto]]. }
destruct Pre as(Iq & Diff & StrongQ).
exact(joint_ready_frame s t hp top q (Strong q Iq StrongQ) Grow Dom Byte (fun b len a S=>RowWords q Iq Diff b len a S)).
+ split.
* intros q I;destruct(Pick q I)as(r & Ir & Eq & Move).
exact(catalog_relocated_reusable s t hp top dir parts common zones r q Both
(fun b len P=>Shrink b len(Sep r Ir b len P)) (ReadyNew q I) Eq Move).
* split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]].
-- exact(joint_ready_frame s t hp top index Ready Grow Dom Byte (fun b len a S=>Keep b len(or_intror S)a)).
-- split.
++ intros b len c k [Prefix|[Record|(q & I & Seg)]] Sg.
** exact(Apart b len c k (or_introl Prefix) Sg).
** exact(Apart b len c k (or_intror(or_introl Record)) Sg).
** destruct(Pick q I)as(r & Ir & Eq & Move).
destruct(reusable_relocated_segment t hp top r q (ReadyNew q I) Eq Move b len Seg)as[Old|Above].
--- apply(Apart b len c k);[right;right;exists r;auto|exact Sg].
--- right;pose proof(ready_below s hp index Ready c k Sg);lia.
++ split;[exact Scratch|split].
** intros b len P;exact(Extend b len(Safe b len P)).
** split.
--- destruct Floor as(L & R & Z);split;[exact L|split].
+++ intros ad [AA _];exact(R ad AA).
+++ intros ad k b len [AA _];exact(Z ad k b len AA).
--- split;[exact(N.le_trans _ _ _ Bound Grow)|split].
+++ destruct Regions as(C & D & E & G & I).
exact(conj(Extend _ _ C)(conj(Extend _ _ D)(conj(Extend _ _ E)(conj(Extend _ _ G)(Extend _ _ I))))).
+++ exact(conj(Extend _ _ Registered)IndexAway).
Qed.
End Qz3518.

Module Qz3519.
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
Import Qz15e7 Qz15e2 Qz847 Qzc45 Qzc42 Qza0c Qza12 Qzd81 Qzdff Qza0f Qz822 Qz1bd Qz9b Qzd Qzb Qz1e Qzf Qz7da Qz844 Qza0 Qz848 Qz30f Qz89e Qz1d0 Qz819 Qz96 Qz1a0 Qz1dd Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15e8 Qz15e9 Qz15e4 Qz7b2 Qz7f2.
Import Qz15eb Qz15ec Qz15d8.
Import Qz824 Qz15d9 Qz15cf.
Import Qz15da Qz82b Qz1029 Qz12f2 Qz15ed.
Import Permutation.
Import Qz15f0 Qz15ef Qz19a Qz195.
Import Qz15f1 Qz15e5 Qza0f Qz1c0.
Import lemmas.
Import Qz525 Qz821 Qz524 Qz19a Qz19f.
Import Qzdf4 Qzdee Qzd6c Qzdba Qzd71 Qz12c Qz3c6.

Import Qz15f2.
Import Qze24 Qze32 Qz15fc Qz834 Qz82c.
Import Qz15fd Qzf26 Qze35 Qz1610 Qz1606 Qz817 Qze33 Qz15f5.
Import Qz1611 Qz1607 Qze6a Qz1605 Qz7f5 Qz432 Qz2ef.
Import Qz1615.
Import Qze6c Qz123c.
Import Qzf94 Qz2569 Qzf0f.
Theorem registered_jset_relocation {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
mixed_query s hp outer key ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall last row,reusable_instance_ready t last row ->table_address row=table_address outer ->
row=outer \/table_stride row=table_stride outer /\w2n hp<=w2n(array_keys(table_arrays_at row)).
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(returning_jset_writer _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;lia. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
intros last row Ready Id.
assert(R:truncate_row en next outer)by exact(raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow)).
assert(Same:truncate_row fin next outer ->row=outer).
{ intros Same;exact(reusable_address_unique t last next row outer Ready (proj1(truncate_row_frame fin t next outer Frame Same))Id). }
assert(Move:forall ns ord ht,truncate_row fin ht (relocated_row outer next ns ord) ->
table_stride row=table_stride outer /\w2n hp<=w2n(array_keys(table_arrays_at row))).
{ intros ns ord ht Live.
rewrite(reusable_address_unique t last ht row _ Ready (proj1(truncate_row_frame fin t ht _ Frame Live))Id).
split;[reflexivity|exact(proj1 Grow)]. }
destruct Query as[Query|(High & KeyFit)].
2:{ destruct(public_set_high_key en fin next outer key (Word value) rv R P A(proj2 Grow)High KeyFit Me Te Ke Ve SetRun)as[OldRow|(ns & ord & ht & Ht & _ & Moved)].
- left;exact(Same OldRow).
- right;exact(Move ns ord ht Moved). }
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct Q as[Z|Res].
- left;exact(Same(proj2(empty_linked_set en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))).
- destruct(resident_query_truncate_result en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[OldRow|(ns & ord & ht & Ht & _ & Moved)].
+ left;exact(Same OldRow).
+ right;exact(Move ns ord ht Moved).
Qed.
End Qz3519.

Module Qz351a.
Import Qzc45 Qza0c Qz2130.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qz2c1 Qz2131 Qz2133 Qzd6e Qzd Qz257 Qzb Qz9af Qzd6c Qz1e Qz1620 Qzd81 Qzf Qz819 Qza12 Qz161c Qz15f2 Qz1a0 Qze32 Qz9b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).


Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qz2130 Qz12c Qzd Qzb Qz1626 Qz19f Qz172d Qz96 Qz1701 Qzd6c Qz1bd Qz1e Qz15ea Qz1612 Qza0 Qz1620 Qz160e Qz1605 Qzdff Qzd81 Qzf Qz819 Qza12 Qz161b Qz15f2 Qz1a0 Qze6a Qze32 Qz9b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.


Import Qz2569 Qz22c2 Qz3519.
Local Lemma mixed_set_group {F}(s t:state 64 F)hp log target key val ret owns peers:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
truncate_row t top row /\reusable_instance_group t top owns(row::peers) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr [Q|[High End]] T K V Group Ne Bounds Log Run.
- exact(jset_group s t hp log target key val ret owns peers M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run).
- exact(scratch_jset_group s t hp log target key val ret owns peers M H Fit J Cap Tr High End T K V Group Ne Bounds Log Run).
Qed.

Local Lemma outer_relocated {F}(s t:state 64 F)hp log target key owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,heap_ptr_at t top /\truncate_row t top row /\(row=target \/table_stride row=table_stride target /\w2n hp<=w2n(array_keys(table_arrays_at row))) /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
table_address src=hp /\table_bytes src=32 /\truncate_row t top src /\root_known_empty t(table_address src) /\
has_word t(strlit "inner")(table_address src) /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
reusable_instance_group t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->table_address src<>table_address q) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group
(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(named_jset_run mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(state_frame en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact(mapped_preserved _ _ _ _ Alloc M)).
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)B).
assert(Ge:reusable_instance_group en h owns(target::src::peers)).
{ eapply(runtime_group_data_frame mid en h h owns _ (group_same mid h owns(src::target::peers) (target::src::peers) ltac:(intros;cbn;tauto) Peers) (N.le_refl _)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal (fun z:state 64 F=>memory z a)Entry). }
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
assert(Qe:mixed_query en h target key).
{ destruct Q as[Q|High];[left|now right]. destruct Q as[Z|(Allocated & Pre & Apart)].
- left;unfold root_known_empty,gas_cell;rewrite Old;[exact Z|].
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Allocated b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
assert(Ne':forall q,List.In q(src::peers) ->table_address target<>table_address q).
{ intros q [<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(mixed_set_group en fin h log target key hp rv owns (src::peers) Me He(proj2 Span)
ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap) Re Qe Tab Key Val Ge Ne'
ltac:(intros b len O;specialize(Bounds _ _ O);lia) Log Ev)
as(top & row & P & At & Grow & Id & Size & Done & Gf & Keep & Rest).
assert(Rel:row=target \/table_stride row=table_stride target /\w2n hp<=w2n(array_keys(table_arrays_at row))).
{ assert(Away:apart_from(fun b n=>b=log /\n=journal_bytes)target).
{ intros b n c k [-> ->] Seg;exact(proj2(proj1 Group target(or_introl eq_refl)) _ _ _ _ Log Seg). }
destruct(registered_jset_relocation en fin h log target key hp rv Re He (proj2 Span)
ltac:(pose proof(w2n_lt hp);specialize(Bounds _ _ Log);lia)
ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)
Away Qe Me Tab Key Val Ev top row (proj1 Done) Id)as[Same|(Stride & High)];[now left|right;split;[exact Stride|lia]]. }
assert(Same:forall b len a,instance_segments src b len ->contained_word b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(state_frame t)a=memory(state_frame mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:leaf_table_slot mid(table_address src)24(n2w 0))by(rewrite Addr;exact(named_inner_constructor_count s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(empty_storage_registry mid h src Ready Z)as(Src & Empty & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exists top,row,src;split;[change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P|].
split;[exact(truncate_row_frame fin t top row Exit Done)|].
split;[exact Rel|split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]]].
split;[exact(raise_row_bound t h top src(truncate_row_segments mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold root_known_empty,gas_cell;rewrite(Same(table_address src)88);[exact Empty|left;auto|].
unfold contained_word;rewrite Addr,frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- split;[unfold has_word;rewrite(kl _ _ (strlit "inner") _ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+ eapply(runtime_group_data_frame fin t top top owns _ (group_same fin top owns(row::src::peers) (src::row::peers) ltac:(intros;cbn;tauto) Gf) (N.le_refl _)(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)).
* intros r b len a I Seg W;exact(f_equal (fun z:state 64 F=>memory z a)Exit).
+ split.
* intros q [<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
* split.
-- intros b len a O Gap W;change(memory(state_frame t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold contained_word in W;lia))).
-- intros q b len a I Seg W;change(memory(state_frame t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq & Wq & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold contained_word in W;lia))).
Qed.

Theorem registered_miss_group {F}(s t:state 64 F)hp log target key valuekey ret owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->mixed_query s hp target key ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->has_word s(strlit "key")valuekey ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists top row src,heap_ptr_at t top /\truncate_row t top row /\(row=target \/table_stride row=table_stride target /\w2n hp<=w2n(array_keys(table_arrays_at row))) /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
table_address src=hp /\table_bytes src=32 /\truncate_row t top src /\
reusable_instance_group t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->table_address src<>table_address q) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_relocated s u hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Sel)
as(h & row & src & Ptr & TrRow & Rel & A & Grow & Id & Width & Addr & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Table) Checked;exact(run_keeps_key _ _ Table (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(value_group u t h log src valuekey ret owns (row::peers) (mapped_preserved _ _ _ _ Sel M) Ptr (proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready (or_introl Empty) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact KV) Gu Nu
ltac:(intros b len O;specialize(Bounds _ _ O);lia) Log Tail)
as(top & updated & Pt & At & Span & Eq & W & Rt & Gt & Keep' & Rest').
assert(EndRow:truncate_row t top row).
{ destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
apply(raise_row_bound t h top row);[apply(truncate_row_segments u t h row TrRow D B)|lia].
intros b len a;exact(Rest' row b len a (or_introl eq_refl)). }
exists top,row,updated;split;[exact Pt|split;[exact EndRow|]]. split;[exact Rel|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End Qz351a.

Module Qz351b.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz84d Qz12c Qze6d Qz96 Qz1210 Qzf0f Qz1723 Qzf Qz819 Qza12 Qz848 Qz1a0 Qz118b Qzd7b Qz89e Qze6a Qze32 Qz18b3.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import SourceSemantics Parameters.
Local Opaque evaluate guest_table.
Lemma payment_replaced_links {F}(s t:state 64 F)bs tx msg fence first hp top old fresh warm owns row:
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
truncate_row t top row ->
(forall r,List.In r(old++fresh) ->table_address r=table_address row ->table_bytes r=table_bytes row) ->
(forall a,contained_word bs 80 a \/contained_word tx 72 a ->memory t a=memory s a) ->
(forall r,List.In r(old++fresh) ->table_address r<>table_address row ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
heap_ptr_at t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->memaddrs t=memaddrs s ->be t=be s ->
caller_table_links s ->caller_table_links t.
Proof.
intros(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) Done Width Cold Peer Stop Grow BG TG Dom Byte Links b u B U.
pose proof H as Ptr;unfold heap_ptr_at in Ptr.
rewrite BG in B;injection B as <-;rewrite TG in U;injection U as <-.
destruct(Links bs tx Bs Ts)as(Order & Fields & hb & q & Pb & Sb & Rb & Wb).
assert(Row:forall base spec r,
(base=tx /\List.In spec tx_rows \/base=bs /\spec=account_index_table) ->
gas_cell s base(record_offset spec)=Word(table_address r) ->truncate_row s hp r ->
exists q,table_address q=table_address r /\table_bytes q=table_bytes r /\truncate_row t top q).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
gas_cell s base(record_offset spec)=Word(table_address item)).
{ destruct Kind as[[-> I]|[-> ->]].
- destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item & I & Cell).
destruct(proj1 Gr item (in_or_app _ _ _ (or_introl I)))as(Ready & Apart).
assert(Eq:item=r)by(apply(reusable_address_unique s hp hp item r Ready(proj1 Tr));congruence).
subst item;destruct(decide(table_address r=table_address row))as[Same|Diff].
- exists row;exact(conj(eq_sym Same)(conj(eq_sym(Width r I Same))Done)).
- exists r;split;[reflexivity|split;[reflexivity|]];apply(widen_truncate_row t hp top r Grow);apply(truncate_row_segments s t hp r Tr Dom Byte).
exact(Peer r I Diff). }
assert(Cells:forall spec,List.In spec tx_rows ->
gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold gas_cell;apply Cold;right;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(transaction_field_floor_frame s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite Ptr in Pr;injection Pr as <-.
destruct(Row tx spec r (or_introl(conj eq_refl I))Sr Tr)as(next & Id & _ & Ready).
exists top,next;split;[exact Stop|split;[now rewrite Id,Cells|exact Ready]].
- unfold heap_ptr_at in Pb;rewrite Ptr in Pb;injection Pb as <-.
destruct(Row bs account_index_table q (or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)as(next & Id & Size & Ready).
exists top,next;split;[exact Stop|split].
+ rewrite Id.
destruct Sb as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Cold;[exact Val|]].
left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ exact(conj Ready(eq_trans Size Wb)).
Qed.
End Qz351b.

Module Qz351c.
Import Qz9af Qz2ad0.
Import pan_commonProps.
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
Import Qzd80 Qz2134 Qz2569 Qz24b7 Qz2142 Qz2141 Qz213d Qzb Qz172f Qz1738 Qz1a9c Qzd6c Qz1628 Qz1e Qzf0f Qzd81 Qzf20 Qzf Qz819 Qza12 Qz161c Qz1a0.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Import Qz13fc Qz14fd.
Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3300 Qz2b8d.
Import Qz265b Qz1210 Qzd77 Qz13fa Qz257 Qz190f Qza0 Qz9b.
Import panProps.

Import Qz3518 Qz351a Qz351b Qz3517 Qza0c Qz12c.
Theorem registered_storage_miss {F}(s t:state 64 F)bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count target ret
cell dir floor packet bytes (wide X:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes /\caller_table_links u in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->wide b len) ->
(forall b len,X b len ->wide b len) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped s ->G s ->covered_reads dir (w2n arr+128)(w2n tx)X s ->
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->
selected_storage s tx prior log kb address(w2n tx)items hp outer registry count ->
has_word s(strlit "key")kb ->
has_word s(strlit "addr")target ->has_word s(strlit "outer")address ->
(w2n target<=w2n log \/mixed_query s hp outer target) ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G Sub Incl (B & JB & BA & AT & AF) M ((Wide & Cat) & Links) Read
(pr & (rn & _ & _ & _ & _ & _ & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) K Addr Table Query Miss Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Wide as(top & old & fresh & warm & Full).
change(owned_rollback_layout s bs tx msg fence first top old fresh warm wide)in Full.
pose proof Full as(P & _ & _ & BT & TF & FM & MF & FH & Bs & Ts & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(Lay:runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ destruct Full as(_ & Ah & L & _ & _ & _ & _ & _ & _ & _ & Block & Tx & Warm & (Gr & Sep) & ND & Size).
do 13(split;[assumption|]).
split;[split;[|exact Sep]|split;[exact ND|intros b len O;exact(Size b len(Sub b len O))]].
intros q Iq;destruct(Gr q Iq)as(A & C);split;[exact A|intros b len c k O;exact(C b len c k(Sub b len O))]. }
pose proof Full as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _ & Bounds).
set(active:=(old++fresh)++warm)in *.
destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:mixed_query s hp outer target).
{ destruct Query as[Early|Q];[left;exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp wide(outer::rest)).
{ refine(group_sub s hp wide active _ _ Gr).
intros q [<-|I0];[exact InO|exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q rest ->table_address outer<>table_address q)
by(intros q I;exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I)))).
assert(Log:wide log journal_bytes)by(apply Sub;left;left;right;right;right;left;right;split;reflexivity).
destruct(registered_miss_group s t hp log outer target kb ret wide rest
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Done & Rel & Align & Grow & Eq & Size & New & _ & _ & Gt & Unique & Keep & Peers).
assert(Sizes:forall q,List.In q active ->table_address q=table_address row ->
table_bytes q=table_bytes row /\table_stride q=table_stride row).
{ intros q I E;rewrite(reusable_address_unique s hp hp q outer(proj1(proj1 Gr q I))(proj1 Ro)(eq_trans E Eq)).
split;[exact(eq_sym Size)|destruct Rel as[->|[Stride _]];congruence]. }
assert(Moves:forall q,List.In q(old++fresh) ->table_address q=table_address row ->
row=q \/w2n hp<=w2n(array_keys(table_arrays_at row))).
{ intros q I E;rewrite(reusable_address_unique s hp hp q outer(proj1(proj1 Gr q(List.in_or_app _ _ _ (or_introl I))))(proj1 Ro)(eq_trans E Eq)).
destruct Rel as[R|[_ R]];auto. }
assert(Cells:forall a,contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a ->memory t a=memory s a).
{ intros a [C|[C|C]].
- apply(Keep bs 80 a);[apply Sub;left;left;left;auto|left;lia|exact C].
- apply(Keep tx 72 a);[apply Sub;left;right;auto|right;lia|exact C].
- apply(Keep fence (w2n first-w2n fence) a);[apply Sub;right;auto|right;lia|unfold contained_word in *;lia]. }
assert(Other:forall r,List.In r(old++fresh) ->table_address r<>table_address row ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I Ne b len a;apply Peers with (q:=r);unfold rest;apply remove_spec;split;[apply List.in_or_app;now left|congruence]. }
destruct Read as(h0 & parts & records & zones & ix & H0 & Frozen & Areas).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ refine(run_keeps_key (strlit "bs") after_init_name _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")).
{ refine(run_keeps_key (strlit "ts") ts_allow _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
assert(Span:w2n hp<=w2n stop<=w2n heap_limit)by lia.
assert(After:reusable_instance_group t stop wide(row::remove_address row active)).
{ refine(group_sub t stop wide _ _ _ Gt).
intros q [<-|I];[right;now left|right;right].
apply remove_spec in I as(A & D);apply remove_spec;split;[exact A|congruence]. }
pose proof(replace_lookup_rows s bs tx msg fence first hp old fresh warm wide row Full t stop Pt Align Span BG TG Dom Byte Cells Sizes After)as Post.
split.
- split.
+ exists stop,(List.map(replace_at_address row)old),(List.map(replace_at_address row)fresh),(List.map(replace_at_address row)warm);exact Post.
+ refine(registered_outer_catalog s t bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes hp stop old fresh warm
(w2n tx) parts records zones ix row M Cat Full Sub Post _ Moves (fun a C=>Cells a (or_intror(or_introl C))) Other Pt (proj1 Span)
_ _ Dom Byte Frozen _).
* rewrite Eq;exact(proj2 Slot).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (storage_selection_and_write,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity.
* intros b len Pick a C;destruct(Areas b len Pick)as(O & Lo & _);refine(Keep b len a (Incl b len O) _ C);right;lia.
- refine(payment_replaced_links s t bs tx msg fence first hp stop old fresh warm wide row Full Done _ _ Other Pt (proj1 Span)
(eq_trans BG Bs)(eq_trans TG Ts) Dom Byte Links).
+ intros q I E;exact(proj1(Sizes q(List.in_or_app _ _ _ (or_introl I))E)).
+ intros a [C|C];apply Cells;auto.
Qed.
End Qz351c.

Module Qz351d.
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
Import Qz22cc Qz22cd Qz1a70 Qz2b6e Qz12c Qzb Qz1a9c Qzd6c Qz1e Qzf0f Qz2e7d Qzf20 Qz819 Qza12 Qz161d Qz848 Qzd7b Qz89e Qz9b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Import Qz3515 Qz351c Qz2569 Qz34bc Qz3302 Qz18bb Qz18b3 Qzd77 Qzd80 Qz190f Qz161c Qz265b.
Theorem registered_storage_update {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address items target ret X
cell dir floor packet (stop:word 64)(wide:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet(w2n stop-w2n packet) /\caller_table_links u in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->wide b len) ->
(forall b len,X b len ->wide b len) ->
creation_journal_bounds bs tx log bo arr floor ->
G s ->covered_reads dir (w2n arr+128)(w2n tx)X s ->
mapped s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first (w2n tx) items ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
(forall q,List.In q items ->apart_from X q) ->G t.
Proof.
intros builder G Sub Incl Bounds Gs Read M R B A Addr Key Table Pos Run Away.
pose proof(runtime_subset s bs tx msg fence first X wide (proj1(proj1 Gs)) Incl)as RX.
destruct(receipt_selection s t bs pl rows n bo arr tx log builder msg fence first prior kb address (w2n tx) items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide s en Entry Gs)as Ge.
pose proof(covered_same _ _ _ _ s en Entry Read)as Ce.
refine(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide fin t Exit _).
destruct(classic(eval en storage_selection_guard=Some(ValWord(n2w 1))))as[Miss|Hit].
2:{ exact(registered_storage_hit en fin bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count ret
cell dir floor packet _ wide X Sub Incl Bounds Me Ge Ce Re Away Selected K Hit Update). }
refine(registered_storage_miss en fin bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count target ret
cell dir floor packet _ wide X Sub Incl Bounds Me Ge Ce Re Selected K Ad T _ Miss Update).
destruct Selected as(_ & _ & _ & Live & _).
pose proof Live as(_ & Slot & _ & _ & H & _ & _ & _ & (Ro & _) & _).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(created_outer_query en bs tx msg fence first hp outer target
(created_key_keep s en bs tx msg fence first target
(preserve_reservations_frame s en bs tx msg fence first Entry) Created) (proj2 Slot) H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(preserve_reservations_frame s en bs tx msg fence first Entry X RX)
as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
set(active:=(old++fresh)++warm)in *.
assert(Width:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell en tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique en hp top outer q (proj1 Ro)(proj1(proj1 Group q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End Qz351d.

Module Qz351e.
Import Qz212b Qz212a Qzf0e.
Import Qz3513 Qz3514 Qz351d Qz34bc Qz3206 Qz1847 Qza01.
Import Qz1a0.
Import Qz18b3 Qz9b Qzd81.
Import Qz33fd Qz3342 Qz3302 Qz3262 Qz190f Qz18bb Qzd80 Qz265b Qzc8c Qz13fa Qz257 Qz2ef Qz13fc.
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
Import Qz1cd0 Qz228a Qz22cc Qz22ad Qz1a70 Qz22bc Qz10bb Qzd77 Qz12c Qzd Qz45e Qz200 Qz136 Qz1eda Qz11a8 Qz1e Qz1abf Qz1abb Qz7ca Qz30f Qz1d0 Qz130e Qz1170 Qz2ed1 Qz2ebf Qz30e6 Qz31ca Qz3261 Qz1e3 Qzd81 Qzf Qz1029 Qz15 Qz9b.
Import Qz31cc Qz3249.
Import Qz33fc Qzd6c Qz819 Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem registered_store_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet (stop:word 64)(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n kb+128<=w2n log ->
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
Qz1d0.entry_call x(strlit "set_storage")args p ls rt ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
(forall a len,message_table_regions bs pl rows n bo arr tx log builder fence first a len ->owns a len) ->
creation_journal_bounds bs tx log bo arr floor ->
under_output start frame_dispatch_call sys ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n(block_key_address bs)+59<=w2n tx ->w2n msg+176<=w2n packet ->owns packet(w2n stop-w2n packet) ->
(forall b len,X b len ->owns b len) ->
G x ->R x ->
(store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X /\G z /\R z) /\
(forall rec,startup_stack x ev rec ->startup_stack z ev rec).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle
G R Sub Bounds (out & InitOut & Root) Nib Sp Pl Gap Space Packet Incl Rx Reads.
enough(Post:G z /\ (forall rec,startup_stack x ev rec ->startup_stack z ev rec)).
{ split;[|exact(proj2 Post)].
refine(registered_store_write_exit input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
cell dir floor packet stop owns D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle Sub Bounds Rx Reads (proj1 Post)). }
destruct Track as(Input & Mode0).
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
assert(Mode:Qz11a8.lookup_key s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(key_facts_of_lookup s bs tx target Ix Mode)as(T & Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
destruct Init as(RT & item & address & inner & _ & _ & _ & _ & Rows & Sep).
assert(Away:forall q,List.In q inner ->apart_from X q).
{ intros q I b n0 d size O;exact(Sep q I b n0 d size (or_introl O)). }
enough(RowsPost:G z /\ (forall child rec,frame_record child ->startup_stack s child rec ->four_word_value s ->startup_stack z child rec)).
{ split;[exact(proj1 RowsPost)|].
intros rec Live.
exact(proj2 RowsPost ev rec Fr (startup_stack_frame_eq x s ev rec eq_refl Live)
(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Map) At) En)). }
refine(registered_write_rows input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first first address inner target kb v X sys
cell dir floor packet stop owns D Sys (reached_trans _ _ _ _ _ _ Path Visit) U Pair Rows RT Away Room Low B L Addr Key ModeKey Run Time Query
(ex_intro _ out(conj InitOut(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Path Visit))))
Nib Sp Pl Bounds Gap Space _ (transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x s eq_refl Rx)
(covered_same _ _ _ _ x s eq_refl Reads) _).
- intros b len [A|(-> & ->)];[exact(Sub b len A)|exact Packet].
- intros en fin M Ge Ce Re Ad K Ox Pos Tail.
exact(registered_storage_update en fin bs pl rows n bo arr tx log buf msg fence first first kb address inner target v X
cell dir floor packet stop owns Sub Incl Bounds Ge Ce M Re B L Ad K Ox Pos Tail Away).
Qed.
End Qz351e.

Module Qz351f.
Import Qz2165 Qz2184 Qz2183 Qzf0e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz505 Qz1d8a Qz2163 Qz2164 Qz10bb Qzd Qz257 Qz37d Qz136 Qz2da Qz483 Qz487 Qz1c45 Qz1974 Qz1e Qz95b Qz959 Qz2ef Qz95a Qza1 Qz30f Qz1d0 Qz1248 Qz1e3 Qzf Qz1029.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem sstore_joint_flow {F}(h t:state 64 F) ev rec (P:state 64 F->Prop) r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,mapped x ->operand_heap x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
(forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->startup_stack x ev rec ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec) ->
P h ->startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->P t /\startup_stack t ev rec.
Proof.
intros M Ev Fr Move Write Stack Init Entry Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active L))Ev). }
refine(mapped_lexical_check opcode h (fun u=>P u /\startup_stack u ev rec) sstore_leaf sstore_calls M _ _ _ sstore_checked r t (conj Init Entry) Run _).
- intros x y Mx Eq D B (Px & Sx);split;[|exact(startup_stack_data x y ev rec Eq Sx)]. refine(Move x y Mx _ Px).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L (Px & Sx) Body Flow.
split;[|exact(sstore_leaf_stack h x z ev rec q o (proj1 M)(proj1 Sx)Fr Check L Body Flow Sx)].
exact(Move x z(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))
(sstore_leaf_heap h x z ev q o (proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L (Px & Sx) En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold sstore_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|exact(startup_stack_data x z ev rec Eq Sx)].
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ split;[|exact(sstore_frame_stack x z ev rec f args body ls rt o Mx Fr Sx Gas En Body Flow)].
exact(Move x z Mx(sstore_frame_call x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow)Px).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))sstore_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[|exact(Stack site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia))].
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qz351f.

Module Qz3520.
Import Qz2165.
Import Qz351f Qz2185 Qz1d8a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz2183 Qz2184 Qz1db0 Qz12c Qzd Qz1727 Qz96 Qz136 Qz169f Qz483 Qz1e Qzd5 Qzf0e Qz30f Qz1d0 Qzf Qz1029 Qza01 Qz84f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem sstore_joint_tables {F}(h t:state 64 F) ev rec r lower kb bs (P:state 64 F->Prop):
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,mapped x ->operand_heap x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->startup_stack x ev rec ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec) ->
P h ->startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->P t /\startup_stack t ev rec.
Proof.
intros M Ev Fr Move Step Key Fit Room Sk Write Pre Init Run Good Time.
refine(sstore_joint_flow h t ev rec P r lower M Ev Fr Move Step _ Pre Init Run Good Time).
intros site f args x body ls rt v z W L Here Ix Px En Body Bound.
assert(NoWrap:w2n(block_key_address bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x /\ (unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) \/ startup_stack z ev rec).
{ destruct W as[<-|[<-|I]].
- destruct(storage_key_around guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G & Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C (Sk site x L) NoWrap Body)as(G & _ & _ & _ & Frame & _).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Ix Px En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
refine(sstore_stack_cells_keep x z ev rec G _ Px);intros j J.
destruct Fr as(Lo & Hi & _);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply frame_slot_offset;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold gas_cell;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End Qz3520.

Module Qz3521.
Import Qz3520 Qz2185 Qzf0e.
Import Qz2ef.
Import Qzd81 Qzd80 Qz34bd.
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
Import Qz24a0 Qz1f2f Qz2118 Qz24ad Qz214d Qz2150 Qz2165 Qz2151 Qz1f2b Qz2172 Qzd77 Qzd Qz37d Qz136 Qzd6c Qz483 Qz1c45 Qz1e Qze13 Qz30f Qz1d0 Qz30e6 Qz31ca Qzf Qz1029 Qza01 Qz84f Qz9b.
Import Qz31cc Qz3249.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Import Qz13fd Qz2ea6 Qz322b Qz34be Qz34bc Qz3342 Qz3302 Qzd77 Qz18bb Qz18b3 Qz190f Qzd7d Qz1a0 Qz9b Qza0 Qz819.

Import Qz34b8 Qz192d Qz1a8a Qz1d8a.
Theorem registered_store_flow (h t:state 64 HostMemory.HostMemory) ev bs pl rows n bo arr tx log buf msg fence first kb ws lower r
cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
let I:=fun x=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\G x /\Read x in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->I t /\
(forall rec,startup_stack h ev rec ->w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->I x ->startup_stack x ev rec ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec) ->
startup_stack t ev rec).
Proof.
intros builder G Read I Sub Room Bounds AreaBound M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 HostMemory.HostMemory,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y /\(Read x -> Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split;[exact(payment_below_heap bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys (fun a Bound=>W a (N.le_trans _ _ _ Bound Max)) Rx)|].
intro C;refine(covered_band dir tx (w2n arr+128) sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q (_ & Eq);apply W;lia. }
assert(Move:forall x y,mapped x ->operand_heap x y ->I x ->I y).
{ intros x y Mx Op (Pre & Rx & C).
pose proof Op as(Gl & D & B & W).
destruct(Older x y Mx D B ltac:(intros;now rewrite Gl) W Rx)as(Ry & Cy).
exact(conj(store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Op Pre)(conj Ry(Cy C))). }
enough(Step:forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->I x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z).
{ split;[exact(sstore_flow h t ev I r lower M Ev Fr Move Step Init Run Good Time)|].
intros rec Stack Fit RoomSk Keep.
exact(proj2(sstore_joint_tables h t ev rec r lower kb bs I M Ev Fr Move Step Kb Fit RoomSk All Keep Init Stack Run Good Time)). }
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof Pre as(Bundle & Rx & ReadX).
destruct Bundle as(RT & item & address & inner & (Place & Prefix) & Loc & High & Clear & Rows & Sep).

pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(cache_slot_below_block x ws bs item (proj1 Prefix) Place)as(_ & Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct Eff as[S|W].
{ refine(Move x z Mx _ Pre).
refine(conj Gl(conj D(conj B _))). intros a EndA;apply S;intro Bad;pose proof(stack_cells_high ev a Fr Bad);change(w2n a+8<=w2n heap_limit)in EndA;lia. }
split.
2:{ assert(Rz:Read z).
{ refine(covered_band dir tx (w2n arr+128) sel x z Mx ReadX _ D B _ _ _).
- intros h0 H;exists h0;split;[unfold heap_ptr_at;now rewrite Gl|lia].
- now rewrite Gl.
- now rewrite Gl.
- intros p len O Lo _ y (Ly & _);pose proof Bounds as(_ & JBound & ArrBound & _);destruct W as[W|W];apply W;right;lia. }
split;[|exact Rz].
destruct W as[Words|Block].
2:{ exact(registered_key_area x z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet _
Mx Gl D B Block (fun p len O=>Sub p len (or_introl O)) AreaBound Bounds Rx). }
pose proof Bounds as(_ & JBound & ArrBound & TxBound & FloorBound).
assert(SafePrefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp0 & os & fs & warm0 & H & Al & Max & BL & TL & MF0 & Fst & Limit & _).
split.
* refine(registered_heap_above x z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) (w2n bs)
(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (proj1 Rx) SafePrefix (N.le_refl _) ltac:(lia) ltac:(lia) _ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
* assert(show_fence:w2n fence<=w2n hp0)by lia. refine(payment_links_window x z bs tx msg fence first hp0 hp0 owns hp0 0 (w2n bs)
(proj1(proj1 Rx)) H _ (N.le_refl _) (or_introl (show_fence)) (or_intror eq_refl) _ _ D B (N.le_refl _) (or_intror SafePrefix) _ (proj2 Rx)).
-- unfold heap_ptr_at;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
}
destruct(readable_storage_buffer_records_keep x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix Gl D B (or_intror W))as(_ & _ & _ & _ & Post).

split.
* refine(buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _ sel RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
* exists item,address,inner;refine(conj (conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++ exact(evm_buffer_rows x z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner kb
K88 ltac:(lia) Before After Gl D B Early Rows).
++ exact(key_buffer_rows x z bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first (w2n tx) inner
(proj1 Order) Gap After Gl D B Block Rows).
Qed.
End Qz3521.

Module Qz3522.
Import Qzd77.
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
Import list.
Import Qzd80 Qze0e Qz24a0 Qz1a70 Qz1dae Qz1db4 Qz1daf Qz1db0 Qz1f32 Qz1724 Qzf11 Qzf1f Qz12c Qzd Qz170a Qzf2b Qz1b8 Qz170d Qz1727 Qz170f Qz136 Qz1f45 Qz169f Qz483 Qz1033 Qzf32 Qz1f41 Qz1f44 Qz2e93 Qzf33 Qz1e Qze13 Qze02 Qzd5 Qz959 Qzb0 Qz17dd Qz1ac2 Qz2ef Qz8a Qz95a Qz30f Qz1d0 Qza0 Qz2eb8 Qz769 Qz18d2 Qzd81 Qz1a68 Qzf20 Qzf Qz819 Qza12 Qz1029 Qz13fe Qza01 Qz84f Qz1726 Qz848 Qz1a0 Qzc7 Qz9b.
Import Qz1701.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Import Qz34b8 Qz34bb Qz3302 Qz3342 Qz13fc.
Import Qz34bc Qz34bd Qz18bb Qz18b3 Qz190f Qzd7d Qz2ea6 Qz1a8a Qz192d Qz265b Qz171b Qz1716 Qzd81 Qza0.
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
Import Qz1cdf Qzd77 Qzd Qzf2b Qz1727 Qz136 Qz169f Qzd6c Qzf33 Qz1e Qze13 Qz2ef Qz30f Qz1d0 Qz2e7b Qz30e6 Qz31ca Qz324d Qzf Qz1029 Qza01 Qz84f.
Import Qz31cc Qz3249.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Import Qz324e.
Theorem registered_store_warm (h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
(sel owns:word 64->N->Prop) site args body ls rt v cell dir floor packet (stop:word 64):
let builder:=BuilderKeyBuffer buf in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Qz1d0.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall p len,message_table_regions bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->
(forall p len,sel p len ->owns p len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
G x ->Read x ->store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\G z /\Read z.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run G Read Sub Incl Early Bounds Rx ReadX.
split;[exact(proj1(store_warm_site h x z bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
sel site args body ls rt v M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run))|].
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x e eq_refl Rx)as Rc.
destruct(registered_warm_storage e z bs pl rows n bo arr tx log buf msg fence first ev fl c d v cell dir floor packet _ owns sel
ltac:(lia) Mx Fr Name (All site x Lex) (child_access_rows_frame x e fl ev c d eq_refl Car) L
Order (runtime_subset e bs tx msg fence first _ owns (proj1(proj1 Rc)) Sub) Run Sub Early Bounds Incl
(conj(proj1 Rc)(conj(proj2 Rc)(covered_same _ _ _ _ x e eq_refl ReadX))))as(R & LinksZ & ReadZ).
exact(conj(conj R LinksZ)ReadZ).
Qed.
End Qz3522.

Module Qz3523.
Import Qz2ebf.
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
Import Qz1cde Qz1cd5 Qz1f55 Qz1ab8 Qz1aaa Qz2110 Qz309 Qz257 Qz2e83 Qz45f Qz1a9f Qz200 Qz26 Qz465 Qz1210 Qz1e Qze13 Qz2ef Qz7ca Qz13ec Qz30f Qz1d0 Qz130e Qz2e9c Qz2ecd Qzc8c Qz1e3 Qzdff Qzf Qz819 Qza12 Qz15 Qza01 Qz1a0.
Import Qz2e75 Qz21cc.
Import Qz45e Qz20d4 Qz1a9c Qzd6c Qz281 Qz2ece Qz2ed3 Qz2ed1 Qz9b.
Import Qz21ff.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz13fc Qz14fd.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3300 Qz2b8d.
Theorem registered_storage_witness input ctxt s0 fuel sys s t lower ws item bs pl rows n bo arr tx log buf msg fence first ret
cell dir floor packet bytes (owns sel:word 64->N->Prop) hp old fresh warm:
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
live_cache s ws item ->reader_ready s ws ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
apart_from(read_segments bs tx msg ((old++fresh)++warm))item ->
covered_reads dir (w2n arr+128) (w2n tx) sel s ->cache_clear_of sel s ->(forall b len,sel b len ->24<=len) ->w2n bs<=w2n arr+128 ->
G s ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros builder G D start Sys At U P Work WS Live Reader Lay Sub Away Read ClearCache Sizes Early ((_ & Cat) & Links) Run Time.
pose proof Live as(h & Ptr & _ & _ & Min & WC).
set(tables:=(old++fresh)++warm)in *.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & Gr & _).
assert(Group:reusable_instance_group s hp(message_table_regions bs pl rows n bo arr tx log builder fence first)tables).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R & Sep);split;[exact R|].
intros b len x size O Seg;exact(Sep b len x size (Sub b len O) Seg). }
destruct Read as(h0 & parts & records & zones & ix & H0 & Frozen & Areas).
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
set(X:=fun b len=>read_segments bs tx msg tables b len \/
(directory_read_piece s hp dir parts records zones b len \/instance_segments ix b len)).
assert(Clear:apart_from X item).
{ intros b len x size [R|R] Seg;[exact(Away b len x size R Seg)|].
exact(ClearCache ws item Live b len (proj1(Areas b len R)) x size Seg). }
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Sponge & _ & _ & nib & K & Space).
pose proof(dispatch_nibble_origin input ctxt s0 fuel sys after_storage_mark s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]]|Selected];try solve[lia].
2:{ destruct(Areas b len Selected)as(Pick & Lo & Hi);specialize(Sizes b len Pick);lia. }
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base & _ & Stride & Ready) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n sponge_frontier)with 2701132496 in Sponge;lia. }
destruct(dispatch_after_mark_cache input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)
as(stop & next & Top & Ready & AwayPost & Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(heap_run_post Qz15.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al).
unfold heap_ptr_at in Top;rewrite Top in Ptr;injection Ptr as <-.
assert(Names:forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qz1ab8.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & Q & Span).
unfold heap_ptr_at in Q;rewrite Top in Q;injection Q as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Frame:forall b len a,X b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold contained_word in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
assert(Cells:forall a,lookup_layout_cell bs tx msg tables a ->memory t a=memory s a).
{ intros a [C|[C|[C|(r & b & len & I & Sg & C)]]].
+ apply(Frame bs 80 a);[left;left;auto|exact C].
+ apply(Frame tx 72 a);[left;right;left;auto|exact C].
+ apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+ apply(Frame b len a);[left;do 3 right;exists r;auto|exact C]. }
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Cells.
destruct C as[B|[T|[MsgCell|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;unfold storage_witness_keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;unfold storage_witness_keys;cbn;tauto).
split.
- split.
+ refine(keep_lookup_rows s bs tx msg fence first hp old fresh warm owns Lay t stop Top Al Span BG TG Dom Byte _).
exact Cells.
+ refine(frozen_cold_catalog s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp stop old fresh warm
(w2n tx) parts records zones ix Ms Cat Lay Cold Top (proj1 Span) (Names _ _) (Names _ _) Dom Byte Frozen _).
* unfold storage_witness_keys;cbn;tauto.
* unfold storage_witness_keys;cbn;tauto.
* intros b len Pick a C;exact(Frame b len a (or_intror Pick) C).
- exact(payment_cold_growth s t bs tx msg fence first hp stop old fresh warm owns Lay Cold Top (proj1 Span)
(eq_trans BG Bs)(eq_trans TG Ts) Dom Byte Links).
Qed.
End Qz3523.

Module Qz3524.
Import Qz483 Qz30f.
Import List.
Import Qz9b.
Import Qzd7d Qz176e.
Import ListNotations.
Import Qz819 Qz1d0 Qz487 Qza0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz987 Qz988 Qz84d Qzd Qzb Qz1904 Qz12dc Qz1e Qz2ef Qz81c Qz95a Qz3208 Qz1a91 Qzf Qz848 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Parameters.
Import Qzd80 Qz1f11 Qz1f12 Qz1a8f Qz1a8e Qzd77 Qz12c Qz96 Qzc45 Qz34c4 Qz18bb Qzd81 Qzf20 Qza12 Qz1a0 Qzd7b Qz89e Qze32 Qz18b3 Qze6a Qzf0f Qz1a72.

Import Qz9a9 Qz24aa Qz34bc.

Theorem registered_storage_block_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop key result (owns:word 64->N->Prop):
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
mapped s ->readable_block s bs key ->
has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
G s ->G t.
Proof.
intros G Sub M Ready K Run Init.
pose proof(proj1(proj1 Init))as Tables.
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(readable_block_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj Rq(conj(truncate_row_frame s en h r Entry Row)Q)). }

destruct(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s en Entry Init)as(Live & Links).
apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin t Exit).
split.
- exact(proj1(registered_mark_set en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop tab key (n2w 1) ret owns
Sub Me Live (or_introl SlotE) (linked_mark_support en owns tab key TargetE) T Key V Body)).
- assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
exact(payment_runtime_set_by en fin bs tx msg fence first owns true account_index_table
tab key (n2w 1) ret (proj1 Live) B T0 Links (fun _=>eq_refl) ltac:(apply in_or_app;right;left;reflexivity)
SlotE Me T Key V (or_introl TargetE) Body).
Qed.
End Qz3524.

Module Qz3525.
Import Qz3342 Qz3302 Qz13fc Qz258 Qz3bb Qz2118 Qz1f5c.
Import Qz265b.
Import Qz848 Qz31dc Qz3169 Qz31d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz9a8 Qzd80 Qze0e Qz1f37 Qz1f0e Qz1cdf Qz1f5c Qz22ae Qz2118 Qz24aa Qz1f2b Qz1cdd Qz1f5e Qz1cdb Qzd Qz170a Qzb Qz197 Qz1b8 Qz170d Qz1727 Qz1a9c Qz169f Qzd6c Qz1e Qze13 Qzd5 Qza0 Qz2ed9 Qz2eda Qzf Qz819 Qz1029 Qza01 Qz84f Qz1726 Qz1aef Qz1a0 Qzc7.
Import Qz1a70 Qz18d2 Qz24a0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.

Import Qz34b8 Qz34ce Qz34bc Qz190f Qz18bb Qz18b3.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.


Theorem registered_storage_prefix (c t:state 64 F) addr v:
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->G c ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
has_word mid(strlit "addr")addr /\G mid /\(readable_block c bs addr ->readable_block mid bs addr) /\
(forall w item kb sel,
88<=w2n w ->cache_prefix c w item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
cache_placed c w bs ->covered_reads dir (w2n arr+128) (w2n tx) sel c ->
(forall b len,sel b len ->owns b len) ->
cache_prefix mid w item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_placed mid w bs /\covered_reads dir (w2n arr+128) (w2n tx) sel mid).
Proof.
intros M Addr Sk Order Early Inv Run.
assert(Sub:forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros;apply Cover;now left).
pose proof(proj1 M)as C.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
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
- pose proof(registered_key_area c x1 bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M G1 D1 B1 (fun ptr W=>U1 ptr W) Sub Early Bounds Inv)as Iu.
assert(Mu:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(K:has_word x1(strlit "k")(block_key_address bs))by apply bind_same.
destruct(proj1(proj1 Iu))as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member x1 tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(returning_mark_read x1 mid 24 "k" tx (table_address q) (block_key_address bs) (proj1 Mu) Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x1 en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(Bound:gas_cell en tx(record_offset spec)=Word(table_address q)).
{ change(gas_cell(state_frame en)tx 24=Word(table_address q));rewrite Entry;exact(proj2 Slot). }

pose proof(transient_query bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(owned_transaction_mark en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (table_address q) (block_key_address bs) (n2w 1) r owns spec
Cover Me (proj1 Ie)(proj2 Ie) Member ltac:(cbn;tauto) Bound Query Tab Key Val Ev)as(Done & _).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as EndReg.
split;[exact EndReg|].
set(builder:=BuilderKeyBuffer buf).
assert(Rc0:runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first)
by exact(runtime_subset c bs tx msg fence first _ owns (proj1(proj1 Inv)) Sub).
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
split.
{ intro Original.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Original))as Kz.
exact(transaction_readable_block x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
Rx (readable_block_frame z1 x1 bs addr eq_refl Kz) Mu K Mark). }
intros w item kb sel Low Cache Placed Read Inc.
pose proof(proj1 Iu)as(Tables & _).
pose proof Tables as(hp & os0 & fs0 & wa0 & H & Al & Lim & _ & _ & _ & _ & _ & Bsg & Tsg & _).
destruct(proj2 Iu bs tx Bsg Tsg)as(_ & Fields & _).
destruct(linked_storage_mark x1 mid bs tx msg fence first owns
ltac:(apply Sub;left;left;left;auto) ltac:(apply Sub;left;right;auto) ltac:(apply Sub;right;auto)
Mu Tables ltac:(apply Sub;left;apply active_key_region)
(Fields (Build_record_table 24 52 56 32) ltac:(cbn;tauto)) Order K Mark)as(_ & Hold & Preserve).
split;[exact(Preserve w item kb pl rows n bo arr log builder
(cache_code_key_frame c x1 w item kb bs pl rows n bo arr tx log builder msg fence first Cache Order G1 D1 B1 U1))|].
split.
+ refine(cache_placed_slab c mid w bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros a LowA HighA;transitivity(memory x1 a).
* apply(Hold (n2w 88)(w2n bs+80-88));[apply Sub;left;left;do 5 right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
* apply U1;left;destruct Order;lia.
+ destruct(checked_success_heap_growth (mark_read_call 24 "k") x1 mid hp None ltac:(vm_compute;reflexivity) Mu H Al Lim Mark Logic.I)as(top & Ptr & _ & Grow & _).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Byte & _).
assert(Gx:globals x1=globals c)by exact G1.
refine(covered_band dir tx (w2n arr+128) sel c mid M Read _ (eq_trans Dom D1) (eq_trans Byte B1) _ _ _).
* intros h1 E;unfold heap_ptr_at in E,H;rewrite Gx,E in H;injection H as <-;exists top;auto.
* transitivity(FLOOKUP(globals x1)(strlit "bal_accounts"));[|now rewrite Gx].
exact(full_globals_sound _ _ (@checked_keys_sound F (strlit "bal_accounts")) (mark_read_call 24 "k")
ltac:(vm_compute;reflexivity) x1 mid _ (proj1 Mu) Mark).
* transitivity(FLOOKUP(globals x1)(builder_index_name false));[|now rewrite Gx].
exact(full_globals_sound _ _ (@checked_keys_sound F (builder_index_name false)) (mark_read_call 24 "k")
ltac:(vm_compute;reflexivity) x1 mid _ (proj1 Mu) Mark).
* intros b0 len O Lo _ a Cell;rewrite(Hold b0 len a (Inc b0 len O) Cell).
apply U1;right;unfold contained_word in Cell;lia.
Qed.
End Lookup.
End Qz3525.

Module Qz3526.
Import Qzd7d.
Import Qz31de Qz3169 Qzf2c.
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
Import Qz1f0e Qz1cdf Qz1f5c Qz2118 Qz20f8 Qz21ad Qz24aa Qz24b0 Qz24ab Qz1d89 Qz1cdd Qz1f48 Qzd Qzb Qz1a9c Qz200 Qz26 Qzd6c Qz1e Qze13 Qz2ef Qz7ca Qz13ec Qz1dd Qz1d0 Qza14 Qz130e Qza0 Qz2e75 Qz2eca Qz2ecb Qz3238 Qz30e3 Qzc8c Qzd81 Qzf Qz819 Qza12 Qz15 Qz1a0.
Import Qz1a70 Qz18d2 Qzd80.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2ebf.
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
Import Qz1cde Qz1cd5 Qz1f55 Qz1ab8 Qz1aaa Qz2110 Qz309 Qz257 Qz2e83 Qz45f Qz1a9f Qz200 Qz26 Qz465 Qz1210 Qz1e Qze13 Qz2ef Qz7ca Qz13ec Qz30f Qz1d0 Qz130e Qz2e9c Qz2ecd Qzc8c Qz1e3 Qzdff Qzf Qz819 Qza12 Qz15 Qza01 Qz1a0.
Import Qz2e75 Qz21cc.
Import Qz45e Qz20d4 Qz1a9c Qzd6c Qz281 Qz2ece Qz2ed3 Qz2ed1 Qz9b.
Import Qz21ff.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz13fc Qz14fd.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3300 Qz2b8d.
Import Qz3523 Qz3524 Qz3342 Qz34bc Qz1569 Qz258 Qz3bb Qz1aef Qzd77.
Theorem registered_placed_reader body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(body=function_body guestFn_get_storage_original \/body=read_storage_suffix) ->
reached Qz15.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->cache_placed c ws bs ->
cache_record_gaps bs tx msg item ->storage_key_order bs tx ->readable_block c bs addr ->has_word c(strlit "addr")addr ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
covered_reads dir (w2n arr+128) (w2n tx) sel c ->cache_clear_of sel c ->
(forall b len,sel b len ->owns b len) ->w2n bs<=w2n arr+128 ->
G c ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->G t.
Proof.
intros builder G D start Choice Sys At U P Work WS Cache Placed Loc Order Key Addr Sub Cover Clear Incl Early Init Run Cut.
assert(Frame:forall u z,state_frame z=state_frame u ->G u ->G z)
by(intros u z;apply(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns)).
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
- exact(Frame c t E Init).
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
pose proof(Frame c mark Entry Init)as Rm.
pose proof(Frame marked before Next
(registered_storage_block_mark mark marked bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr val owns Sub Mm Rk A Write Rm))as Rb.
assert(Cov:covered_reads dir (w2n arr+128)(w2n tx) sel marked).
{ pose proof(proj1(proj1 Rm))as(hp & os & fs & wa & H & Al & Lim & _).
destruct(checked_success_heap_growth (function_body guestFn_record_pre_state_read) mark marked hp (Some(panSem.Return val)) ltac:(vm_compute;reflexivity) Mm H Al Lim Write Logic.I)as(top & Ptr & _ & Grow & _).
destruct(evaluate_invariants _ _ _ _ Write)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel mark marked Mm (covered_same _ _ _ _ c mark Entry Cover) _ Dom Byte _ _ _).
- intros h E;unfold heap_ptr_at in E,H;rewrite H in E;injection E as <-;exists top;auto.
- exact(full_globals_sound _ _ (@checked_keys_sound HostMemory.HostMemory (strlit "bal_accounts")) (function_body guestFn_record_pre_state_read)
ltac:(vm_compute;reflexivity) mark marked _ (proj1 Mm) Write).
- exact(full_globals_sound _ _ (@checked_keys_sound HostMemory.HostMemory (builder_index_name false)) (function_body guestFn_record_pre_state_read)
ltac:(vm_compute;reflexivity) mark marked _ (proj1 Mm) Write).
- intros b len O _ _ a Cell.
exact(proj2(readable_storage_mark_owned mark marked bs tx msg fence first addr val owns Mm Rk A Write (proj1(proj1 Rm))
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) ltac:(apply Sub;left;right;auto)) b len a (Incl b len O) Cell). }
pose proof(proj1 Cache)as Live.
destruct Cb as(Lb & _ & _ & hq & old2 & fresh2 & warm2 & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl2 & Tr2 & Wa2 & G2 & _) & Sep).
pose proof(proj1(proj1 Rb))as(hp & old & fresh & warm & Lay).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BlT & TrT & WaT & GT & _ & Bounds).
assert(Eo:old2=old).
{ apply(reusable_bound_rows_agree before hq hp bs _ _ _ Bl2 BlT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(reusable_bound_rows_agree before hq hp tx _ _ _ Tr2 TrT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(reusable_bound_rows_agree before hq hp msg _ _ _ Wa2 WaT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.

apply(Frame done_ t Exit).
refine(registered_storage_witness input ctxt s0 k sys before done_ lower ws item bs pl rows n bo arr tx log buf msg fence first v
cell dir floor packet _ owns sel hp old fresh warm D Sys Path U P Work WS Lb Ready Lay (fun b len O=>Sub b len(or_introl O)) _
(covered_same _ _ _ _ marked before Next Cov) _ (fun b len O=>proj1(proj2(Bounds b len(Incl b len O)))) Early Rb Read Time).
+ intros b len d size I Seg.
destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & In & Part)]]].
* destruct(proj1(Loc d size Seg));destruct Order;unfold segment_apart;lia.
* exact(proj1(proj2(Loc d size Seg))).
* exact(proj2(proj2(Loc d size Seg))).
* destruct(Sep r In d size b len (or_intror Seg) Part);[right|left];assumption.
+ intros w q L;destruct(live_cache_unique before ws item w q Lb L)as(-> & ->);exact(Clear ws item Live).
Qed.
End Qz3526.

Module Qz3527.
Import Qzd7d.
Import Qz31de Qz3169 Qzf2c.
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
Import Qz1f0e Qz1cdf Qz1f5c Qz2118 Qz20f8 Qz21ad Qz24aa Qz24b0 Qz24ab Qz1d89 Qz1cdd Qz1f48 Qzd Qzb Qz1a9c Qz200 Qz26 Qzd6c Qz1e Qze13 Qz2ef Qz7ca Qz13ec Qz1dd Qz1d0 Qza14 Qz130e Qza0 Qz2e75 Qz2eca Qz2ecb Qz3238 Qz30e3 Qzc8c Qzd81 Qzf Qz819 Qza12 Qz15 Qz1a0.
Import Qz1a70 Qz18d2 Qzd80.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2ebf.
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
Import Qz1cde Qz1cd5 Qz1f55 Qz1ab8 Qz1aaa Qz2110 Qz309 Qz257 Qz2e83 Qz45f Qz1a9f Qz200 Qz26 Qz465 Qz1210 Qz1e Qze13 Qz2ef Qz7ca Qz13ec Qz30f Qz1d0 Qz130e Qz2e9c Qz2ecd Qzc8c Qz1e3 Qzdff Qzf Qz819 Qza12 Qz15 Qza01 Qz1a0.
Import Qz2e75 Qz21cc.
Import Qz45e Qz20d4 Qz1a9c Qzd6c Qz281 Qz2ece Qz2ed3 Qz2ed1 Qz9b.
Import Qz21ff.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz13fc Qz14fd.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3300 Qz2b8d.
Import Qz3523 Qz3524 Qz3342 Qz34bc Qz1569 Qz258 Qz3bb Qz1aef Qzd77.
Import Qz3525 Qz3526 Qz190f Qz1029 Qz84f.

Theorem registered_current_storage input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->88<=w2n ws ->
reached Qz15.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->cache_placed c ws bs ->
cache_record_gaps bs tx msg item ->storage_key_order bs tx ->readable_block c bs addr ->has_word c(strlit "addr")addr ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
covered_reads dir (w2n arr+128) (w2n tx) sel c ->cache_clear_of sel c ->
(forall b len,sel b len ->owns b len) ->
G c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->G t.
Proof.
intros builder G D start Sk Early Bounds Room Low Sys At U P Work WS Cache Placed Loc Order Key Addr Sub Cover Clear Incl Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)as Mc.
destruct(registered_storage_prefix bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns
Sub Room Bounds c t addr v Mc Addr Sk Order Early Init Run)as(mid & last & Path & Tail & Exit & Name & I & Keep & Carry).
destruct(Carry ws item kb sel Low Cache Placed Cover Incl)as(Cm & Pm & Rm).
apply(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last t Exit).
refine(registered_placed_reader read_storage_suffix input ctxt s0 k lower sys mid last bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop owns sel D (or_intror eq_refl) Sys (reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Path))
U P Work WS Cm Pm Loc Order (Keep Key) Name Sub Rm _ Incl ltac:(destruct Order;lia) I Tail Cut).
intros w q L;destruct(live_cache_unique mid ws item w q (proj1 Cm) L)as(-> & ->).
exact(Clear ws item (proj1 Cache)).
Qed.
End Qz3527.

Module Qz3528.
Import Qz257 Qz13fa.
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
Import Qz21ad Qz24aa Qz1a70 Qz1cdd Qz1f5e Qz2172 Qzd77 Qzd Qzb Qz1a9c Qz200 Qzd6c Qze13 Qz7ca Qz1d0 Qz130e Qz31cc Qz2e75 Qz323a Qz30e3 Qz3239 Qz30e6 Qz31ca Qzf Qz819 Qza12 Qz15 Qza01 Qz84f Qz1a0.
Import Qz3259 Qz33f8 Qz2e88 Qz2e86 Qz1ba7 Qz1cdf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzd7d.
Import Qz31de Qz3169 Qzf2c.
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
Import Qz1f0e Qz1cdf Qz1f5c Qz2118 Qz20f8 Qz21ad Qz24aa Qz24b0 Qz24ab Qz1d89 Qz1cdd Qz1f48 Qzd Qzb Qz1a9c Qz200 Qz26 Qzd6c Qz1e Qze13 Qz2ef Qz7ca Qz13ec Qz1dd Qz1d0 Qza14 Qz130e Qza0 Qz2e75 Qz2eca Qz2ecb Qz3238 Qz30e3 Qzc8c Qzd81 Qzf Qz819 Qza12 Qz15 Qz1a0.
Import Qz1a70 Qz18d2 Qzd80.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2ebf.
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
Import Qz1cde Qz1cd5 Qz1f55 Qz1ab8 Qz1aaa Qz2110 Qz309 Qz257 Qz2e83 Qz45f Qz1a9f Qz200 Qz26 Qz465 Qz1210 Qz1e Qze13 Qz2ef Qz7ca Qz13ec Qz30f Qz1d0 Qz130e Qz2e9c Qz2ecd Qzc8c Qz1e3 Qzdff Qzf Qz819 Qza12 Qz15 Qza01 Qz1a0.
Import Qz2e75 Qz21cc.
Import Qz45e Qz20d4 Qz1a9c Qzd6c Qz281 Qz2ece Qz2ed3 Qz2ed1 Qz9b.
Import Qz21ff.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz13fc Qz14fd.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3300 Qz2b8d.
Import Qz3523 Qz3524 Qz3342 Qz34bc Qz1569 Qz258 Qz3bb Qz1aef Qzd77.
Import Qz3525 Qz3526 Qz190f Qz1029 Qz84f.

Import Qz3527 Qz33f9.

Theorem registered_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v
cell dir floor packet stop (owns sel:word 64->N->Prop):
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
88<=w2n ws ->w2n ws<=w2n bs ->G c ->R c ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_key_order bs tx ->readable_block c bs addr ->has_word c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=function_body guestFn_get_storage_original \/
(body=read_storage_body /\w2n(block_key_address bs)+64<=w2n log /\remaining_links c tx /\
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
store_bundle c bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\cache_motion c t /\
G t /\R t /\
forall base len watch,sel base len ->w2n(block_key_address bs)+64<=w2n base ->
contained_word base len watch ->memory t watch=memory c watch.
Proof.
intros G R Sub Incl Room Bounds Buffer Low WS Reg Reads D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
pose proof Bounds as(_ & JB & BA & _).
assert(Early:w2n(block_key_address bs)+64<=w2n arr+128)by lia.
destruct(history_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next & Move & Hold).
refine(conj Next(conj Move(conj _(conj _ Hold)))).
- destruct Init as(_ & item & address & inner & (Place & Cache) & Loc & _ & Clear & _).
assert(Safe:cache_clear_of sel c).
{ intros w q Lq;destruct(live_cache_unique c ws item w q (proj1 Cache) Lq)as(-> & ->);exact Clear. }
destruct Choice as[->|(-> & _ & _ & Sk)].
+ exact(registered_placed_reader _ input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop owns sel D (or_introl eq_refl) Sys At U P Work WS Cache Place Loc Order Key Addr Sub
Reads Safe Incl ltac:(lia) Reg Run Cut).
+ exact(registered_current_storage input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop owns sel D Sk Early Bounds Room Low Sys At U P Work WS Cache Place Loc Order Key Addr Sub Reads Safe Incl Reg Run Cut).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)as Mc.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel c t Mc Reads _ Dom Byte _ _ _).
+ intros h H;unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(returning_marked_heap_floor body c t(w2n hp)v (proj1 Mc)
ltac:(destruct Choice as[->|(-> & _)];reflexivity)
ltac:(destruct Choice as[->|(-> & _)];reflexivity)
ltac:(destruct Choice as[->|(-> & _)];reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (body,c)(proj1 Mc) _ _ _ Run);destruct Choice as[->|(-> & _)];vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (body,c)(proj1 Mc) _ _ _ Run);destruct Choice as[->|(-> & _)];vm_compute;reflexivity.
+ intros b len O Lo _ a Cell;exact(Hold b len a O ltac:(lia) Cell).
Qed.
End Qz3528.

Module Qz3529.
Import Qz2f5e.
Import Qz34b5 Qz3502 Qz2ff0 Qz2378.
Import Qz3503 Qz3504.
Import Qz490.
Import Qz3505 Qz31cd Qz34bf Qz11ad Qz209c Qz1d74 Qzfa Qz1928.
Import Qz350f Qz1a70 Qz18d2 Qz338d.
Import Qz1d87 Qz2448 Qz1f6b Qzd77 Qzf1f Qz2e78 Qz13eb Qz1b30 Qz200 Qz36a Qzfc5 Qz26 Qzd6c Qz2eee Qz2efa Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qz2e75 Qz3300 Qz340c Qz3420 Qz340d Qz2ec5 Qz2ec2 Qz30e2 Qz30e5 Qz30e6 Qz31ca Qz1ba7 Qzf20 Qzf Qz819 Qz1197 Qz15 Qz1a0.
Import Qz3512.
Import Qz45f.
Import Qz3510 Qz212a.
Import Qz1f3f Qz2e7b Qz2185 Qzf0e.
Import Qz351e Qz3206 Qz1847.
Import Qz130e.
Import Qz483 Qz22ad Qz1f41.
Import Qz3521 Qz3522 Qz3528 Qz34bc Qz3302 Qz2ea6 Qz18bb Qzd80 Qz190f Qzd7d Qz265b Qzd81.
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
Import Qzd80 Qz1ae5 Qz21dd Qz1f0e Qz21ff Qz21cc Qz2118 Qz24aa Qz2448 Qz1a70 Qz265b Qz217c Qz1d89 Qz1cdd Qz1f5e Qz10bb Qzd77 Qz12c Qzd Qz2e78 Qz2e79 Qz13eb Qz1b30 Qz45e Qz1f6e Qz200 Qz136 Qzd9f Qzfc5 Qz26 Qz1bc3 Qz1bc4 Qzd6c Qz1c07 Qz1f44 Qzf33 Qz1e Qz95b Qz2ef Qz2ec8 Qz7ca Qz30f Qz1d0 Qz1170 Qza0 Qza1 Qz2ed4 Qz2e75 Qz3251 Qz307e Qz2ecf Qz2ed1 Qz2ebf Qz30e2 Qz30e5 Qz30e6 Qz324b Qz31ca Qz3259 Qz325a Qz3260 Qz324e Qz3262 Qz2ee2 Qz1ba7 Qz1e3 Qzd81 Qzf20 Qzf Qz1029 Qz15 Qza01 Qz84f Qz848 Qz18b3.
Import Qz31cc Qz3263.
Import Qz33f7 Qz33f9 Qz33fd Qz33fe Qz33ff Qz3400 Qz3300 Qz819.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Theorem registered_creation_dispatch op input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
placed_frame_buffer s ev ->readable_target bs tx msg fence first s ev ->(op=240 \/op=245) ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
creation_journal_names s log ->handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
cache_clear_of chosen s ->covered_reads dir (w2n arr+128)(w2n tx)chosen s ->
w2n sponge_frontier<=w2n bs ->
under_output start frame_dispatch_call s ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
let opcode:=function_body(opcode_decl op) in forall h z r,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,z) ->finish_or_error r ->G h ->
G z /\driver_stack_placed z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal (Floor & Order & Handles)
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:cache_clear_of sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s (eq_sym E) Gh)as Gs.
pose proof(runtime_subset s bs tx msg fence first sel owns (proj1(proj1 Gs)) Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 X))as Startup.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Storage) Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/chain_regions s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(history_chain_bundle s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia) Cache).
destruct PacketOwner as(own0 & Rt & Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag & Pin).
destruct(proj2 L)as((fl & Rows) & Child).
destruct(warm_links_from_rows s fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(cut_dispatch_arenas start s lower M (Qz45f.declaration_base _ _ _ D) U Pair Site ltac:(lia))as Arena.

set(d:=(op=?245)%N).
assert(Which:op=(if d then 245 else 240))by(unfold d;destruct Kind as[->| ->];reflexivity).
assert(Decl:opcode=creation_handler d)by(unfold opcode;rewrite Which;destruct d;reflexivity).
rewrite Decl in At,Body.
destruct(registered_creation_entry input ctxt s0 k lower s t h z d r owns fl aa ak ev rec bs pl rows n bo arr tx log builder msg fence first
D U Pair Site Run Time (proj1 X) Fr Gap Buf Arena (proj1 Handles) Target (proj1(proj1 Gs)) (proj2 Gs) Rows Child (proj1 Journal)
At E Body Flow)as(Ctx & Sender & _).
destruct(covered_creation_handler tag O ws kb root stack tail l input ctxt s0 k lower s t h z ev rec bs pl rows n bo arr tx log msg fence first buf d r cell dir floor packet stop owns sel
D Work (proj1 Work) Before After Pin Buffer Journal U Pair Site At Run Time E Nest X Arena Buf
(conj Floor(conj Order Handles)) Target C Ctx Body Flow Sender Under Nib Sp Pl Bounds Room Sub Incl
(conj Gh(covered_same _ _ _ _ s h E Rs)))as((Post & _) & Placed).
exact(conj Post Placed).
Qed.
End Qz3529.

Module Qz352a.
Import Qz3503 Qz3504.
Import Qz490.
Import Qz3505 Qz31cd Qz34bf Qz11ad Qz209c Qz1d74 Qzfa Qz1928.
Import Qz350f Qz1a70 Qz18d2 Qz338d.
Import Qz1d87 Qz2448 Qz1f6b Qzd77 Qzf1f Qz2e78 Qz13eb Qz1b30 Qz200 Qz36a Qzfc5 Qz26 Qzd6c Qz2eee Qz2efa Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qz2e75 Qz3300 Qz340c Qz3420 Qz340d Qz2ec5 Qz2ec2 Qz30e2 Qz30e5 Qz30e6 Qz31ca Qz1ba7 Qzf20 Qzf Qz819 Qz1197 Qz15 Qz1a0.
Import Qz3512.
Import Qz45f.
Import Qz3510 Qz212a.
Import Qz1f3f Qz2e7b Qz2185 Qzf0e.
Import Qz351e Qz3206 Qz1847.
Import Qz130e.
Import Qz483 Qz22ad Qz1f41.
Import Qz3521 Qz3522 Qz3528 Qz34bc Qz3302 Qz2ea6 Qz18bb Qzd80 Qz190f Qzd7d Qz265b Qzd81.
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
Import Qzd80 Qz1ae5 Qz21dd Qz1f0e Qz21ff Qz21cc Qz2118 Qz24aa Qz2448 Qz1a70 Qz265b Qz217c Qz1d89 Qz1cdd Qz1f5e Qz10bb Qzd77 Qz12c Qzd Qz2e78 Qz2e79 Qz13eb Qz1b30 Qz45e Qz1f6e Qz200 Qz136 Qzd9f Qzfc5 Qz26 Qz1bc3 Qz1bc4 Qzd6c Qz1c07 Qz1f44 Qzf33 Qz1e Qz95b Qz2ef Qz2ec8 Qz7ca Qz30f Qz1d0 Qz1170 Qza0 Qza1 Qz2ed4 Qz2e75 Qz3251 Qz307e Qz2ecf Qz2ed1 Qz2ebf Qz30e2 Qz30e5 Qz30e6 Qz324b Qz31ca Qz3259 Qz325a Qz3260 Qz324e Qz3262 Qz2ee2 Qz1ba7 Qz1e3 Qzd81 Qzf20 Qzf Qz1029 Qz15 Qza01 Qz84f Qz848 Qz18b3.
Import Qz31cc Qz3263.
Import Qz33f7 Qz33f9 Qz33fd Qz33fe Qz33ff Qz3400 Qz3300 Qz819.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Theorem registered_paid_dispatch op input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
placed_frame_buffer s ev ->readable_target bs tx msg fence first s ev ->(op=241 \/op=242) ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
creation_journal_names s log ->handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
cache_clear_of chosen s ->covered_reads dir (w2n arr+128)(w2n tx)chosen s ->
w2n sponge_frontier<=w2n bs ->
under_output start frame_dispatch_call s ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
let opcode:=function_body(opcode_decl op) in forall h z r,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,z) ->finish_or_error r ->G h ->
G z /\driver_stack_placed z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal (Floor & Order & Handles)
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:cache_clear_of sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s (eq_sym E) Gh)as Gs.
pose proof(runtime_subset s bs tx msg fence first sel owns (proj1(proj1 Gs)) Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 X))as Startup.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Storage) Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/chain_regions s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(history_chain_bundle s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia) Cache).
destruct PacketOwner as(own0 & Rt & Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag & Pin).
destruct(proj2 L)as((fl & Rows) & Child).
destruct(warm_links_from_rows s fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(cut_dispatch_arenas start s lower M (Qz45f.declaration_base _ _ _ D) U Pair Site ltac:(lia))as Arena.
destruct(registered_paid_handler tag input ctxt s0 k lower s t h z op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel
D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Chain Nest X Buf Arena Incl Room Pin
(conj Gh(covered_same _ _ _ _ s h E Rs)) Tables (conj Floor(conj Order Handles)) Child W1 W2 Target (proj1 Journal)
(fun b len H=>or_introl H)
(fun en mid=>registered_paid_child tag input ctxt s0 k lower s en mid ev rec bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel
D Under Nib Sp Pl Bounds Sub U Pair (proj1 Work) Fr Gap Incl Room))as((Post & _) & Placed).
exact(conj Post Placed).
Qed.
End Qz352a.

Module Qz352b.
Import Qz490.
Import Qz3505 Qz31cd Qz34bf Qz11ad Qz209c Qz1d74 Qzfa Qz1928.
Import Qz350f Qz1a70 Qz18d2 Qz338d.
Import Qz1d87 Qz2448 Qz1f6b Qzd77 Qzf1f Qz2e78 Qz13eb Qz1b30 Qz200 Qz36a Qzfc5 Qz26 Qzd6c Qz2eee Qz2efa Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qz2e75 Qz3300 Qz340c Qz3420 Qz340d Qz2ec5 Qz2ec2 Qz30e2 Qz30e5 Qz30e6 Qz31ca Qz1ba7 Qzf20 Qzf Qz819 Qz1197 Qz15 Qz1a0.
Import Qz3512.
Import Qz45f.
Import Qz3510 Qz212a.
Import Qz1f3f Qz2e7b Qz2185 Qzf0e.
Import Qz351e Qz3206 Qz1847.
Import Qz130e.
Import Qz483 Qz22ad Qz1f41.
Import Qz3521 Qz3522 Qz3528 Qz34bc Qz3302 Qz2ea6 Qz18bb Qzd80 Qz190f Qzd7d Qz265b Qzd81.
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
Import Qzd80 Qz1ae5 Qz21dd Qz1f0e Qz21ff Qz21cc Qz2118 Qz24aa Qz2448 Qz1a70 Qz265b Qz217c Qz1d89 Qz1cdd Qz1f5e Qz10bb Qzd77 Qz12c Qzd Qz2e78 Qz2e79 Qz13eb Qz1b30 Qz45e Qz1f6e Qz200 Qz136 Qzd9f Qzfc5 Qz26 Qz1bc3 Qz1bc4 Qzd6c Qz1c07 Qz1f44 Qzf33 Qz1e Qz95b Qz2ef Qz2ec8 Qz7ca Qz30f Qz1d0 Qz1170 Qza0 Qza1 Qz2ed4 Qz2e75 Qz3251 Qz307e Qz2ecf Qz2ed1 Qz2ebf Qz30e2 Qz30e5 Qz30e6 Qz324b Qz31ca Qz3259 Qz325a Qz3260 Qz324e Qz3262 Qz2ee2 Qz1ba7 Qz1e3 Qzd81 Qzf20 Qzf Qz1029 Qz15 Qza01 Qz84f Qz848 Qz18b3.
Import Qz31cc Qz3263.
Import Qz33f7 Qz33f9 Qz33fd Qz33fe Qz33ff Qz3400 Qz3300 Qz819.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Theorem registered_quiet_dispatch op input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
placed_frame_buffer s ev ->(op=244 \/op=250) ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
creation_journal_names s log ->handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
cache_clear_of chosen s ->covered_reads dir (w2n arr+128)(w2n tx)chosen s ->
w2n sponge_frontier<=w2n bs ->
under_output start frame_dispatch_call s ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
let opcode:=function_body(opcode_decl op) in forall h z r,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,z) ->finish_or_error r ->G h ->
G z /\driver_stack_placed z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal (Floor & Order & Handles)
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:cache_clear_of sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s (eq_sym E) Gh)as Gs.
pose proof(runtime_subset s bs tx msg fence first sel owns (proj1(proj1 Gs)) Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 X))as Startup.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Storage) Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/chain_regions s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(history_chain_bundle s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia) Cache).
destruct PacketOwner as(own0 & Rt & Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag & Pin).
destruct(proj2 L)as((fl & Rows) & Child).
destruct(warm_links_from_rows s fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(cut_dispatch_arenas start s lower M (Qz45f.declaration_base _ _ _ D) U Pair Site ltac:(lia))as Arena.
destruct(registered_quiet_handler tag input ctxt s0 k lower s t h z op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel
D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Chain Nest X Buf Arena Incl Room Pin
(conj Gh(covered_same _ _ _ _ s h E Rs)) Tables (conj Floor(conj Order Handles)) Child W1 W2)as((Post & _) & Placed).
exact(conj Post Placed).
Qed.
End Qz352b.

Module Qz352c.
Import Qz350f Qz1a70 Qz18d2 Qz338d.
Import Qz1d87 Qz2448 Qz1f6b Qzd77 Qzf1f Qz2e78 Qz13eb Qz1b30 Qz200 Qz36a Qzfc5 Qz26 Qzd6c Qz2eee Qz2efa Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qz2e75 Qz3300 Qz340c Qz3420 Qz340d Qz2ec5 Qz2ec2 Qz30e2 Qz30e5 Qz30e6 Qz31ca Qz1ba7 Qzf20 Qzf Qz819 Qz1197 Qz15 Qz1a0.
Import Qz3512.
Import Qz45f.
Import Qz3510 Qz212a.
Import Qz1f3f Qz2e7b Qz2185 Qzf0e.
Import Qz351e Qz3206 Qz1847.
Import Qz130e.
Import Qz483 Qz22ad Qz1f41.
Import Qz3521 Qz3522 Qz3528 Qz34bc Qz3302 Qz2ea6 Qz18bb Qzd80 Qz190f Qzd7d Qz265b Qzd81.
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
Import Qzd80 Qz1ae5 Qz21dd Qz1f0e Qz21ff Qz21cc Qz2118 Qz24aa Qz2448 Qz1a70 Qz265b Qz217c Qz1d89 Qz1cdd Qz1f5e Qz10bb Qzd77 Qz12c Qzd Qz2e78 Qz2e79 Qz13eb Qz1b30 Qz45e Qz1f6e Qz200 Qz136 Qzd9f Qzfc5 Qz26 Qz1bc3 Qz1bc4 Qzd6c Qz1c07 Qz1f44 Qzf33 Qz1e Qz95b Qz2ef Qz2ec8 Qz7ca Qz30f Qz1d0 Qz1170 Qza0 Qza1 Qz2ed4 Qz2e75 Qz3251 Qz307e Qz2ecf Qz2ed1 Qz2ebf Qz30e2 Qz30e5 Qz30e6 Qz324b Qz31ca Qz3259 Qz325a Qz3260 Qz324e Qz3262 Qz2ee2 Qz1ba7 Qz1e3 Qzd81 Qzf20 Qzf Qz1029 Qz15 Qza01 Qz84f Qz848 Qz18b3.
Import Qz31cc Qz3263.
Import Qz33f7 Qz33f9 Qz33fd Qz33fe Qz33ff Qz3400 Qz3300 Qz819.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem registered_destruct_dispatch input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
creation_journal_names s log ->handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
cache_clear_of chosen s ->covered_reads dir (w2n arr+128)(w2n tx)chosen s ->
w2n sponge_frontier<=w2n bs ->
under_output start frame_dispatch_call s ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
forall h z r,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,z) ->finish_or_error r ->G h ->
G z /\startup_stack z ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal (Floor & Order & Handles)
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:cache_clear_of sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s (eq_sym E) Gh)as Gs.
pose proof(runtime_subset s bs tx msg fence first sel owns (proj1(proj1 Gs)) Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 X))as Startup.
assert(B:bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup L) Handles))). }
destruct(Links bs tx Bs Ts)as(Fields & Linked & _).
assert(Init:indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj(proj2(proj2(proj1 Handles)))(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & BlockName & Key & Hb).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Storage) Key)
as(_ & ws & item & _ & Work & _ & _ & _ & Cache & _).
set(O:=fun p size=>sel p size \/chain_regions s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(history_chain_bundle s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia) Cache).
destruct PacketOwner as(own0 & Rt & Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
set(wide:=fun p len=>owns p len \/O p len).
pose proof(join_reservations s bs tx msg fence first owns O (proj1(proj1 Gs))(proj1 Seed))as Wide.
assert(Sh:Inv h).
{ refine(store_operand s h bs pl rows n bo arr tx log buf msg fence first ws kb O Before After _ Seed).
split;[exact(f_equal (@globals 64 _) E)|split;[exact(f_equal (@memaddrs 64 _) E)|split;[exact(f_equal (@be 64 _) E)|]]].
intros;now rewrite(f_equal (@memory 64 _) E:memory h=memory s). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide s h E
(conj(conj Wide(proj2(proj1 Gs))) Links))as WideH.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
destruct(registered_destruction_body input ctxt s0 k kb ws O cell dir floor packet stop wide s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Work Site U Pair Before After Ms Fetch B Target Order Floor Cut Init Journal Startup Under Nib Sp Pl Bounds ltac:(lia) Room
(fun p len H=>or_introl(Sub p len H))(fun p len H=>or_intror H) Log (proj1 Seed)
ltac:(intros p size Rel;right;exists ev,rec;split;[now left|exact Rel])
h z r At E Sh WideH (covered_same _ _ _ _ s h E (covered_incl s dir (w2n arr+128) (w2n tx) sel O (fun p len H=>or_introl H) Rs))
(startup_stack_data s h ev rec (f_equal (@memory_globals _) E)Startup) Body Flow ltac:(lia))as(((T & Cat) & Names) & St).
exact(conj(conj(conj(runtime_table_restriction z bs tx msg fence first wide owns (fun p len H=>or_introl H) T) Cat) Names) St).
Qed.
End Qz352c.

Module Qz352d.
Import Qz3512.
Import Qz45f.
Import Qz3510 Qz212a.
Import Qz1f3f Qz2e7b Qz2185 Qzf0e.
Import Qz351e Qz3206 Qz1847.
Import Qz130e.
Import Qz483 Qz22ad Qz1f41.
Import Qz3521 Qz3522 Qz3528 Qz34bc Qz3302 Qz2ea6 Qz18bb Qzd80 Qz190f Qzd7d Qz265b Qzd81.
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
Import Qzd80 Qz1ae5 Qz21dd Qz1f0e Qz21ff Qz21cc Qz2118 Qz24aa Qz2448 Qz1a70 Qz265b Qz217c Qz1d89 Qz1cdd Qz1f5e Qz10bb Qzd77 Qz12c Qzd Qz2e78 Qz2e79 Qz13eb Qz1b30 Qz45e Qz1f6e Qz200 Qz136 Qzd9f Qzfc5 Qz26 Qz1bc3 Qz1bc4 Qzd6c Qz1c07 Qz1f44 Qzf33 Qz1e Qz95b Qz2ef Qz2ec8 Qz7ca Qz30f Qz1d0 Qz1170 Qza0 Qza1 Qz2ed4 Qz2e75 Qz3251 Qz307e Qz2ecf Qz2ed1 Qz2ebf Qz30e2 Qz30e5 Qz30e6 Qz324b Qz31ca Qz3259 Qz325a Qz3260 Qz324e Qz3262 Qz2ee2 Qz1ba7 Qz1e3 Qzd81 Qzf20 Qzf Qz1029 Qz15 Qza01 Qz84f Qz848 Qz18b3.
Import Qz31cc Qz3263.
Import Qz33f7 Qz33f9 Qz33fd Qz33fe Qz33ff Qz3400 Qz3300 Qz819.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem registered_store_dispatch input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
lower<=clock t ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let sel:=fun p len=>chosen p len /\w2n p+len<=w2n tx in
let R:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory) in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
cache_clear_of chosen s ->covered_reads dir (w2n arr+128)(w2n tx)chosen s ->
w2n sponge_frontier<=w2n bs ->
under_output start frame_dispatch_call s ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
forall h z r,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,z) ->finish_or_error r ->G h ->
G z /\startup_stack z ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Before Buffer After Storage
G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:cache_clear_of sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp & parts & records & zones & index & H & Seed & C).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C p len O)as(P & Lo & Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s (eq_sym E) Gh)as Gs.
pose proof(runtime_subset s bs tx msg fence first sel owns (proj1(proj1 Gs)) Incl)as Owner.
pose proof Bounds as(_ & JB & BA & _).
assert(Early:w2n(block_key_address bs)+64<=w2n arr+128)by lia.
pose proof X as(St & _).

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
change(w2n hp<=scratchStart) in Lim.

destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Storage) Key)
as(Order & ws & item & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(history_store_bundle s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Owner Clean Ends ltac:(lia) Cache)as Init.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(function_body guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal (@globals _ _) E:globals h=globals s)).

assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal (@globals _ _) E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
set(Ix0:=fun u=>store_bundle u bs pl rows n bo arr tx log buf msg fence first ws kb sel /\G u /\R u).
enough(Rules:
(forall site f args x body ls rt v y,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->calls_here site f args ->Ix0 x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->
Ix0 y /\ (startup_stack x ev rec ->startup_stack y ev rec)) /\Ix0 h).
{ destruct Rules as(Writers & Entry).
destruct(registered_store_flow h z ev bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop owns sel
Sub Room Bounds Early
Mh Ev Fr K ltac:(lia) Space ltac:(lia) Order Before Buffer After
(fun site x Lex=>All site x (lreach_reached _ _ _ _ Lex))
(fun site f args x body ls rt v y Choice Lex Here Pre En RunY EndY=>
proj1(Writers site f args x body ls rt v y Choice Lex Here Pre En RunY EndY)) Entry Body Flow ltac:(lia))as(Post & Stack).
split;[exact(proj1(proj2 Post))|].
refine(Stack rec (startup_stack_data s h ev rec (f_equal (@memory_globals _) E) (proj1 St)) ltac:(lia) ltac:(lia) _).
intros site f args x body ls rt v y Choice Lex Here Pre Live En RunY EndY.
assert(Case:f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct Choice as[<-|[<-|[<-|[<-|[]]]]];auto. }
exact(proj2(Writers site f args x body ls rt v y Case Lex Here Pre En RunY EndY) Live). }
split.
{ intros site f args x body ls rt v y Choice Lex Here (Pre & Rx & ReadX) En RunY EndY.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev aa ak
(f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Lh.
pose proof(cache_frame_eq s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- split;[|].
2:{ intro Live;destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item
Mh Lh Ev Fr K ltac:(lia) Space Order (fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach)) Ch) x site args Lex Here)
as(_ & _ & c & d & Tables).
exact(sstore_warm_stack x y bs pl rows n bo arr tx log builder msg fence first ev rec c d args body ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lex)) Fr Live Tables (All site x (lreach_reached _ _ _ _ Lex)) Order En RunY). }
exact(registered_store_warm h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel owns site args body ls rt v cell dir floor packet stop Mh Lh Ev Fr K ltac:(lia) Space Order
(fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach)) Ch Before Buffer After Lex Here Pre En RunY
(fun p len O=>Sub p len (or_introl O)) Incl Early Bounds Rx ReadX).
- pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first (proj1 L) Links ltac:(lia))as Ix.
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
assert(Gas:forall p i,gas_cell h p i=gas_cell s p i)
by(intros p i;change(gas_cell(state_frame h)p i=gas_cell s p i);now rewrite E).
destruct(store_original_layout h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt
Mh Lh Ev Fr K ltac:(lia) Space Order (fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(readable_block_frame s h bs addr E Read) Ch (cache_placed_eq s h ws bs E Placed) PW Lex Here En)
as(-> & _ & Cx & Ready & Arg).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Visit.
split.
2:{ intro Live.
refine(dispatch_original_storage_stack input ctxt s0 k lower s c y bs pl rows n bo arr tx log builder msg fence first addr v ws item kb ev rec
D M (declaration_base _ _ _ D) Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Bs
ltac:(change(w2n bs<=scratchStart);lia) Fr (startup_stack_frame_eq x c ev rec eq_refl Live) _ Cx Ready Arg RunY EndY).
destruct Cx as(_ & _ & _ & height & os & fs & wm & Rm & _).
exists height,os,fs,wm;exact Rm. }
assert(Take:store_bundle y bs pl rows n bo arr tx log buf msg fence first ws kb sel /\cache_motion c y /\
G y /\R y /\
forall base len watch,sel base len ->w2n(block_key_address bs)+64<=w2n base ->
contained_word base len watch ->memory y watch=memory c watch).
2:{ exact(conj(proj1 Take)(conj(proj1(proj2(proj2 Take)))(proj1(proj2(proj2(proj2 Take)))))). }
refine(registered_store_read (function_body guestFn_get_storage_original) input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop owns sel
Sub Incl Room Bounds Buffer ltac:(lia) WS
(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)
(covered_same _ _ _ _ x c eq_refl ReadX) D Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Before After Order Ready Arg ltac:(lia) Space
(or_introl eq_refl) RunY _ _).
+ rewrite Run;exact Time.
+ exact(store_operand x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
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
- split;[exact Rows|intros q I p width c sz Part;exact(Sep q I p width c sz (or_intror(or_intror Part)))]. }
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
+ intros q I p width c sz Part;exact(Sep q I p width c sz (or_intror(or_intror Part))). }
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
assert(Track:tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,addr,Gd)).
{
refine(setter_prefix h z ev bs pl rows n bo arr tx log builder msg fence first kb (h,addr,Gd) lower r site x args
Mh Ev Fr K ltac:(lia) Space ltac:(lia) Order Buffer After (fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
_ Tracked Body ltac:(lia) Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0) Tx). }
destruct(registered_store_write_site input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v cell dir floor packet stop owns
D Site At U Pair Work ltac:(lia) Mh Fr Ev K ltac:(lia) Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
Lex Here En Sponge Before After Track RunY EndY Pre (fun p len O=>Sub p len (or_introl O)) Bounds Under Nib Sp Pl ltac:(lia)
Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) Incl Rx ReadX)as(RegY & KeepStack).
exact(conj RegY (KeepStack rec)). }
destruct(current_from_tracked input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd
D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia) Space Order
(fun q u Reach=>All q u (lreach_reached _ _ _ _ Reach))
Safe (eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(readable_block_frame s h bs addr E Read) Ch (cache_placed_eq s h ws bs E Placed) PW Buffer Initial Tracked Lex Here En)
as(-> & Arg & Rem & Ready).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Visit.
split.
2:{ intro Live.
destruct Pre as(_ & it & address & inner & (_ & Cx) & _).
refine(dispatch_current_stack input ctxt s0 k lower s c y bs pl rows n bo arr tx log builder msg fence first addr v ws it kb ev rec
D M (declaration_base _ _ _ D) Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Bs
ltac:(change(w2n bs<=scratchStart);lia) Fr (startup_stack_frame_eq x c ev rec eq_refl Live) Arg
(All site x (lreach_reached _ _ _ _ Lex)) Order
(cache_frame_eq x c ws it kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
Ready (proj2(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)) RunY EndY). }
assert(Take:store_bundle y bs pl rows n bo arr tx log buf msg fence first ws kb sel /\cache_motion c y /\
G y /\R y /\
forall base len watch,sel base len ->w2n(block_key_address bs)+64<=w2n base ->
contained_word base len watch ->memory y watch=memory c watch).
2:{ exact(conj(proj1 Take)(conj(proj1(proj2(proj2 Take)))(proj1(proj2(proj2(proj2 Take)))))). }
refine(registered_store_read read_storage_body input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop owns sel
Sub Incl Room Bounds Buffer ltac:(lia) WS
(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)
(covered_same _ _ _ _ x c eq_refl ReadX) D Site (reached_trans _ _ _ _ _ _ At Visit) U Pair Work Before After Order Ready Arg ltac:(lia) Space
(or_intror(conj eq_refl(conj Buffer(conj Rem (All site x (lreach_reached _ _ _ _ Lex)))))) RunY Cut _).
exact(store_operand x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After (conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Pre).
}
split;[|exact(conj Gh(covered_same _ _ _ _ s h E Rs))].
refine(store_operand s h bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After _ Init).
split;[exact(f_equal (@globals 64 _) E)|split;[exact(f_equal (@memaddrs 64 _) E)|split;[exact(f_equal (@be 64 _) E)|]]].
intros;now rewrite(f_equal (@memory 64 _) E:memory h=memory s).
Qed.
End Qz352d.

Module Qz352e.
Import Qza1.
Import Qz848 Qz31db Qz3169 Qz31d3 Qzd80 Qz316a Qz13fe.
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
Import Qzef2 Qz21ad Qz1db4 Qzd Qz258 Qz1a9c Qz136 Qz1f45 Qzd6c Qz483 Qz1f41 Qz1f44 Qz2e93 Qzf33 Qz1e Qze13 Qz959 Qz2ef Qz95a Qz30f Qz1d0 Qz2e75 Qz322c Qz322e Qz322f Qz30e3 Qz1967 Qzf Qz1029 Qz13fe Qza01 Qz84f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz13fd Qz2ea6 Qz322b Qz34be Qz34bc Qz3342 Qz3302 Qzd77 Qz18bb Qz18b3 Qz190f Qzd7d Qz1a0 Qz9b Qza0 Qz819.

Theorem registered_load_body {F}(h t:state 64 F)bs pl rows n bo arr tx log buf msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=F) in
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->creation_journal_bounds bs tx log bo arr floor ->
(forall p len,sel p len ->owns p len) ->w2n(block_key_address bs)+64<=w2n arr+128 ->
G h ->Read h ->
let P:=fun x=>load_prior x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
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
Qz1d0.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
P x ->G x ->Read x ->G z) ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(o,t) ->finish_or_error o ->qbb h ev rec t /\G t.
Proof.
intros builder G Read Sub Room Bounds Incl Early Gh Rh P Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 F,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y /\(Read x -> Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split;[exact(payment_below_heap bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys (fun a Bound=>W a (N.le_trans _ _ _ Bound Max)) Rx)|].
intro C;refine(covered_band dir tx (w2n arr+128) sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q (_ & Eq);apply W;lia. }
set(J:=fun x=>P x /\G x /\Read x \/G t).
(* sload_observe allows an arbitrary code field between observations.
    Close the invariant under equality of the observed data. *)
set(I:=fun x:state 64 F=>forall z:state 64 F,memory_globals z=memory_globals x ->
memaddrs z=memaddrs x ->be z=be x ->J z).
assert(Close:forall x,mapped x ->J x ->I x).
{ intros x Mx [(Prior & Rx & C)|Result] z E D B;[left|now right].
destruct(Older x z Mx D B ltac:(intros;now rewrite(f_equal snd E:globals z=globals x))
ltac:(intros;now rewrite(f_equal fst E:memory z=memory x)) Rx)as(Rz & Cz).
split;[|exact(conj Rz(Cz C))].
refine(load_prior_heap x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ D B _ Prior).
all:try (intros;now rewrite(f_equal snd E:globals z=globals x)).
intros;now rewrite(f_equal fst E:memory z=memory x). }
assert(End:qbb h ev rec t /\I t).
2:{ destruct End as(Stack & End);destruct(End t eq_refl eq_refl eq_refl)as[(R & Result & _)|Result];exact(conj Stack Result). }
refine(sload_observe I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ (Close h M (or_introl (conj Init(conj Gh Rh)))) Q Run Good).
- intros x z E D B H u Eq Dom Byte;exact(H u (eq_trans Eq E)(eq_trans Dom D)(eq_trans Byte B)).
- intros site f args Stack Here x body ls rt r z At (Bank & Previous) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
apply(Close z (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M At))).
destruct(Previous x eq_refl eq_refl eq_refl)as[(Prior & Rx & C)|Result];[left|now right].
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj (proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(Older x z (path_mapped _ _ _ _ M At) Dom Byte (fun k I=>Keys k(in_or_app _ _ _ (or_intror I))) LowW Rx)as(Rz & Cz).
split;[|exact(conj Rz(Cz C))].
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
- intros x z (site & f & args & body & ls & rt & r & Writer & At & Here & En & Body & Flow) Bank Previous Keys Words.
apply(Close z (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M (lreach_reached _ _ _ _ At)))).
destruct(Previous x eq_refl eq_refl eq_refl)as[(Prior & Rx & Cov)|Result];[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
pose proof(high_keys_banks h x z ev rec Fr Gap Keys Words (proj1 Bank)(proj2 Bank))as Bz.
refine(load_exit_frame G h t x z ev rec site args body ls rt o v _ _ M Fr (proj1(proj1(proj1 Bz)))
Run Good At Here En Body (Get x z site args body ls rt v At Here En Body Prior Rx Cov)).
- intros u w;apply(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns).
- intros stmt u w res Check Mu Fr0 St Action Flow0 R.
destruct(stack_phrase_catalog_footprint stmt u w ev rec 5 res Check Mu Fr0 St Action Flow0)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Action)as(D & _ & B & _).
exact(proj1(Older u w Mu D B (fun k I=>K k(in_or_app _ _ _ (or_intror I))) W R)). }
left;destruct(load_prior_writer h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base Floor Low Before Buffer After M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior ltac:(intros ->;discriminate Test))as(Data & Step).
split;[exact Data|].
exact(registered_load_writer bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Sub Room Bounds sel Incl
h x z ev rec kb a b site f args body ls rt r M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Early
ltac:(intros ->;discriminate Test) Bank Rx Cov).
Qed.
End Qz352e.

Module Qz352f.
Import Qz30f.
Import Qz848 Qz31db Qz3169 Qz31d3 Qzd80 Qz316a Qz13fe.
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
Import Qz21ff Qz21ad Qz24aa Qz1f2e Qz1db4 Qz1f3a Qz1d89 Qz10bb Qz12c Qzd Qz200 Qz136 Qzd6c Qz483 Qz12f2 Qz1f41 Qzf33 Qz1e Qze13 Qz7ca Qz1d0 Qz130e Qz2e75 Qz3230 Qz322e Qz323a Qz1e3 Qzf Qz819 Qza12 Qz1029 Qz15 Qza01 Qz84f.
Import Qz22ad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz3527 Qz3300 Qz3302 Qz34bc Qz190f Qz18bb Qz18b3 Qzd7d Qzd77 Qz21cc Qza0 Qz1cdd.

Theorem registered_load_at_get input ctxt s0 k lower sys h bs pl rows n bo arr tx log buf msg fence first ev kb
ws cache prior kbuf address lo items addr base cm cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let P:=fun x=>load_prior x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->88<=w2n ws ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word addr ->
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->cache_record_gaps bs tx msg cache ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->cache_clear_of sel h ->P h ->
forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz1d0.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
P x ->G x ->covered_reads dir (w2n arr+128) (w2n tx) sel x ->G z.
Proof.
intros builder G P D start Sys At U Pair Work WS Low Cut Safe Ptr Cell M Ev Fr Kb Fit All Order Loc
Early Bounds Room Sub Incl Clear (_ & (_ & Ch) & _) x z site args body ls rt v Lex Here En Body (_ & Pl & _ & Read & _) Rx Covered.
pose proof(proj2(sload_before_get h x (fun _=>True) site args (proj1 M) Logic.I
ltac:(unfold lexical_frame_calls;intros;exact Logic.I) Lex Here))as ->.
pose proof(sload_located_target h x ev cm addr kb M Fr Ev Kb Fit Safe Ptr Cell Lex)as Target.
destruct(sload_address_entry x addr args body ls rt (lreach_code _ _ _ _ (proj1 M)Lex) Target Here En)as(-> & Arg).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Hit.
destruct(placed_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pl)as(Place & Prefix).
refine(registered_current_storage input ctxt s0 k lower sys c z bs pl rows n bo arr tx log buf msg fence first kb addr ws cache v
cell dir floor packet stop owns sel D (All _ _ Hit) Early Bounds Room Low Sys (reached_trans _ _ _ _ _ _ At Hit)
U Pair Work WS Prefix Place Loc Order (readable_block_frame x c bs addr eq_refl Read) Arg Sub
(covered_same _ _ _ _ x c eq_refl Covered) _ Incl
(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx) Body Cut).
intros w q L;destruct(live_cache_unique c ws cache w q (proj1 Prefix) L)as(-> & ->).
exact(Clear ws cache (proj1 Ch)).
Qed.
End Qz352f.

Module Qz3530.
Import Qz483.
Import Qz848 Qz31db Qz3169 Qz31d3 Qzd80 Qz316a Qz13fe.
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
Import Qz21ff Qz21ad Qz24aa Qz2448 Qz1d89 Qz1f5e Qz12c Qzd Qz257 Qz2e78 Qz2eb3 Qz2eb2 Qz1622 Qz13eb Qz1b30 Qz1a9c Qz200 Qz136 Qzfc5 Qz26 Qz9af Qz1bc3 Qz1bc4 Qzd6c Qz1f41 Qz1f44 Qz2e93 Qzf33 Qz1e Qz2ef Qz7ca Qz9fa Qz1d0 Qz130e Qza0 Qza1 Qz2e75 Qz3230 Qz3231 Qz323b Qz2ee5 Qz307e Qz30e3 Qz1e3 Qzf Qz819 Qza12 Qz15 Qza01 Qz84f Qz1a0 Qz18b3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz30e2 Qz3062 Qz352e Qz352f Qz3300 Qz3302 Qz322e Qz34bc Qz190f Qz18bb Qzd7d Qzd77 Qz21ad Qz338d.

Theorem registered_load_dispatch input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l a b
cell dir floor packet stop (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock t ->placed_frame_buffer s ev ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail) ->
caller_table_links s ->readable_target bs tx msg fence first s ev ->
w2n(block_key_address bs)+64<=w2n log ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
(forall p len,sel p len ->owns p len) ->cache_clear_of sel s ->covered_reads dir (w2n arr+128) (w2n tx) sel s ->
forall g y r,reached frame_dispatch_call s (function_body guestFn_op_sload) g ->state_frame g=state_frame s ->
evaluate(function_body guestFn_op_sload,g)=(r,y) ->finish_or_error r ->G g ->qbb g ev rec y /\G y.
Proof.
intros builder G D start Site Fetch Run X Fr Gap L U P Time Buf (Owner & _ & _ & address & lo & prior & _ & State & Fl & _) Links Target Buffer Bounds Room Sub Incl Clear Cover g y r Hit E Act Flow Init.
pose proof Bounds as(Before & JB & BA & AT & AF).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
assert(Early:w2n(block_key_address bs)+64<=w2n arr+128)by lia.
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior State Fl)as(items & Rows & _).
destruct(receipt_load_from_owner input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner)as(Head & _).
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Key)
as(_ & ws & cache & WS & Work & Floor & Loc & Placed & Prefix & _).
assert(Pl:placed_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first)by exact(conj Placed Prefix).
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

assert(Pg:load_prior g bs pl rows n bo arr tx log builder msg fence first ws cache kb first (n2w 0) address lo items addr hp).
{ refine(conj (rows_frame_step s g bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After E Rows)
(conj (placed_frame_eq s g ws cache kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(conj (proj2(call_records_frame s g tx msg E) Re)(conj (readable_block_frame s g bs addr E Read)_)))).
exists hp;split;[change(heap_ptr_at(state_frame g)hp);now rewrite E|lia]. }
refine(registered_load_body g y bs pl rows n bo arr tx log buf msg fence first ev rec kb a b r
ws cache first (n2w 0) address lo items addr hp cell dir floor packet stop owns sel Sub Room Bounds Incl Early Init
(covered_same _ _ _ _ s g E Cover) ltac:(lia) ltac:(lia) Before Buffer After Loc Pg Mg Rg
(proj1(proj1(proj1(proj1 Q)))) Fr Gap Kg LoK Space Sg Order Fg _ Q Act Flow).
refine(registered_load_at_get input ctxt s0 k lower s g bs pl rows n bo arr tx log buf msg fence first ev kb
ws cache first (n2w 0) address lo items addr hp cm cell dir floor packet stop owns sel D Site Hit U P Work WS ltac:(lia)
_ Safe _ _ Mg (proj1(proj1(proj1(proj1 Q)))) Fr Kg _ Sg Order Loc Early Bounds Room Sub Incl
(cache_clear_frame sel s g E Clear) Pg).
- rewrite Run;exact Time.
- change(gas_cell(state_frame g)ev 112=Word cm);rewrite E;exact Ptr.
- change(gas_cell(state_frame g)cm 32=Word addr);rewrite E;exact Cell.
- change(w2n hp<=scratchStart)in Lim;lia.
Qed.
End Qz3530.

Module Qz3531.
Import Qzd Qz12c Qzb.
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
Import Qz2448 Qz249b Qz2f01 Qz13eb Qz13e3 Qz45e Qz200 Qz136 Qz1ccf Qz1ccc Qz26 Qz11a8 Qz1c07 Qz2ef2 Qz1e Qz95b Qzfa Qz2ef Qz2f2a Qz2f00 Qz2f29 Qz7ca Qz1d0 Qza1 Qz33e9 Qz2e8e Qz2e91 Qz1e3 Qzf20 Qzf Qz819 Qz1d85 Qz2fab Qz15 Qz9b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz34c6 Qz34c7 Qz34c8 Qz3206 Qzd80 Qzd7d Qzd77 Qz18bb Qz18b3 Qz1847 Qz34bc Qz2ea6 Qz13fd Qz13fe Qza01 Qz265b Qzf0e Qz483 Qz190f Qza0 Qz13e3.

Section Self.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.

Theorem registered_selfbalance input ctxt s0 k lower (h t:S) ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
under_output start (function_body guestFn_op_selfbalance) h ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
executing_stack_state h ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
G h ->evaluate(function_body guestFn_op_selfbalance,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
executing_stack_state t ev rec /\G t.
Proof.
intros D start builder U P (out & Init & Path) Nib SpongePl Pl (BL & LB & BA & AT & AF) GapKey St Fr Gap Ix T Rh Body Good Low.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Mh.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Own:owns packet bytes)by(apply Cover;right;auto).
destruct T as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & CapEnd & _).
change(w2n heap_limit)with scratchStart in Cap;lia. }

refine(selfbalance_fee_body _ h h t ev cm target r
(fun x=>executing_stack_state x ev rec /\G x) (reached_root _ _) Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q))) _ _ _ (conj St Rh) Body Good).
- intros x y Eq (Stx & Rx);split.
+ change(executing_stack_state(state_frame y)ev rec);now rewrite Eq.
+ exact(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x y Eq Rx).
- intros stmt x y o fuel Check Mx (Stx & Rx) Step Flow.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr (proj1 Stx) Step Flow)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom & _ & Bt & _).
split.
+ assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(below_slot x ev rec _ Fr Gap Stx L)as(Clear & _ & Cell).
exact(proj1(phrase_cell stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+ pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & H & _ & Max & _).
refine(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
Mx Own Room Dom Bt H _ _ Rx).
* intros i I;apply Keys;apply in_or_app;now right.
* intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
- intros en z v Site (mid & Fee & Eq) Arg Q Get.
pose proof(balance_fee_outer h mid en ev Mh (proj1(proj1 St)) Fr Fee Eq)as Outer.
pose proof Outer as(Dom & B & Keys & Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h en
(conj A Ix) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_ & Live & _ & Reads).
pose proof(proj2(outer_effect h en ev bs pl rows n bo arr tx log builder msg fence first (proj1 Ix) Outer))as Pass.
pose proof(readable_key_reads bs tx msg fence first en target
(readable_key_regions bs tx msg fence first h en target Pass Key) Reads)as Query.
assert(Phase:readable_phase true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(indexed_low_read en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(executing_scratch_ptr en ev rec(proj1 Q))as(sp & Sp & SpBound & Cap).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Body Get)as Time.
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
assert(O:under_output start (function_body guestFn_get_account) en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Site)). }
destruct(readable_key_regions bs tx msg fence first h en target Pass Key)as[Sep|Created].
+ refine(linked_getter_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia) ltac:(lia) O Hit Get ltac:(lia) Room Cover Arg _ (proj1(proj2 Q))(proj2(proj2 Q))).
intros call dst R L Slot.
exact(separated_account_query call bs pl rows n bo arr tx log builder msg fence first dst target
(runtime_subset call bs tx msg fence first _ owns R (fun p len H=>Cover p len(or_introl H))) L GapKey Slot Sep).
+ exact(created_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia) ltac:(lia) O Hit Get ltac:(lia) Room Cover Arg Created (proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.
End Qz3531.

Module Qz3532.
Import Qza1 Qze74 Qz13fc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qzeec Qz1d87 Qz21dd Qz21df Qz1d8c Qz1d93 Qz1d8a Qz1d8d Qzd77 Qze14 Qzb Qz1cc8 Qze93 Qz45f Qz45e Qz96 Qz136 Qz953 Qz26 Qz120e Qz11a8 Qz483 Qz487 Qz1cb5 Qzf38 Qz1e Qz95b Qz13b8 Qzeeb Qz2ef Qz7ca Qzf0e Qz1d0 Qz1170 Qza0 Qz33e9 Qz33ec Qz1e3 Qzf20 Qzf Qz1d85 Qz15 Qz13fe Qz1ccd Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma account_frame s t:state_frame t=state_frame s ->Ready s ->Ready t.
Proof.
intros Same (A & St);split.
- exact(warm_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t Same A).
- exact(startup_stack_data s t ev rec (f_equal (@memory_globals _) Same) St).
Qed.

Lemma account_older (s t:S):
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
startup_stack t ev rec ->Ready s ->Ready t.
Proof.
intros M D B Keys W St ((Reg & Links & Covered) & _).
pose proof(proj1 Reg)as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
destruct(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t hp
M Owned Room D B Ptr Keys (fun a Bound=>W a (N.le_trans _ _ _ Bound Max))(conj Reg Links))as(Rt & Lt).
split;[split;[exact Rt|split;[exact Lt|]]|exact St].
pose proof Covered as(h & parts & records & zones & ix & P & Frozen & Areas).
assert(h=hp)by(unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;now injection P).
subst h.
refine(covered_step dir (w2n arr+128) (w2n tx) owns s t hp hp parts records zones ix
Covered Frozen M Ptr _ (N.le_refl _) D B _ _ _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros b len Pick a C;apply W.
destruct(Areas b len Pick)as(_ & _ & End).
unfold contained_word in C;clear -C End TL MF Fst Limit Max;lia.
Qed.

Lemma account_stack stmt s t fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow Init.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr (proj2 Init) Run Flow)as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(account_older s t M D B (fun k I=>Keys k(in_or_app _ _ _ (or_intror I))) W St Init).
Qed.

Lemma account_operand s t:mapped s ->operand_heap s t ->startup_stack t ev rec ->Ready s ->Ready t.
Proof.
intros M (G & D & B & W);apply(account_older s t M D B);[intros;now rewrite G|exact W].
Qed.

Theorem registered_account_tail input ctxt s0 k fb T chg (ext:bool) h t r lower root stack tail l (builder:Qzd77.builder_region) a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz15.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->

(forall en z v aa ak,
reached fb h (account_lookup_body ext) en ->reached Qz15.entry_call start (account_lookup_body ext) en ->lower<=clock z ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z) ->
Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Final & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(account_operand h t Ms Done (proj1(proj1(proj2(proj2 Final)))) Init)|apply(account_frame l1 t F1)].
pose proof(account_operand h u1 Ms Keep1 (proj1(proj1(proj2(proj2 B1)))) Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(account_frame l2 l1 F2).
pose proof(account_operand u1 u2 M1 Keep2 (proj1(proj1(proj2(proj2 B2)))) Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Final & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(account_operand u2 l2 M2 Done (proj1(proj1(proj2(proj2 Final)))) Rows2)|apply(account_frame l3 l2 F3)].
pose proof(account_operand u2 u3 M2 Keep3 (proj1(proj1(proj2(proj2 B3)))) Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(account_stack chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(account_stack chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz15.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
assert(Rows5:Ready u5).
{ split;[|exact(proj1(proj1(proj2(proj2 B5))))].
exact(registered_warm_local bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR (proj1 Rows4)). }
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
apply(account_frame last l3 Ft).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia) Ben Kaddr Body (account_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(account_stack T u6 last 3 r Ct (path_mapped _ _ _ _ Ms Next) Fr Tail Lf
(account_frame z u6 eq_refl HZ)).
Qed.
End Account.
End Qz3532.

Module Qz3533.
Import Qzf0e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzeec Qz1d87 Qz1d93 Qz1d9c Qz22df Qz1d8d Qz11be Qzd77 Qze14 Qz12c Qzb Qz45f Qz953 Qzfc5 Qz26 Qz120e Qz483 Qz487 Qz1cb5 Qzf38 Qz1e Qz95b Qz13b8 Qzeeb Qz2ef Qz7ca Qz1d0 Qza0 Qz33ed Qz33ec Qz822 Qz1e3 Qzf Qz15 Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz3532.
Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Theorem registered_copy_charge input ctxt s0 k q h t r lower root stack tail l (builder:builder_region) a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\Ready t \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\Ready u /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(copy_binding_cells h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;exact(conj Done(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room h t Ms H (proj1(proj1(proj2(proj2 Done)))) Init)). }
pose proof(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room h u3 Ms H3 (proj1(proj1(proj2(proj2 B3)))) Init)as W3.
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec l3 t F3
(account_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room copy_charge u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(account_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room copy_charge u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz15.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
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
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
split;[|exact(proj1(proj1(proj2(proj2 B5))))].
exact(registered_warm_local bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c (strlit "acc") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR (proj1 W4)).
Qed.
End Account.
End Qz3533.

Module Qz3534.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzeec Qz1d87 Qz1d9c Qz1d9f Qz21c6 Qz192f Qz11be Qze14 Qz12c Qzd Qz1c2c Qzfaa Qz1d9e Qz96 Qzfc5 Qz1bd3 Qz483 Qz1c07 Qz487 Qz1cb5 Qz1e Qz13b8 Qzeeb Qz1c25 Qz1ac2 Qz2ef Qz30f Qz1d0 Qz489 Qza1 Qz33ed Qz2e8e Qzf Qz1d85 Qze74 Qz15 Qz11ad Qz1a0 Qz1e2 Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz3532 Qzf0e Qz13fa Qz257 Qz13fc.
Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma registered_copy_expand (start x t o:S) root stack tail l (builder:Qzd77.builder_region) a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz15.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz1d0.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Ready x ->Ready t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz15.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).

intros W;refine(account_older bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be _ Low (proj1 Sz) W).
intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
Qed.
End Account.
End Qz3534.

Module Qz3535.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzeec Qz1d87 Qz1d9c Qz1d9f Qz21c6 Qz192f Qz11be Qze14 Qz12c Qzd Qz1c2c Qzfaa Qz1d9e Qz96 Qzfc5 Qz1bd3 Qz483 Qz1c07 Qz487 Qz1cb5 Qz1e Qz13b8 Qzeeb Qz1c25 Qz1ac2 Qz2ef Qz30f Qz1d0 Qz489 Qza1 Qz33ed Qz2e8e Qzf Qz1d85 Qze74 Qz15 Qz11ad Qz1a0 Qz1e2 Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import HostMemory.
Import Qz3532 Qzf0e Qz1f2d Qz1248 Qz1029 Qz785 Qz489.
Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Context (h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack ((ev,rec)::tail).
Definition copy_end_ready (x:S):=
rj_inv h ev rec tail l bs tx msg fence first x /\placed_frame_buffer x ev /\Ready x.
Lemma registered_buffer_end (x z:S) args p ls rt r:
mapped x ->copy_end_ready x ->copy_span x ev args ->
Qz1d0.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->copy_end_ready z.
Proof.
intros Mx (J & Buf & Cell) Span En Body Flow;pose proof(proj1 Mx)as Cy.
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
- exact(account_older bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x z Mx D B ltac:(intros;now rewrite G) Low (proj1(proj1(proj1 Jz))) Cell).
Qed.

Lemma registered_copy_end (x z:S) r:
mapped x ->copy_end_ready x ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H (I & Fp & K);pose proof(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(buffer_data_transfer s t ev E Fp)(account_older bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t Ms D H ltac:(intros;now rewrite (f_equal snd E:globals t=globals s)) ltac:(intros;now rewrite (f_equal fst E:memory t=memory s)) (proj1(proj1(proj1 It))) K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).

assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u /\P u /\memory_globals y=memory_globals u /\memaddrs y=memaddrs u /\be y=be u).
assert(Shift:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0 (w & Mw & Pw & Ew & Dw & Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u (w & Mw & Pw & Ew & Dw & Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I & Fp & K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(mapped_preserved _ _ _ _ Body Mu)|split;[|auto]].
exact(registered_buffer_end u y args p ls rt o Mu
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->launch_flow r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(checked_effects_sound copy_guard x Lift Shift Allow Calls M copy_guard Check x o t
(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl))))) E Flow). }
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I & Buf & K).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(checked_stack_keep y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(buffered_phrase copy_pc y z ev rec 3 r CheckPC My Fr (conj(proj1(proj1(proj1 I)))Buf) R Lf))|].
exact(account_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.
End Qz3535.

Module Qz3536.
Import Qz34d0 Qz1d91 Qz33ef Qzc8c Qz190f Qze13 Qza01.
Import Qz3206.
Import Qza1 Qze74 Qz13fc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qzeec Qz1d87 Qz21dd Qz21df Qz1d8c Qz1d93 Qz1d8a Qz1d8d Qzd77 Qze14 Qzb Qz1cc8 Qze93 Qz45f Qz45e Qz96 Qz136 Qz953 Qz26 Qz120e Qz11a8 Qz483 Qz487 Qz1cb5 Qzf38 Qz1e Qz95b Qz13b8 Qzeeb Qz2ef Qz7ca Qzf0e Qz1d0 Qz1170 Qza0 Qz33e9 Qz33ec Qz1e3 Qzf20 Qzf Qz1d85 Qz15 Qz13fe Qz1ccd Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.

Import Qz34c6 Qz1ccf Qz3bb Qz258 Qzd80 Qzd7d Qz1847 Qz18d5 Qz45e Qz26 Qzd.
Local Abbreviation getter:=(function_body guestFn_ext_code_of).

Example external_index_key:call_global_check(builder_index_name false)
(enabled(checked_keys(builder_index_name false)))getter=true.
Proof. vm_compute;reflexivity. Qed.

Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.

Theorem ready_external_lookup input ctxt s0 k lower h root stack tail l aa ak en z v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start getter en ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached Qz15.entry_call start getter en ->lower<=clock z ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(getter,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Bounds Order Early O Room Sub Site Time Ben Kaddr Body ((Reg & Links & Covered) & St).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Ben as(N & Ien & _ & Ix & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).


destruct(registered_ext_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en z v lower _ D O U P Time Nib Sponge Pl Early Kaddr Hi Fit Body (conj Reg Links))as(Rz & Lz).
destruct Ix as(RM & Cache & Idx).
pose proof(proj1 Order)as Above.
split;[split;[exact Rz|split;[exact Lz|]]|].
- pose proof Covered as(hp & parts & records & zones & ix & Ptr & Frozen & Areas).
pose proof(proj1 Reg)as(h0 & os & fs & wm & H & _ & Max & _).
assert(h0=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H).
subst h0.
destruct(returning_marked_heap_floor getter en z (w2n hp) v (proj1 M) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max))) Body)
as(top & End & Grow & _).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(covered_step dir (w2n arr+128) (w2n tx) owns en z hp top parts records zones ix
Covered Frozen M Ptr End Grow Dom Byte _ _ _).
+ destruct Frozen as(_ & (_ & Name & _) & _).
destruct(proj2 Rz)as(? & ? & ? & ? & ? & ? & ? & _ & (_ & NameZ & _) & _).
now rewrite Name,NameZ.
+ exact(full_globals_sound _ _ (checked_keys_sound _) _ external_index_key en z _ (proj1 M) Body).
+ intros b len Pick a C.
destruct(Areas b len Pick)as(Own & Low & _).

pose proof C as(LowA & _).
refine(proj1(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log _ msg fence first _ D
Site U P Time ltac:(lia) RM Cache Idx Order Kaddr Hi Fit Body en a ltac:(lia) _)).
split;[reflexivity|exists owns;split;[exact(proj1 Reg)|split;[lia|exists b,len;auto]]].
- pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first _ D
Site U P Time ltac:(lia) N Ien RM Cache Idx Order Kaddr Hi Fit Body)as Iz.
exact(proj1(proj1(proj1 Iz))).
Qed.
End Account.
End Qz3536.

Module Qz3537.
Import Qz3206.
Import Qza1 Qze74 Qz13fc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qzeec Qz1d87 Qz21dd Qz21df Qz1d8c Qz1d93 Qz1d8a Qz1d8d Qzd77 Qze14 Qzb Qz1cc8 Qze93 Qz45f Qz45e Qz96 Qz136 Qz953 Qz26 Qz120e Qz11a8 Qz483 Qz487 Qz1cb5 Qzf38 Qz1e Qz95b Qz13b8 Qzeeb Qz2ef Qz7ca Qzf0e Qz1d0 Qz1170 Qza0 Qz33e9 Qz33ec Qz1e3 Qzf20 Qzf Qz1d85 Qz15 Qz13fe Qz1ccd Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.

Import Qz34c6 Qz1ccf Qz3bb Qz258 Qzd80 Qzd7d Qz1847 Qz18d5 Qz45e Qz26 Qzd.
Local Abbreviation getter:=(function_body guestFn_get_account).

Example getter_index_key:call_global_check(builder_index_name false)
(enabled(checked_keys(builder_index_name false)))getter=true.
Proof. vm_compute;reflexivity. Qed.

Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.

Theorem ready_balance_getter input ctxt s0 k lower h root stack tail l aa ak en z v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n bs<=w2n arr+128 ->
under_output start getter en ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached Qz15.entry_call start getter en ->lower<=clock z ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(getter,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Base O Room Sub Site Time Ben Kaddr Body ((Reg & Links & Covered) & St).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Ben as(N & Ien & _ & Ix & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

destruct(scratch_getter_links getter (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v _
D U P Nib Sponge Pl Floor Arr O Site Body Time Room Sub Kaddr Hi Fit Reg Links)as(Rz & Lz).
split;[split;[exact Rz|split;[exact Lz|]]|].
- pose proof Covered as(hp & parts & records & zones & ix & Ptr & Frozen & Areas).
pose proof(proj1 Reg)as(h0 & os & fs & wm & H & _ & Max & _).
assert(h0=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H).
subst h0.
destruct(get_account_heap_grows en z (w2n hp) v (proj1 M) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max))) Body)
as(top & End & Grow & _).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(covered_step dir (w2n arr+128) (w2n tx) owns en z hp top parts records zones ix
Covered Frozen M Ptr End Grow Dom Byte _ _ _).
+ destruct Frozen as(_ & (_ & Name & _) & _).
destruct(proj2 Rz)as(? & ? & ? & ? & ? & ? & ? & _ & (_ & NameZ & _) & _).
now rewrite Name,NameZ.
+ exact(full_globals_sound _ _ (checked_keys_sound _) _ getter_index_key en z _ (proj1 M) Body).
+ intros b len Pick a C.
destruct(Areas b len Pick)as(Own & Low & _).
apply(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log _ msg fence first
D Site U P Body Time ltac:(lia) _ (or_introl(or_intror(conj Hi Fit))) Kaddr Ix owns (proj1 Reg) a).
split;[destruct C;lia|exists b,len;auto].
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _ (proj2(proj2 Ix)) Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first sp D
Site U P Body Time N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))ltac:(lia)
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exact(proj1(proj1(proj1 Iz))).
Qed.
End Account.
End Qz3537.

Module Qz3538.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1d87 Qz1d9c Qz1d9d Qz20db Qz20e0 Qz20e1 Qz1d9f Qz2265 Qzd77 Qz12c Qzd Qzb Qz1cc8 Qze93 Qzfaa Qz1d91 Qz45e Qz96 Qzfc5 Qz26 Qz483 Qz1c07 Qz1cb5 Qz1f41 Qz2ef3 Qz1e Qz95b Qze13 Qz13b8 Qz2ef Qz7ca Qz30f Qz1d0 Qza1 Qz33ed Qz33f0 Qz33f1 Qz33ef Qz2e8e Qz822 Qz1e3 Qzf Qz15 Qz11ad Qza01 Qz1e2 Qzaf Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz3533 Qz3534 Qz3535 Qzf0e Qzd77.
Import Qz3536 Qz1d91 Qz190f Qze13 Qza01.
Import Qz3206.
Import Qza1 Qze74 Qz13fc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qzeec Qz1d87 Qz21dd Qz21df Qz1d8c Qz1d93 Qz1d8a Qz1d8d Qzd77 Qze14 Qzb Qz1cc8 Qze93 Qz45f Qz45e Qz96 Qz136 Qz953 Qz26 Qz120e Qz11a8 Qz483 Qz487 Qz1cb5 Qzf38 Qz1e Qz95b Qz13b8 Qzeeb Qz2ef Qz7ca Qzf0e Qz1d0 Qz1170 Qza0 Qz33e9 Qz33ec Qz1e3 Qzf20 Qzf Qz1d85 Qz15 Qz13fe Qz1ccd Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.

Import Qz34c6 Qz1ccf Qz3bb Qz258 Qzd80 Qzd7d Qz1847 Qz18d5 Qz45e Qz26 Qzd.
Import Qz3537 Qz3532 Qz20da.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.



Theorem ready_copy_handler input ctxt s0 k lower h root stack tail l aa ak fb z0 r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start fb h ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

fb=function_body guestFn_op_extcodecopy ->copy_ready h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z0) ->finish_or_error r ->lower<=clock z0 ->Ready h ->Ready z0.
Proof.

intros D start U P Nib Sp Pl Bounds Order Early (out & Init & Path) Room Sub -> Copy Buf Bh Run Good Low Rh.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Init Path)as Root.
set(fb:=function_body guestFn_op_extcodecopy)in *.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).

destruct(registered_copy_charge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec Own Room input ctxt s0 k copy_after_warm h z0 r lower root stack tail l builder aa ak
D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ exact(proj2 Done). }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached Qz15.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(registered_copy_expand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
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
assert(FnCode:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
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

pose proof(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec y en Frame WatchY)as WatchEn.
assert(O:under_output start (function_body guestFn_ext_code_of) en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path In)). }
pose proof(ready_external_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub
CodeSite ltac:(lia) Ben Kaddr Body WatchEn)as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(copy_ready_span h ev rec Mh Fr Gap (proj1(proj1(proj1(proj2 Bh)))) Buf Copy h eq_refl
(seen_journal_cells h ev (proj1 Mh) Warm Code) u Next site args w Here AtCall Bw). }

destruct(registered_copy_end bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec Own Room h root stack tail l N u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(rj_frame z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz
(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec z u eq_refl WatchZ)))
Span Tail Good)as(_ & _ & Field).
exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ev rec fin z0 (eq_trans F Ft) Field).
Qed.
End Account.
End Qz3538.

Module Qz3539.
Import Qz2ef.
Import Qz30f.
Import panProps.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qzb Qz200 Qz483 Qz487 Qz1e Qzfa Qzeb Qz1928 Qzf0e Qz1d0 Qza14 Qza0 Qz303e Qz18bb Qz1930 Qzf Qzeea Qz6f Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz20af Qz12dc Qz303f Qz3040 Qz3020 Qz2faa.
Import asm.
Import extra.

(* Reflect the exact call and operand expressions. Only LOG takes an argument. *)
Definition writer_callee (n:N):funname*list(exp 64):=
match n with
|49=>(strlit "op_balance",[]) |59=>(strlit "op_extcodesize",[])
|60=>(strlit "op_extcodecopy",[]) |63=>(strlit "op_extcodehash",[])
|71=>(strlit "op_selfbalance",[]) |84=>(strlit "op_sload",[])
|85=>(strlit "op_sstore",[]) |93=>(strlit "op_tstore",[])
|240=>(strlit "op_create",[]) |241=>(strlit "op_call",[])
|242=>(strlit "op_callcode",[]) |244=>(strlit "op_delegatecall",[])
|245=>(strlit "op_create2",[]) |250=>(strlit "op_staticcall",[])
|255=>(strlit "op_selfdestruct",[])
|_=>(strlit "op_log",[Op asm.Sub [Var Local (strlit "op");panLang.Const(n2w 160)]])
end.

Definition routed_writer (n:N):option(funname*list(exp 64)):=
match dispatch_route(n2w n)dispatcher with
|Some(_,Some(Seq (panLang.Call(Some(None,None)) f args)(panLang.Return _)))=>Some(f,args)
|_=>None end.
Example writer_routes:map routed_writer packet_writers=map (fun n=>Some(writer_callee n))packet_writers.
Proof. vm_compute;reflexivity. Qed.

Lemma writer_route n:List.In n packet_writers ->routed_writer n=Some(writer_callee n).
Proof.
generalize writer_routes;generalize packet_writers as xs.
induction xs as[|a xs IH];[contradiction|].
cbn[map];intros Eq [<-|In];injection Eq as Head Tail;[exact Head|exact(IH Tail In)].
Qed.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let L:=fun s:state 64 F=> (registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s) /\driver_stack_placed s.

Definition payment_handler (s:state 64 F)(byte:word 8) lower:=
let entry:=dispatch_entry s(w2w byte) in
let '(f,args):=writer_callee(w2n byte) in
forall ls rt r z,Qz1d0.entry_call entry f args (ep_bodyof f) ls rt ->
let call:=set_locals ls(dec_clock entry) in
reached frame_dispatch_call s (ep_bodyof f) call ->
evaluate(ep_bodyof f,call)=(r,z) ->finish_or_error r ->lower<=clock z ->L call ->L z.

Lemma handler_leaf s byte lower:
mapped s ->List.In(w2n byte)packet_writers ->payment_handler s byte lower ->
payment_opcode_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s byte lower.
Proof.
intros M In Body;unfold payment_opcode_leaf;cbv zeta;set(entry:=dispatch_entry s(w2w byte));intros steps dest fn args ret Route At res z E Flow Cut Live.
pose proof(writer_route _ In)as W.
unfold routed_writer in W;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in W.
rewrite Route in W;destruct dest as[[[d|][h|]]|];try discriminate W.
injection W as W;unfold payment_handler in Body;rewrite <-W in Body;fold entry in Body.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look in E;[|injection E as <- <-;contradiction].
destruct(clock entry=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz1d0.entry_call entry fn args b ls rt)by(exists vs;auto).
pose proof(ep_entry_body _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) Enter)as Name;subst b.
set(call:=set_locals ls(dec_clock entry)).
assert(Here:reached frame_dispatch_call s (ep_bodyof fn) call)
by(exact(entry_reached _ _ _ _ _ _ _ _ _ At (conj eq_refl eq_refl) Enter)).
assert(Start:L call)by(exact(payment_leaf_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns entry call eq_refl Live)).
fold call in E;destruct(evaluate(ep_bodyof fn,call))as[[out|]u]eqn:B in E;[destruct out as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|injection E as <- <-].
eapply (payment_leaf_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u);[reflexivity|exact(Body ls rt _ u Enter Here B I Cut Start)].
- injection E as <- <-.
eapply (payment_leaf_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u);[reflexivity|exact(Body ls rt _ u Enter Here B Flow Cut Start)].
Qed.
End Driver.
End Qz3539.

Module Qz353a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd80 Qzef2 Qzeec Qz505 Qz1f2f Qz1d9b Qz1d8a Qz1f2d Qz1d89 Qz1db0 Qz1f2c Qz1db3 Qz1f50 Qz1db2 Qzd77 Qz12c Qzd Qz258 Qz170c Qz1a9c Qz96 Qz136 Qz169f Qzd6c Qz483 Qz1033 Qz1e Qze13 Qz1bf6 Qz959 Qz2ef Qz95a Qz1257 Qzf0e Qz1d0 Qza1 Qz31d3 Qz321c Qz321b Qz3169 Qz1248 Qz1967 Qz1e3 Qzf Qz819 Qz13c1 Qz1029 Qz15 Qz13fe Qza01 Qz84f Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz34bc Qz34bd Qz18bb Qz18b3 Qz190f Qzd7d Qz2ea6 Qz1a8a Qz192d Qz265b Qz171b Qz1716 Qzd81 Qza0.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.


Theorem registered_tstore (start h t:state 64 F) ev rec kb r:
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz15.entry_call start(function_body guestFn_op_tstore)h ->
frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->creation_journal_names h log ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
startup_stack h ev rec ->G h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
G t /\startup_stack t ev rec.
Proof.
intros builder M0 Site Fr Gap Kb Low Kgap KeyGap (J & Cap) Sk Order Live Init Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Bounds as(Before & JB & BA & AT & AF).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
assert(Fit:w2n kb+32<=scratchStart).
{ pose proof(proj1(proj1 Init))as(hp & _ & _ & _ & _ & _ & Max & Bl & Tl & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max;lia. }
assert(R:runtime_message_tables h bs pl rows n bo arr tx log builder msg fence first)
by(exact(runtime_subset h bs tx msg fence first _ owns (proj1(proj1 Init)) (fun b len A=>Cover b len(or_introl A)))).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Low Kgap)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ R Apart))as Rh.
pose proof(proj1 Live)as Ev.
assert(Owned:owns packet bytes)by(exact(Cover _ _ (or_intror(conj eq_refl eq_refl)))).
set(P:=fun x=>G x /\startup_stack x ev rec).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & Current).
split;[|exact(startup_stack_data x y ev rec E Current)].
pose proof(proj1(proj1 Rx))as(top & _ & _ & _ & Ptr & _).
refine(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y top
Mx Owned Room D B Ptr _ _ Rx);intros;injection E as Mem Gl;[now rewrite Gl|now rewrite Mem]. }
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj Init Live) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Rx & Current) En Body Flow.
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).

split;[|exact StackZ].
pose proof(proj1(proj1 Rx))as(top & _ & _ & _ & Ptr & _ & Lim & _).
refine(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z top
(path_mapped _ _ _ _ M At) Owned Room D B Ptr (fun k I=>Keys k(List.in_or_app _ _ _ (or_intror I))) _ Rx).
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x b ls rt o z At W (vs & A & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & Current) En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(Gl & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).

split.
+ assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & _).
split.
* refine(registered_heap_above x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (w2n bs)
(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (proj1 Rx) Prefix (N.le_refl _) ltac:(lia) ltac:(lia) _ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
* assert(show_fence:w2n fence<=w2n hp)by lia. refine(payment_links_window x z bs tx msg fence first hp hp owns hp 0 (w2n bs)
(proj1(proj1 Rx)) H _ (N.le_refl _) (or_introl (show_fence)) (or_intror eq_refl) _ _ D B (N.le_refl _) (or_intror Prefix) _ (proj2 Rx)).
-- unfold heap_ptr_at;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
+ apply(transient_stack x z ev rec Fr Current);[intros k _;now rewrite Gl|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & Gl).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
pose proof(transient_stack x z ev rec Fr Current (transient_frame_keys x z args b ls rt o C En Body)
(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(Qz13c1.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.

split;[|exact End].
refine(registered_transient bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start en z ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1257.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap ltac:(rewrite Gl;exact Sk) So _ (transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x en eq_refl Rx) Body).
unfold creation_journal_names;rewrite Gl;exact(conj J Cap).
Qed.
End Driver.
End Qz353a.

Module Qz353b.
Import Qz3539 Qz338d Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition history_handler_writers(start s:state 64 HostMemory.HostMemory)lower :=
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->writer_input bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a ->
(List.In(w2n op)packet_writers ->
forall wide:word 64->N->Prop,(wide=owns \/payment_light_writer a(w2n op) \/List.In(w2n op)launch_bytes) ->
(forall p len,owns p len ->wide p len) ->
payment_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).

Lemma history_handler_sites start s lower:
mapped s ->history_handler_writers start s lower ->
writers_at_head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros M Supply a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl.
exact(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower
(path_mapped _ _ _ _ M At) Writer
(Supply a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl)).
Qed.
End Driver.
End Qz353b.

Module Qz353c.
Import Qzd7d Qz1e3.
Import Qz3539 Qz338d Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2e78 Qz1bc3 Qz1bc4 Qz353a Qz353b Qz3539 Qz1716 Qz31d2 Qz15 Qz136 Qza01 Qzd6c Qza0 Qz12dc.
Import SourceSemantics.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition history_after_tstore(start s:state 64 HostMemory.HostMemory)lower :=
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->writer_input bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a ->
(List.In(w2n op)packet_writers ->w2n op<>93 ->
forall wide:word 64->N->Prop,(wide=owns \/payment_light_writer a(w2n op) \/List.In(w2n op)launch_bytes) ->
(forall p len,owns p len ->wide p len) ->
payment_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).


Theorem history_tstore_handler input ctxt s0 k head lower stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start driver head ->
bytes=w2n stop-w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
history_after_tstore start head lower ->
history_handler_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start M Root Size Base Room Bounds Journal Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl.
destruct(N.eq_dec(w2n op)93)as[Byte|Ne].
2:{ exact(Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne wide Why Incl). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct Origin as(pre & Past & On & Cut & Same & Hist & _).
pose proof(Journal pre(buffer_prefix_reached head pre Past))as Names.
assert(J:creation_journal_names a log)by(unfold creation_journal_names;rewrite(f_equal globals Same:globals a=globals pre);exact Names).
pose proof(proj1(proj1(proj1 Live)))as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(initialized_dispatch_key_bounds input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hi).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k a _ _ D Site (reached_root _ _))as(bs0 & B & K0).
rewrite Bs in B;injection B as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(dispatch_key_gap input ctxt s0 k a bs tx log D M Site Bs Ts (proj1 J) BT)as KeyGap.
unfold payment_handler;rewrite Byte;cbn[writer_callee];cbv zeta.
intros ls rt r z Enter Call Run Flow Cost (Reg & ev & rec & Fr & Small & Gap & Stack).
assert(Name:ep_bodyof(strlit "op_tstore")=function_body guestFn_op_tstore)by(vm_compute;reflexivity).
rewrite Name in Call,Run.
unfold L,G in *;rewrite Size in Reg|-*.
destruct(registered_tstore bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p len R=>Incl p len(Base p len R)) Room Bounds start _ z ev rec kb r M
(reached_trans _ _ _ _ _ _ Site Call) Fr Gap Key Lo Hi KeyGap J K0 Order Stack Reg Run Flow)as(Result & End).
exact(conj Result(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Gap End)))))).
Qed.
End Driver.
End Qz353c.

Module Qz353d.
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

Import Qz1c00 Qz1f75 Qz1f76 Qz1d9b Qz1d9a Qz20c6 Qz12c Qzd Qzb Qz1418 Qz13eb Qz1b30 Qzfc2 Qz200 Qz96 Qz136 Qzd9f Qzfc5 Qz483 Qz487 Qz1c3d Qz1c40 Qz1c30 Qz1e Qz13b8 Qzfa Qz20c7 Qz1d0 Qz489 Qza0 Qza1 Qz432 Qz1930 Qz1e3 Qzf Qz15 Qz35c Qz11ad Qzaf.
Import Qz20c9 Qz20ca Qz20cb Qz1a0 Qz9b.
Import Qz20cc Qz1b53 Qzf0e Qz2e8 Qz362 Qzee5 Qzeb Qz6f Qz13e3.
Import Qzf20 Qz20c8 Qzda6 Qz769 Qz20ce BBCopy Qz2ee6.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.


Import Qz2ef Qz2c62 Qz1f6b Qz13fc Qz13fa Qz257 Qz1b20 Qz1c2e Qz1210 Qz1928 Qz2b8d Qz3331 Qz316d Qz2ee7 Qz18bb Qz19ce Qz1723 Qz18b3 Qz819.

Local Example log_directory_checks:
forallb(entry_ok(strlit "bal_accounts")after_builder_name)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")after_builder_name (function_body guestFn_op_log)=true /\
forallb(entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)after_builder_name (function_body guestFn_op_log)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* Log vectors can grow into the heap. The live table layout separates
   those writes from lookup cells. The directory uses only the older
   portion of the heap, below the transaction record. *)
Section Log.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Theorem registered_log_body (start a t:state 64 F) ev rec l nt r:
mapped start ->reached Qz15.entry_call start (function_body guestFn_op_log) a ->
has_word a(strlit "ntopics")nt ->w2n nt<=4 ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state a ev rec ->watched_logs(state_frame a)ev rec l ->
full_packet a ev rec ->gas_cell a ev 88=panSem.Word l ->
reserved_log a bs tx msg fence first ev ->
placed_frame_buffer a ev ->guest_arenas a ->copy_ready a ->
history_read_limit a dir (w2n tx) ->
evaluate((function_body guestFn_op_log),a)=(r,t) ->finish_or_error r ->G a ->G t /\driver_stack_placed t.
Proof.
intros M Site Nt Nb Fr Low Gap St Logs Full Slot Res Buf A Copy Limit Call Flow ((Group & Catalog) & Links).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Group as(hp & os & fs & wm & L).
change(owned_rollback_layout a bs tx msg fence first hp os fs wm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & LimitHp & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
pose proof(band_log_storage a ev rec l bs tx msg fence first hp owns Full Slot Res Group H)as Storage.
set(Q:=fun c=>w2n c+8<=w2n tx \/frozen_lookup a hp bs tx msg owns c)in *.
pose proof Storage as(data & count & cap & _ & Hi & _ & _ & _ & _ & _ & _ & Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c W;exact(proj1(Cells c W))).
pose proof(proj1(proj1 St))as Ev.
destruct(copy_cells a ev Buf A (Copy ev Ev))as(H32 & G64 & Gas & AlignLen & _).
assert(Aligned:len_aligned a ev)by(eexists;exact(conj H32 AlignLen)).
pose proof(log_guard_body start a ev rec l nt _ _ hp Q H Hi Below M Site Ma Fr Gap Nt Nb Ev A
(load_cell_word a ev 16) G64 Gas)as Body.
assert(Lf:launch_flow r)by(destruct r;[exact Flow|contradiction Flow]).
assert(L0:log_meter a ev rec l a).
{ split;[exact(conj St Logs)|].
split;[exact Buf|split;[exact A|split;[intros c _;reflexivity|]]].
split;[exact(conj St Aligned)|apply N.le_refl]. }
assert(Init:log_guard a ev rec l(w2n hp)Q a).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply vector_origin_start|exact Storage]. }
destruct(Body a r t(reached_root _ _)Init Call Lf)as(((Sz & _) & _ & Arena & _) & Bs & Ts & Keep & High & top & Le & _ & _ & _ & _ & Pt & Lim & _).
destruct Arena as(v & fp & sp & (Hh & _) & _ & _ & _ & _ & _ & Align & _).
unfold heap_ptr_at in Pt;rewrite Hh in Pt;injection Pt as <-.
pose proof(proj1 Sz)as Stack.
assert(Span:w2n hp<=w2n v<=w2n heap_limit)by exact(conj Le Lim).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Cold:forall c,lookup_layout_cell bs tx msg(os++fs)c ->memory t c=memory a c).
{ intros c C;apply Keep;right;exists os,fs,wm;do 4(split;[assumption|]).
destruct C as[B|[T|[Msg|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
split;[|exists ev,rec;auto].
split.
- split.
+ apply(reserved_tables_across_layout_frame a t bs tx msg fence first hp v _ Group H Hh Align Span Bs Ts Dom Byte).
intros o f w O F0 W G0 c C;apply Keep;right;exists o,f,w;auto.
+ destruct Limit as(h & parts & records & zones & D & Read).
assert(h=hp)by(pose proof(proj1 D)as P;unfold heap_ptr_at in H,P;rewrite H in P;now injection P).
subst h.
pose proof Catalog as(q & ps & rs & zs & old & fresh & ix & PtrQ & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
assert(q=hp)by(unfold heap_ptr_at in H,PtrQ;rewrite H in PtrQ;now injection PtrQ).
subst q.
destruct log_directory_checks as(C & K & I & J).
refine(frozen_cold_catalog a t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp v os fs wm (w2n tx) parts records zones ix
Ma Catalog L Cold Hh (proj1 Span)
(run_keeps_key _ _ C ((function_body guestFn_op_log),a)(proj1 Ma) K _ _ Call)
(run_keeps_key _ _ I ((function_body guestFn_op_log),a)(proj1 Ma) J _ _ Call) Dom Byte
(ex_intro _ hp(conj D(conj Read(conj Name Ready)))) _).
intros b len P c Cell;apply Keep;left.
assert(Fit:w2n b+len<=w2n tx)by(destruct P as[P|P];[exact(proj1 Read b len P)|exact(proj2 Read ix Name Ready b len P)]).
unfold contained_word in Cell;lia.
- exact(payment_cold_growth a t bs tx msg fence first hp v os fs wm owns L Cold Hh (proj1 Span)
(eq_trans Bs BG)(eq_trans Ts TG) Dom Byte Links).
Qed.
End Log.
End Qz353d.

Module Qz353e.
Import Qz1e3.
Import Qz13eb.
Import Qzb.
Import Qzd Qz1b20 Qz96.
Import Qzf20.
Import Qz2ec3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2faa BBCopy Qz20cb Qz20ce Qz20d3 Qz239b Qz1a70 Qz1f6b Qz12c Qz13e7 Qz1b30 Qzda6 Qz200 Qz36a Qzfc5 Qz1e Qz13b8 Qz2ef Qz1c59 Qz1c5b Qz1d0 Qza0 Qza1 Qz30de Qz2ec4 Qz2eec Qz2ec5 Qz2ec2 Qz1ba7 Qz1b21 Qzf Qz15 Qz1a0 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1f75 Qz20d3 Qz1f71 Qz12dc Qz13e3 Qz136 Qzd9f Qz2b8d Qz3306 Qz353d Qz3539 Qzfa.
Import lemmas.
Import asm.
Import list.
Import extra.

Lemma log_handler_topics (a:S) (op:word 8) ls rt:
mapped a ->160<=w2n op<=164 ->
let s:=dispatch_entry a (w2w op) in
Qz1d0.entry_call s(strlit "op_log")
[panLang.Op asm.Sub [Var Local(strlit "op");panLang.Const(n2w 160)]]
(function_body guestFn_op_log) ls rt ->
exists nt,has_word(set_locals ls(dec_clock s))(strlit "ntopics")nt /\w2n nt<=4.
Proof.
intros M Range s (vs & Args & Code & _).
assert(Op:has_word s(strlit "op")(n2w(w2n op)))by reflexivity.
set(args:=([panLang.Op asm.Sub [Var Local(strlit "op");panLang.Const(n2w 160)]]:list(exp 64))).
set(topics:=(n2w (w2n op)-n2w 160:word 64)%w).
assert(Tval:w2n topics=(w2n op)-160).
{ unfold topics;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by (change(dimword 64)with 18446744073709551616;lia);reflexivity|].
apply WORD_LS;change(160<=w2n(n2w (w2n op):word 64));rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A:extra.OPT_MMAP(eval s)args=Some[ValWord topics])by(unfold args;cbn[eval extra.OPT_MMAP];rewrite Op;reflexivity).
set(bound:=(FEMPTY |+ (strlit "ntopics",ValWord topics)) : fmap mlstring(panSem.v 64)).
assert(Look:lookup_code guest_table(strlit "op_log")[ValWord topics]=Some((function_body guestFn_op_log),(bound,One))).
{ assert(Fn:FLOOKUP guest_table(strlit "op_log")=Some([(strlit "ntopics",One)],((function_body guestFn_op_log),One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;assert(B:bool_decide (list.LIST_REL (fun vs : mlstring*shape => eq (snd vs) ∘ shape_of) [(strlit "ntopics",One)] [ValWord topics])=true) by (apply bool_decide_spec;constructor;[reflexivity|constructor]);rewrite B;reflexivity. }
change(extra.OPT_MMAP(eval s)args=Some vs)in Args;rewrite A in Args;injection Args as <-.
assert(Cs:code s=guest_table)by exact(proj1 M). rewrite Cs,Look in Code;injection Code as <- <-.
exists topics;split;[reflexivity|rewrite Tval;lia].
Qed.

Theorem packet_log_handler (start pre a:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns (op:word 8) lower:
mapped start ->reached Qz15.entry_call start frame_dispatch_call a ->
List.In(w2n op)log_bytes ->state_frame a=state_frame pre ->
banked_buffer_head start pre ->packet_full_head start pre ->receipt_packet_stack pre msg ->
packet_owner pre bs tx msg fence first ->guest_arenas pre ->copy_ready a ->
history_read_limit pre dir (w2n tx) ->
payment_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower.
Proof.
intros M Site In Same (ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) Full Floor Own Arena Copy Limit.
assert(Chain:current_chain pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Inv) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Low.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Floor Own)
ev rec tail Chain ev rec (or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Name:writer_callee(w2n op)=(strlit "op_log",
[panLang.Op asm.Sub [Var Local(strlit "op");panLang.Const(n2w 160)]])).
{ destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. }
unfold payment_handler;rewrite Name;cbv zeta.
intros ls rt r z Entry Call Run Flow Cost (Reg & _).
assert(Body:ep_bodyof(strlit "op_log")=function_body guestFn_op_log)by(vm_compute;reflexivity).
rewrite Body in Entry,Call,Run.
destruct(log_handler_topics a op ls rt (path_mapped _ _ _ _ M Site) Range Entry)as(nt & Nt & Small).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Eq:state_frame en=state_frame pre)by exact Same.
refine(registered_log_body bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start en z ev rec l nt r
M (reached_trans _ _ _ _ _ _ Site Call) Nt Small Fr Low Gap _ _ _ _ (reserved_log_transfer pre en bs tx msg fence first ev Eq Res)
_ _ Copy (history_limit_same pre en dir _ Eq Limit) Run Flow Reg).
- change(executing_stack_state(state_frame en)ev rec);now rewrite Eq.
- rewrite Eq;exact(watched_logs_start pre ev rec tail l Fr Inv).
- change(Qz1b20.full_packet(state_frame en)ev rec);rewrite Eq;exact(proj1(proj1(proj2 Inv))).
- change(gas_cell(state_frame en)ev 88=panSem.Word l);rewrite Eq;exact(proj2(proj2(proj2 Inv))).
- change(placed_frame_buffer(state_frame en)ev);now rewrite Eq.
- change(guest_arenas(state_frame en));now rewrite Eq.
Qed.
End Qz353e.

Module Qz353f.
Import Qz3302.
Import Qz353c Qz353e Qz7cd Qz45f Qz7ca.
Import Qzd7d Qz1e3.
Import Qz3539 Qz338d Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2e78 Qz1bc3 Qz1bc4 Qz353a Qz353b Qz3539 Qz1716 Qz31d2 Qz15 Qz136 Qza01 Qzd6c Qza0 Qz12dc.
Import SourceSemantics.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition history_after_log(start s:state 64 HostMemory.HostMemory)lower :=
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->writer_input bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a ->
(List.In(w2n op)packet_writers ->w2n op<>93 ->~List.In(w2n op)log_bytes ->
forall wide:word 64->N->Prop,(wide=owns \/payment_light_writer a(w2n op) \/List.In(w2n op)launch_bytes) ->
(forall p len,owns p len ->wide p len) ->
payment_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).


Theorem history_log_handler input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start driver head ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
history_after_log start head lower ->
history_after_tstore bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start M Root U P Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne wide Why Incl.
destruct(classic(List.In(w2n op)log_bytes))as[InLog|Outside].
2:{ exact(Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne Outside wide Why Incl). }
destruct Origin as(pre & Past & On & Cut & Same & Hist & ((Bank & _) & (Full & Floors & Owner & _) & _) & _ & Copy & Limit & _).
pose proof(consumer_arenas start pre frame_loop lower M (Qz45f.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Past)) ltac:(lia))as Arena.
exact(packet_log_handler start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide op lower
M (reached_trans _ _ _ _ _ _ Root At) InLog Same Bank Full Floors Owner Arena (Copy (or_intror InLog)) (covered_limit _ _ _ _ _ Limit)).
Qed.
End Driver.
End Qz353f.

Module Qz3540.
Import Qz3536 Qz1d91 Qz190f Qze13 Qza01.
Import Qz3206.
Import Qza1 Qze74 Qz13fc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qzeec Qz1d87 Qz21dd Qz21df Qz1d8c Qz1d93 Qz1d8a Qz1d8d Qzd77 Qze14 Qzb Qz1cc8 Qze93 Qz45f Qz45e Qz96 Qz136 Qz953 Qz26 Qz120e Qz11a8 Qz483 Qz487 Qz1cb5 Qzf38 Qz1e Qz95b Qz13b8 Qzeeb Qz2ef Qz7ca Qzf0e Qz1d0 Qz1170 Qza0 Qz33e9 Qz33ec Qz1e3 Qzf20 Qzf Qz1d85 Qz15 Qz13fe Qz1ccd Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.

Import Qz34c6 Qz1ccf Qz3bb Qz258 Qzd80 Qzd7d Qz1847 Qz18d5 Qz45e Qz26 Qzd.
Import Qz3537 Qz3532 Qz20da.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.


Theorem ready_balance_handler input ctxt s0 k lower h root stack tail l aa ak fb z r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start fb h ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(fb=function_body guestFn_op_balance \/fb=function_body guestFn_op_extcodehash \/fb=function_body guestFn_op_extcodesize) ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z) ->finish_or_error r ->lower<=clock z ->Ready h ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Bounds Order Early (out & Init & In) Room Sub Kind Bh Run Good Time Rh.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Core:forall en t v a b,
reached fb h (function_body guestFn_get_account) en ->
reached Qz15.entry_call start (function_body guestFn_get_account) en ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),t) ->
Ready en ->Ready t).
{ intros en t v a b Site.
refine(ready_balance_getter bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia) ltac:(lia) ltac:(lia) _ Room Sub).
exists out;exact(conj Init(Qz1e3.reached_trans _ _ _ _ _ _ In Site)). }
destruct Kind as[->|[->| ->]].
- exact(registered_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room
input ctxt s0 k _ bal_tail bal_charge false h z r lower root stack tail l _ aa ak
D op_balance_shape (proj1 account_tails_checked) account_charge_checked Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time Core).
- exact(registered_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room
input ctxt s0 k _ Qz1d87.hash_tail bal_charge false h z r lower root stack tail l _ aa ak
D op_extcodehash_shape (proj2 account_tails_checked) account_charge_checked Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time Core).
- refine(registered_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room
input ctxt s0 k _ size_tail size_charge true h z r lower root stack tail l _ aa ak
D op_extcodesize_shape (proj1 size_checks) (proj2 size_checks) Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time _).
intros en t v a b Site.
refine(ready_external_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early _ Room Sub).
exists out;exact(conj Init(Qz1e3.reached_trans _ _ _ _ _ _ In Site)).
Qed.
End Account.
End Qz3540.

Module Qz3541.
Import Qz3529.
Import Qz352a.
Import Qz352b Qz490.
Import Qz352c Qz2eec Qz1c59 Qz20d3.
Import Qz352d.
Import Qz30e2 Qz3530 Qz3300.
Import Qz2ef2 Qz3531 Qz304b Qz2448 Qz81c.
Import Qz3538 Qzfc5.
Import Qz1518 Qze13.
Import Qz483.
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
Import HostMemory.
Import Qz18b7 Qz20af Qz20b0 Qzd77 Qzb Qz190f Qz14fd Qz13e3 Qz1b30 Qz200 Qz206 Qz207 Qz36a Qzd9f Qz1923 Qz70 Qz2c4 Qz13b8 Qz2ec8 Qz1928 Qz1c4a Qzf0e Qz1d0 Qza0 Qza1 Qz33f3 Qz2b8d Qz33eb Qz2ea6 Qz3217 Qz2ea5 Qz2ec5 Qz18bb Qz18c0 Qzf Qz819 Qza12 Qz15 Qz352 Qz1a0 Qz18b3 Qz9b.
Import Qz1bc3 Qza01.
Import Qz3043 BBCopy Qzfc5.
Import Qz33f6 Qz3300 Qz30e2.
Import Qz3401 Qz2e9a Qz2448 Qz304b Qz3050 Qz3052 Qzd80 Qzf20 Qzd6c Qz307e Qz31d2 Qz26.
Import Qz3402 Qz47d Qz47c Qz474 Qz2ef Qz1e.
Import Qz136 Qz33c8 Qz3020.
Import Qz353f Qz3540 Qz3206 Qz1d87 Qz1847 Qz45e Qzf38.
Import Qz3302.
Import Qz353c Qz353e Qz7cd Qz45f Qz7ca.
Import Qzd7d Qz1e3.
Import Qz3539 Qz338d Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2e78 Qz1bc3 Qz1bc4 Qz353a Qz353b Qz3539 Qz1716 Qz31d2 Qz15 Qz136 Qza01 Qzd6c Qza0 Qz12dc.
Import SourceSemantics.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem history_balance_handler input ctxt s0 k head lower stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start driver head ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->input_nibble_order start pl ->
w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->creation_journal_bounds bs tx log bo arr floor ->
bytes=w2n stop-w2n packet ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
receipt_root_query head msg owns ->
history_after_log bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start (out & Init & In) U P Nib Sp Pl Bounds Size Room Base Query a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne Outside wide Why Incl.
assert(Kind:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/(w2n op=244 \/w2n op=250) \/w2n op=255 \/w2n op=85 \/w2n op=84 \/w2n op=71 \/w2n op=49 \/w2n op=63 \/w2n op=59 \/w2n op=60).
{ clear -Writer Ne Outside.
cbn[packet_writers log_bytes List.In]in Writer,Outside.
repeat destruct Writer as[W|Writer];try contradiction;rewrite <-W in *;try contradiction;tauto. }
destruct Origin as(pre & Prefix & On & Cut & Eq & History & Heads & Storage & Copy & Limit & sel & ReadSel & Clear & Pick).
destruct Heads as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & Jcap).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.

pose proof Bounds as(BL & LB & BA & AT & AF).
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & SizeM & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain _ _ _ D)).
pose proof(dispatch_key_gap input ctxt s0 k a bs tx log D M
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Bs Ts Jname Fit)as Gap.
assert(Order:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
assert(Small:scratchStart<=w2n rec).
{ destruct(proj2 Live)as(p0 & r0 & _ & Low & _ & _ & Cr & _).
rewrite (proj1(proj2(proj1 Entry))) in Cr;now injection Cr as <-. }

assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Fresh].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Fresh)). }
destruct Kind as[Paid|Kind].
{ assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
pose proof(registered_creation_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Fetch E Xa Fr Space (proj2 Links) U P
BufA (readable_target_frame bs tx msg fence first pre a ev Eq Target) Paid Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At))) Nib Sp Pl
)as Handler.
unfold payment_handler;rewrite Size.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_create")=function_body(opcode_decl 240))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_create2")=function_body(opcode_decl 245))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[Paid|Kind].
{ assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
pose proof(registered_paid_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Fetch E Xa Fr Space (proj2 Links) U P
BufA (readable_target_frame bs tx msg fence first pre a ev Eq Target) Paid Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At))) Nib Sp Pl
)as Handler.
unfold payment_handler;rewrite Size.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_call")=function_body(opcode_decl 241))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_callcode")=function_body(opcode_decl 242))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[Quiet|Kind].
{ assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
pose proof(registered_quiet_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Fetch E Xa Fr Space (proj2 Links) U P
BufA Quiet Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At))) Nib Sp Pl
)as Handler.
unfold payment_handler;rewrite Size.
destruct Quiet as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_delegatecall")=function_body(opcode_decl 244))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_staticcall")=function_body(opcode_decl 250))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[IsDestruct|Kind].
{ assert(Fetch255:eval a frame_opcode_fetch=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
unfold payment_handler;rewrite IsDestruct;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter Site Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_selfdestruct")=function_body guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg.
destruct(registered_destruct_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Fetch255 E Xa Fr Space (proj2 Links) U P
(proj2(proj1 Live)) (readable_target_frame bs tx msg fence first pre a ev Eq Target) Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At))) Nib Sp Pl
call z res Site eq_refl Run Good Reg)as(Rz & Stack).
rewrite <-Size in Rz.
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space Stack)))]. }
destruct Kind as[IsStore|[IsSload|[Self|Kind]]].
{ assert(Fetch85:eval a frame_opcode_fetch=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
unfold payment_handler;rewrite IsStore;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter Site Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_sstore")=function_body guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg.
destruct(registered_store_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
((ev,rec)::tail) ws dir floor packet stop wide sel D
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Fetch85 E Xa Fr Space (proj2 Links) U P
(proj2(proj1 Live)) (readable_target_frame bs tx msg fence first pre a ev Eq Target) Time Bl Gap End Old
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At))) Nib Sp Pl
call z res Site eq_refl Run Good Reg)as(Rz & Stack).
rewrite <-Size in Rz.
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space Stack)))]. }
{ assert(Fetch84:eval a frame_opcode_fetch=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
unfold payment_handler;rewrite IsSload;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter Site Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_sload")=function_body guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg|-*.
destruct(registered_load_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
ws dir floor packet stop wide sel D
(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At)) Fetch84 E Xa Fr Space (proj2 Links) U P Time BufA Old
(proj2(proj1 Live)) (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Gap Bounds Room (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
call z res Site eq_refl Run Good Reg)as(St & Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )]. }
{ unfold payment_handler;rewrite Self;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter Site Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_selfbalance")=function_body guestFn_op_selfbalance)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg|-*.
assert(O:under_output start (function_body guestFn_op_selfbalance) call).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ In(reached_trans _ _ _ _ _ _ At Site))). }
destruct(registered_selfbalance bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p len R=>Incl p len(Base p len R)) Room input ctxt s0 k lower call z ev rec res
D U P O Nib Sp Pl Bounds ltac:(lia) Entry Fr Space
(lookup_indexes_frame a call _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (proj1 Handles))
(readable_target_frame bs tx msg fence first pre call ev Eq Target) Reg Run Good Tz)as(St & Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1 St))))]. }
assert(Whole:forall f,(ep_bodyof f=function_body guestFn_op_balance \/ep_bodyof f=function_body guestFn_op_extcodehash \/ep_bodyof f=function_body guestFn_op_extcodesize) \/ (ep_bodyof f=function_body guestFn_op_extcodecopy /\w2n op=60) ->
forall ls rt r z,Qz1d0.entry_call (dispatch_entry a(w2w op)) f nil (ep_bodyof f) ls rt ->
let call:=set_locals ls(dec_clock(dispatch_entry a(w2w op))) in
reached frame_dispatch_call a (ep_bodyof f) call ->
evaluate(ep_bodyof f,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
(registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes /\caller_table_links call) /\driver_stack_placed call ->
(registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes /\caller_table_links z) /\driver_stack_placed z).
{ intros f Body ls rt res z Enter call Site Run Good Tz ((Reg & Cl) & _).
assert(Ba:bal_inv a root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak a)
by exact(conj Nest(conj(conj Xa(conj Res(fun _ _=>eq_refl)))(conj(conj(proj1 Entry)(proj2 Links))Handles))).
destruct(bal_inv_frame a a call root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak eq_refl Ba)
as(_ & (Xc & Rc & _) & LF & Ic).
assert(Bc:bal_inv call root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak call)
by exact(conj Nest(conj(conj Xc(conj Rc(fun _ _=>eq_refl)))(conj LF Ic))).
rewrite Size in Reg|-*.
pose proof(covered_same dir _ _ _ pre call Eq Limit)as Read.
assert(O:under_output start (ep_bodyof f) call).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ In(reached_trans _ _ _ _ _ _ At Site))). }
destruct Body as[Body|(Body & Byte)].
- destruct(ready_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide ev rec
input ctxt s0 k lower call root stack tail l aa ak (ep_bodyof f) z res D U P Nib Sp Pl Bounds Order ltac:(lia) O Room
(fun x len R=>Incl x len(Base x len R)) Body Bc Run Good Tz
(conj(conj Reg(conj Cl(covered_incl call dir _ _ _ wide Incl Read)))(proj1(proj1 Xc))))as((Rz & Cz & _) & St).
split;[exact(conj Rz Cz)|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(BufC:placed_frame_buffer call ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
assert(CopyC:copy_ready call)by(exact(Copy(or_introl Byte))).
destruct(ready_copy_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide ev rec
input ctxt s0 k lower call root stack tail l aa ak (ep_bodyof f) z res D U P Nib Sp Pl Bounds Order ltac:(lia) O Room
(fun x len R=>Incl x len(Base x len R)) Body CopyC BufC Bc Run Good Tz
(conj(conj Reg(conj Cl(covered_incl call dir _ _ _ wide Incl Read)))(proj1(proj1 Xc))))as((Rz & Cz & _) & St).
split;[exact(conj Rz Cz)|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
unfold payment_handler;destruct Kind as[Byte|[Byte|[Byte|Byte]]];rewrite Byte;cbn[writer_callee];cbv zeta.
- apply(Whole(strlit "op_balance"));left;left;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodehash"));left;right;left;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodesize"));left;right;right;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodecopy"));right;split;[vm_compute;reflexivity|exact Byte].
Qed.
End Driver.

Lemma extend_root_query {F}(head:state 64 F)msg (small large:word 64->N->Prop):
receipt_root_query head msg small ->(forall b len,small b len ->large b len) ->
receipt_root_query head msg large.
Proof.
intros Root Ext key K;destruct(Root key K)as(Fit & Query).
split;[exact Fit|intros a W].
destruct(Query a W)as(p & len & R & C);exists p,len;exact(conj(Ext p len R)C).
Qed.
End Qz3541.

Module Qz3542.
Import Qz2ba9.
Import Qz2b92 Qz1607.
Import Qz33c7 Qz1aa5 Qz834 Qz1bd Qz1ef8 Qz145a Qz819.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The lower bound is an assertion about just one directory at system
   entry. Transport it back through the protected outer row to cover any
   compatible earlier witness, including a different choice of peers. *)
Lemma directory_floor_prior (sys:S) bs tx arr low:
directory_floor sys bs low ->
prior_targets_via sys bs tx arr (fun q=>forall c len,instance_segments q c len ->w2n low<=w2n c).
Proof.
intros(bw & Name & Term) z h0 previous prior oldTx oldOwn Top Limit Inners Slot Dom Byte Keep q I Width Ready Hit Clear c len Seg.
destruct Top as(_ & _ & _ & _ & _ & Rows & _ & Good & _).
destruct(source_forall2_left _ _ _ Rows (Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br & Ib & (_ & Field) & _).
change(gas_cell z bs 32=panSem.Word(table_address br))in Field.
rewrite Slot,Field in Name;injection Name as <-.
pose proof(Keep br(in_or_app _ _ _(or_introl Ib))(Good br Ib))as Same.
assert(Live:instance_ready sys h0 br).
{ destruct(Good br Ib)as(Base & Key & Stride & Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(table_contents_frame z sys h0 h0 _ _ _ (table_lanes br) _ Contents
(N.le_refl _) Key eq_refl Dom Byte Same). }
destruct(owned_terminal_segment_frame sys z h0 br _ _ Live Term (eq_sym Dom)
(fun b n a Sg InCell=>eq_sym(Same b n a Sg InCell)))
as(ns & nx & (_ & Nodes) & (_ & Next) & Values).
destruct Hit as(tab & ns0 & nx0 & i & Row & (_ & Nodes0) & (_ & Next0) & It & Leaf & Value).
rewrite Field in Row;injection Row as <-.
rewrite Nodes in Nodes0;injection Nodes0 as <-.
rewrite Next in Next0;injection Next0 as <-.
exact(N.le_trans _ _ _ (Values i _ It Leaf Value)
(reusable_segment_above_address z h0 q c len (fresh_instance_is_reusable z h0 q Ready) Seg)).
Qed.
End Qz3542.

Module Qz3543.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The caller only needs to attach the new builder to an earlier
   registry below a directory bound. Index and key-buffer ordering
   are supplied independently by the beacon archive. *)
End Qz3543.

Module Qz3544.
Import Qz1a0.
Import Base Classical.
Import words.
Import panSem.
Import HostMemory.
Import Qz33a5 Qz3177 Qz1ef8 Qz145a Qza12 Qz12c Qz1bd Qz2b8e Qz2bc2 Qz3350 Qz166b Qz96.
Open Scope N_scope.

(* The frontier is chosen by the actual previous merge. Every target
   selected later in the history call shares that one frontier. *)
Lemma select_prior_boundary (s sys:state 64 HostMemory.HostMemory)bs hp tx:
prior_boundary s sys bs hp ->heap_ptr_at sys tx ->w2n hp<=w2n tx ->
exists bound,history_read_seed sys (bounded_reads (heap_reads bound)) /\
forall q,block_target s bs (table_address q) ->instance_ready s hp q ->
forall c len,instance_segments q c len ->w2n bound<=w2n c.
Proof.
intros(bound & dir & (_ & bw & Slot & ns & nx & (_ & Nodes) & (_ & Next) & Values) & Low & Reads) H Le.
exists bound;split.
- refine(prior_reads_seed sys dir bound Reads _).
intros p P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;lia.
- intros q (tab & ns0 & nx0 & i & Row & (_ & Nodes0) & (_ & Next0) & It & Leaf & Value) Ready c len Seg.
rewrite Slot in Row;injection Row as <-.
rewrite Nodes in Nodes0;injection Nodes0 as <-.
rewrite Next in Next0;injection Next0 as <-.
exact(N.le_trans _ _ _ (Values i _ It Leaf Value)
(reusable_segment_above_address s hp q c len (fresh_instance_is_reusable s hp q Ready) Seg)).
Qed.
End Qz3544.

Module Qz3545.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import HostMemory.
Import Qzd80 Qz1a70 Qzd77 Qzd7d Qz26c2 Qz26c5 Qz26c9 Qz1574 Qza0 Qz19cd Qz1509 Qz18d2 Qzf20 Qza12.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Freeze one old inner segment for the account scan. Publication changes
   the packet, but the live table group already reserves the entire packet
   and every old segment at the final driver head. *)
Theorem prior_builder_tables (x tailfin before b:S) bs pl rows n bo arr tx log buf msg fence first packet stop (extra:word 64->N->Prop) c len:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
runtime_tables_owning x bs tx msg fence first(fun p k=>owns p k \/extra p k) ->
preserves_reservations x tailfin bs tx msg fence first ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
state_frame b=state_frame before ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
extra c len ->
runtime_tables_owning b bs tx msg fence first(fun p k=>owns p k \/(p=c /\k=len)).
Proof.
intros owns Live Pass Db Bb Keep Keys Frame Room Size Seg.
set(ext:=fun p k=>owns p k \/extra p k).
pose proof(Pass ext Live)as T.
pose proof T as(h & os & fs & ws & H & A & Max & BL & TL & MF & _).
assert(Own:ext packet (w2n stop-w2n packet))by(left;right;auto).
pose proof(publish_runtime_tables tailfin before bs tx msg fence first ext packet _ T Own
ltac:(lia) ltac:(lia) ltac:(lia) Room ltac:(pose proof(w2n_lt stop);lia)
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto))
(Keys (strlit "ts") ltac:(cbn;tauto)) Db Bb Keep)as Pub.
refine(runtime_table_restriction b bs tx msg fence first ext _ _
(preserve_reservations_frame before b bs tx msg fence first Frame ext Pub)).
intros p k [O|[-> ->]];[now left|now right].
Qed.
End Qz3545.

Module Qz3546.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Qz33a5 Qz317a Qz3169 Qz19c8 Qz19c5 Qza01 Qz1839 Qzc42 Qz819 Qza12 Qz12c Qz96 Qz166b.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A relocated read mark is above tx. Older segments can be recovered
   from the exact previous merge, including its reservation for arr. *)
End Qz3546.

Module Qz3547.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz9a8 Qz1564 Qzd Qz1ef8 Qzb Qz1e Qz174d Qz1578 Qz317b Qz3169 Qzf Qz2a34 Qza12 Qza01 Qz166b Qz1a0 Qz118b Qz145a.
Import Qzd8c Qz19b9 Qz18ca Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition prior_reservation (sys:S) bs tx arr (owns:word 64->N->Prop) b len :=
owns b len \/exists q,target_clear sys bs tx arr q /\instance_segments q b len.

Theorem reserve_prior_targets (sys head:S) bs tx arr msg fence first owns:
88<=w2n bs ->account_snapshot sys head bs tx ->caller_table_links head ->
message_warm_order head msg ->message_tables_owning head bs tx msg fence first owns ->
message_tables_owning head bs tx msg fence first (prior_reservation sys bs tx arr owns).
Proof.
intros Low Snap Links (Aa & Ak)
(hp & old & fresh & warm & Ptr & Al & Max & BT & TF & FM & MF & FH & B & T & Bl & Tr & W & Group & ND & Bounds).
pose proof(proj1(Links bs tx B T))as Floor.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R & Away);split;[exact R|].
intros b len c k [Owner|(q & Clear & Seg)] Piece;[exact(Away b len c k Owner Piece)|].
pose proof(proj1 Clear b len Seg)as(_ & _ & End).
pose proof(reusable_segment_above_address head hp r c k
(fresh_instance_is_reusable head hp r R) Piece)as Above.
apply in_app_or in I as[Peer|Hot].
+ apply in_app_or in Peer as[J|J].
* assert(Ready:forall z,List.In z old ->instance_ready head hp z).
{ intros z Z;exact(proj1(proj1 Group z(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Z)))))). }
destruct(proj2(proj2(proj2 Clear)) head Snap hp old Bl Ready r J c k b len Piece Seg)as[A|A];[now right|now left].
* destruct(forall2_in_right _ _ _ _ Tr J)as(spec & Member & (_ & Slot) & _).
pose proof(Floor spec (table_address r) Member Slot);left;lia.
+ pose proof(warm_header_after_message head msg warm W Aa Ak r Hot);left;lia.
- intros b len [Owner|(q & Clear & Seg)];[exact(Bounds b len Owner)|].
destruct(proj1 Clear b len Seg)as(L & Size & End);lia.
Qed.
End Qz3547.

Module Qz3548.
Import Qz316a.
Import Qzd8d.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qz84d Qz12c Qz2ab8 Qzc45 Qz315f Qz2bbe Qz1a25 Qzf Qz2a34 Qza12 Qz268d Qz848 Qz145a.
Import Qz315e Qz3169 Qz3353 Qz166b Qz96 Qza0c Qzf20 Qz819 Qzd81 Qzf0f Qz1a0 Qzc42.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Publication writes only the reserved output. Its runtime group
   separates that interval from all of the block rows. *)
Lemma publication_account_snapshot t before bs pl rows n bo arr tx log buf msg fence first packet stop:
history_source_publication t before bs pl rows n bo arr tx log buf msg fence first packet stop ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
account_snapshot t before bs tx.
Proof.
intros((h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & _ & _ & (Gr & _) & _) &
Dom & Byte & Write & _) Low Size.
pose proof(w2n_lt stop).
assert(Slots:forall i,i<=72 ->gas_cell before bs i=gas_cell t bs i).
{ intros i Bound;unfold gas_cell;apply Write.
intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Keep:forall q,List.In q os ->reusable_instance_ready t h q /\owns_kept(instance_segments q)t before).
{ intros q I.
destruct(Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(R & Apart).
split;[exact R|];intros b k a Seg Cell.
pose proof(Apart packet (w2n stop-w2n packet) b k (or_intror(conj eq_refl eq_refl))Seg)as Away.
apply Write;intros i Bound Eq;subst a.
unfold contained_word in Cell;unfold segment_apart in Away;rewrite frame_slot_offset in Cell by lia;lia. }
exact(kept_account_snapshot t before bs tx h os Dom Byte Bl Slots Keep).
Qed.
End Qz3548.

Module Qz3549.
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
Import SourceSemantics Parameters.
Import panLang.
Import Qz80b Qz12c Qzd9f Qz2df Qz81c Qz3051 Qz3050 Qz3052 Qz2db5 Qz782 Qzf Qz819 Qz352.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma history_target_seed {F}(s:state 64 F) bs msg (owns:word 64->N->Prop):
(forall ev,active_child s ev ->gas_cell s ev 112=Word msg) ->
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell s msg 32=Word ptr) ->
w2n msg+40<=scratchStart ->
owns (n2w 88:word 64)(w2n bs+80-88) ->
receipt_root_query s msg owns /\
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) /\
balance_target_owned owns s.
Proof.
intros Ptr (key & Low & High & Name) Fit Area.
assert(Query:owned_query 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a (j & J & ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold contained_word;rewrite(query_cell_address key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intros(e & r & E & R & Tag) ev rec tail (X & Y & Ch).
rewrite E in X;injection X as <-;rewrite R in Y;injection Y as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root (initial_frames s) e r Tag))as Eq.
injection Eq as ->.
apply target_frames_cons;split.
+ left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+ intros [|i pre] p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
End Qz3549.

Module Qz354a.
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
Import SourceSemantics Parameters.
Import panLang.
Import Qzcf0 Qz143c Qz13fa Qzd Qz257 Qzcef Qz13fc Qzd73 Qzcfa Qz7ca Qz1dd Qz1d0 Qza0 Qz10f8 Qzf Qz15 Qz1f70 Qz114a.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Example directory_checks:
keeps_key(strlit "bal_accounts") after_builder_name first_system_site=true /\
keeps_key builder_key after_builder_name first_system_site=true /\
keeps_key(strlit "bal_accounts") after_builder_name body=true /\
keeps_key(builder_index_name true) after_builder_name first_system_site=true /\
forallb(Qz257.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Lemma history_directory_order input ctxt s0 k beacon u sys args lower p head dir buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site beacon ->
reached first_system_site beacon history_call_site u ->system_call_entry args u sys ->
reached Qz15.entry_call start body sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached body sys p head ->
FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->w2n dir<=w2n buf /\
(forall ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord ix) ->
w2n dir+176<=w2n ix /\w2n ix+88<=w2n buf).
Proof.
intros D start Beacon Hist Ent Root Cut U P Path Name Buf.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Root Cut U P)
as(b & first & hdr & bo & arr & pl & rows & n & bs & Visit & Site & Frame & _ & _ & _ & _ & _ & _ &
tab & key & hp & _ & _ & _ & _ & Key & Init).
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(next & Tab & T & _ & stor & _ & Nxt & _ & last & Stor & Len & _ & High).
assert(b=beacon)by exact(unique_beacon_call_state start b beacon C Visit Beacon);subst b.
change(FLOOKUP(globals(state_frame first))(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals(state_frame first))builder_key=Some(ValWord key))in Key.
change(FLOOKUP(globals(state_frame first))(builder_index_name true)=Some(ValWord stor))in Stor.
rewrite Frame in Tab,Key,Stor.
destruct directory_checks as(A & B & S & K & Closed).
rewrite(proj2(reached_keeps_key _ _ (proj1 accounts_key_preserved) _ _ _ _ (path_code _ _ C _ _ Root) S Path))in Name.
destruct Ent as(vs & fn & ls & rt & _ & _ & ->).
change(FLOOKUP(globals u)(strlit "bal_accounts")=Some(ValWord dir))in Name.
change(FLOOKUP(globals u)builder_key=Some(ValWord buf))in Buf.
pose proof(path_code _ _ C _ _ Beacon)as CB.
rewrite(proj2(reached_keeps_key _ _ (proj1 accounts_key_preserved) _ _ _ _ CB A Hist))in Name.
rewrite(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ CB B Hist))in Buf.
change(FLOOKUP(globals beacon)(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals beacon)builder_key=Some(ValWord key))in Key.
rewrite Name in Tab;injection Tab as <-;rewrite Buf in Key;injection Key as <-.
split;[lia|intros ix Ix].
change(FLOOKUP(globals u)(builder_index_name true)=Some(ValWord ix))in Ix.
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ CB K Hist))in Ix.
change(FLOOKUP(globals beacon)(builder_index_name true)=Some(ValWord stor))in Stor.
rewrite Ix in Stor;injection Stor as <-;lia.
Qed.
End Qz354a.

Module Qz354b.
Import Qz3186 Qz317b Qz166b.
Import Qz3169 Qz315f Qz315e Qzd8d Qza12 Qz1a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz18b7 Qz3075 Qzcf0 Qz2be Qzd77 Qz12c Qzd Qzb Qz150d Qz45f Qzd7d Qz96 Qz956 Qz26 Qzcfa Qz315d Qz63c Qzed1 Qz1e Qz2c4 Qzed0 Qz2ef Qz7ca Qz79a Qz158a Qz1dd Qz2659 Qz1d0 Qza14 Qz15c8 Qza0 Qza1 Qz10f8 Qz3309 Qz330a Qz34c Qz1e3 Qzf Qz876 Qz15 Qz1f70 Qz15ab Qz158b Qz32ed Qz209 Qz1159 Qz18b3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Lemma unchanged_account_snapshot {F}(x y:state 64 F)bs tx:
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->account_snapshot x y bs tx.
Proof.
intros Mem D B;split.
- intros spec I z h br R Name Keep;split;[unfold gas_cell in *;now rewrite Mem|].
intros b len a Seg Cell;rewrite Mem;exact(Keep b len a Seg Cell).
- intros X Prev hp r (Base & Width & Wide & Live) Slot b len Seg Early.
refine(Prev hp r (conj Base(conj Width(conj Wide _))) _ b len Seg Early).
+ refine(reusable_contents_frame y x hp hp _ _ _ (table_lanes r) _ Live (N.le_refl _) Width eq_refl (eq_sym D)(eq_sym B) _).
intros;now rewrite Mem.
+ unfold gas_cell in *;now rewrite Mem in Slot.
Qed.
End Qz354b.

Module Qz354c.
Import Qz19b9.
Import Qz316f Qz819.
Import Qzf20 Qz31d3 Qz3169.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd7f Qzd80 Qz2be Qze8c Qzd77 Qz12c Qzedc Qzd Qzb Qz150d Qzd7d Qz45e Qzd9f Qz1bd Qz2c4 Qze13 Qzdde Qz348 Qz7ca Qz15c6 Qz158a Qz2659 Qz1d0 Qz15c8 Qza0 Qzd8c Qz34c Qz1e3 Qzf Qz15 Qz1583 Qz7b0 Qz32ed Qz1159 Qz1567.
Import Qz32ef Qz32f2 Qz30f0 Qza01 Qz2ddd Qza14 Qz32f4 Qz15cb Qz15ca Qzda3 Qz2c1 Qza12 Qz787 Qz1e33 Qz14ff Qz312 Qz1d1 Qz7af.
Import Qz32f9 Qz315a Qz3158 Qz3307 Qz18bb Qz2aca Qz1928 Qz1a0 Qz1dd.
Import Qzee5 Qz3073 Qzecc Qz209 Qz63c Qz18b3 Qz10f8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation builder:=Qzd77.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qzf1f Qz769 Qz96 Qz3308 Qz15c2 Qzeb1 Qz15c3 Qz2ac6 Qzf0e Qz21f5 Qz175f Qz21f9 Qz377 Qz1237 Qz26 Qz2ef Qz1e Qz352.

Theorem history_driver_tables input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
entry_cache start sys bs arr ->w2n bs+80<=w2n(block_key_address bs) ->w2n sponge_frontier<=w2n bs ->
system_launch_operand sys ->
exists after launch launched child head before mark packet tx log buf dir floor msg fence first stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\has_word after(strlit "msg")msg /\
reached process_child_tail after process_launch_tail launch /\
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) /\active_child launch child /\quiet_system_message launch child /\
active_message_tables launch bs pl rows n bo arr tx log(builder buf)msg fence first /\
reached process_launch_tail launch driver head /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_call,before)=(None,mark) /\
system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
message_tables_owning head bs tx msg fence first owns /\
withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
(message_warm_order head msg /\registered_heap head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)) /\
driver_stack_placed head /\(forall ev,active_child head ev ->cell_nat head ev 16=0) /\
(forall ev,active_child head ev ->gas_cell head ev 112=Word msg) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell head msg 32=Word ptr) /\
(forall ev,active_child head ev ->child_message_links head ev msg) /\
(exists ready,reached process_child_tail after prepared ready /\account_snapshot ready head bs tx /\prior_segment_frame ready head tx /\(caller_table_links ready ->caller_table_links head)).
Proof.
intros D start Out Sys U P Time Run Prior Cell Cache Lo Sponge Miss.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
destruct(history_prepared_credit input ctxt s0 k sys fin lower bs pl rows n bo arr cell rv D Root U P Time Run Prior Cache Lo Sponge)
as(ready & child & rec & fee & Scope & (t & Call) & Fr & Gap & (Ev & Cur & _) & _).
pose proof(reached_return_time _ _ _ _ Scope)as Bound;rewrite Run,Call in Bound;cbn[snd]in Bound.
assert(Cut:lower<=clock t)by lia.
destruct(history_prepared_tables input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t D Out Sys U P Time Run Prior Cell Scope Call)
as(after & before & last & packet & tx & log & buf & dir & floor & msg & fence & first & stop &
J & At & Msg & To & Seen & Output & Both & Geo & Room & Ext & G & Bnd & Zero & Link & Recipient & Links).
rewrite system_incorporate_shape in Both.
destruct(returning_sequence system_incorporate_call system_mark_dec _ _ _ eq_refl Both)as(mark & Inc & Mark).
destruct(system_prepared_driver_launch input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child
D Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut)
as(_ & _ & _ & _ & _ & _ & _ & _ & actual & Pa & Q).
destruct(raised_transaction_cut _ _ _ U P)as(Un & Pn).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in *.
destruct(prepared_owned_catalog_driver input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn (reached_trans _ _ _ _ _ _ Root Scope) Cut Ev (fun b len Own=>or_introl Own) G Bnd Call)
as(u & uend & head & done_ & v & Visit & Pu & Names & Tc & Eval & EndFrame & Site & DR & Ac & Gu & W).
assert(actual=u)by exact(caller_path_deterministic _ _ actual u _ _ Pa Pu);subst actual.
exists after,u,uend,child,head,before,mark,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
do 3(split;[assumption|]).
split;[exact(reached_trans _ _ _ _ _ _ To Visit)|].
do 3(split;[assumption|]).
split;[exact(narrow_message_tables u bs tx msg fence first owns _ (fun b len Own=>or_introl Own) Gu)|].
do 7(split;[assumption|]).
destruct(W Q)as(Tables & Catalog).
split;[exact Tables|split;[exact Catalog|]].
assert(V:reached body sys process_launch_tail u)by exact(reached_trans _ _ _ _ _ _ Scope Visit).
split.
- pose proof Catalog as(_ & _ & _ & _ & (_ & Account & _) & _).
pose proof Gu as(h & os & fs & ws & Ptr & _ & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
assert(Cap:forall hp,heap_ptr_at u hp ->w2n hp<=scratchStart).
{ intros hp H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exact Hi. }
destruct(history_head_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after u uend head child tx log dir
_ (unrestricted_seed sys bo arr pl rows n bs cell Prior) D Out Sys U P Time Run Prior Cell At J
(reached_trans _ _ _ _ _ _ To Visit) Eval Ac Q Ts Site Cap Account)as(Reads & Warm).
split;[exact(Warm msg Msg)|].
exact(history_register_entry head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet
(w2n stop-w2n packet) Tables Catalog (or_intror(conj eq_refl eq_refl)) Room
(history_zone_start head dir _ tx Reads)(Warm msg Msg)).
- pose proof(evaluate_clock _ _ _ _ Call)as Earlier.
destruct(launch_buffer_at_quiet_driver input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell ready u u uend child head
D U P Out Sys Root Time Run Prior Cell Scope ltac:(lia) Pu eq_refl V Tc Ac Q Eval Site)
as(_ & Stack & _).
split;[exact Stack|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root V)as Launch.
pose proof(reached_trans _ _ _ _ _ _ Root Scope)as Ready.
pose proof(path_code _ _ (proj1 M) _ _ Ready)as Cr.
pose proof(actual_system_prepared_stack input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child
D Out Sys U P Time Run Prior Cell Scope Ev)as Placed.
pose proof(installed_frame_words input ctxt s0 k _ _ ready(strlit "evm_empty") D Ready ltac:(cbn;auto))as Empty.
assert(St:startup_stack ready child rec)by exact(conj Ev(conj Cur(conj Empty Placed))).
pose proof(snapshot_stack ready u child rec Cr Fr Gap St Pu)as Su.
pose proof(snapshot_height ready u child rec Cr Fr Gap Cur Pu)as Z.
destruct(launch_driver_older_words input ctxt s0 k lower u uend child D Un Pn Launch Tc Ac Eval)
as(en & mid & r & h & final & ret & En & EnFrame & Body & H & HFrame & _ & _ & Older).
assert(h=head)by exact(unique_system_driver sys h head (path_code _ _ (proj1 M) _ _ Root)
(reached_trans _ _ _ _ _ _ V H)(reached_trans _ _ _ _ _ _ V Site));subst h.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Launch) En)as Me.
assert(Se:startup_stack en child rec)by(change(startup_stack(state_frame en)child rec);now rewrite EnFrame).
assert(Qe:quiet_system_message en child)by(change(quiet_system_message(state_frame en)child);now rewrite EnFrame).
assert(A:active_child head child).
{ change(active_child(state_frame head)child);rewrite HFrame;exact(proj1(quiet_start_stack en mid child rec r Me Fr Gap Se Qe Body)). }
assert(Unique:forall ev,active_child head ev ->ev=child).
{ intros ev Act;unfold active_child in Act,A;rewrite A in Act;now injection Act. }
assert(HighWord:forall i,i=112 \/i=168 \/i=176 ->gas_cell head child i=gas_cell ready child i).
{ intros i Slot.
change(gas_cell(state_frame head)child i=gas_cell ready child i);rewrite HFrame.
change(gas_cell mid child i=gas_cell ready child i);rewrite(quiet_start_pointer i Slot en mid child rec r Me Fr Gap Se Qe Body).
change(gas_cell(state_frame en)child i=gas_cell ready child i);rewrite EnFrame.
exact(snapshot_pointer i Slot ready u child rec Cr Fr Gap Cur Pu). }
assert(LowWord:forall i,i<=168 ->gas_cell head msg i=gas_cell ready msg i).
{ intros i I.
destruct(snapshot_older_words input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia) Pu)as(_ & Old).
pose proof Gu as(hp & os & fs & ws & _ & _ & Cap & _ & _ & _ & Size & Top & _).
change(w2n hp<=scratchStart)in Cap.
assert(B:w2n(msg+n2w i)%w<scratchStart).
{ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold gas_cell;rewrite(Older Q _ B);exact(Old _ B). }
split;[|split;[|split;[|split]]].
2:{ intros ev Act;rewrite(Unique ev Act),(HighWord 112 (or_introl eq_refl));exact Link. }
2:{ destruct Recipient as(ptr & Low & High & Field).
exists ptr;split;[exact Low|split;[exact High|]].
rewrite LowWord by lia;exact Field. }
2:{ intros ev Act;rewrite(Unique ev Act).
unfold gas_cell in HighWord,LowWord;unfold child_message_links,load_table.
rewrite !HighWord by lia;rewrite !LowWord by lia;exact Links. }
2:{ exists ready;split;[exact To|].
pose proof G as(hp & os & fs & ws & Ptr & _ & Cap & _).
change(w2n hp<=scratchStart)in Cap.
destruct Se as(Act & Cont & Em & Place).
destruct(quiet_start_keys en mid child rec r (cons (strlit "heap_ptr") nil)
ltac:(vm_compute;reflexivity) Me Em Act Cont Fr Gap Qe Body)as(Keys & _).
assert(Ph:heap_ptr_at head hp).
{ change(heap_ptr_at(state_frame head)hp);rewrite HFrame.
change(heap_ptr_at mid hp);unfold heap_ptr_at;rewrite Keys by(cbn;auto).
change(heap_ptr_at(state_frame en)hp);rewrite EnFrame.
change(heap_ptr_at u hp);unfold heap_ptr_at;now rewrite Names. }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as R.
pose proof(message_group_block_rows ready bs pl rows n bo arr tx log (builder buf) msg fence first owns (fun b len Own=>or_introl Own) G)as Gr.
pose proof(message_group_block_rows head bs pl rows n bo arr tx log (builder buf) msg fence first owns (fun b len Own=>or_introl Own) Tables)as Gh.
split.
{ refine(interval_accounts ready head bs pl rows n bo arr tx log (builder buf) msg fence first owns (seed_owned_runtime_tables ready bs tx msg fence first owns G)
(fun b len Own=>or_introl Own) (reached_domain _ _ _ _ R)(Qz63c.reached_byte_order _ _ _ _ R) _).
intros a L EndAddr _ _.
destruct(snapshot_older_words input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia) Pu)as(_ & Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
split.
{ intros b0 len x Low Size Fit Inside.
pose proof G as(h0 & _ & _ & _ & _ & _ & Limit & _ & TxRoom & FenceRoom & MsgRoom & HEnd & _).
change(w2n h0<=scratchStart)in Limit.
destruct(snapshot_older_words input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia) Pu)as(_ & Old).
unfold contained_word in Inside;rewrite(Older Q x ltac:(lia));apply Old;lia. }
refine(older_caller_links ready head bs pl rows n bo arr tx log (builder buf) Gr Gh hp hp Ptr Ph (N.le_refl _)
(reached_domain _ _ _ _ R)(Qz63c.reached_byte_order _ _ _ _ R) _).
intros h a H0 L K;unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(snapshot_older_words input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia) Pu)as(_ & Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
intros ev Act;rewrite(Unique ev Act).
unfold cell_nat;change(gas_cell head child 16)with(gas_cell(state_frame head)child 16);rewrite HFrame.
change(gas_cell(state_frame mid)child 16)with(gas_cell mid child 16);rewrite(quiet_start_height en mid child rec r Me Fr Gap Se Qe Body).
change(gas_cell en child 16)with(gas_cell(state_frame en)child 16);rewrite EnFrame.
change(gas_cell(state_frame u)child 16)with(gas_cell u child 16);rewrite Z,Zero;reflexivity.
Qed.
End Qz354c.

Module Qz354d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz14d4 Qz1cd5 Qz2be Qz143c Qz13fa Qzd Qz257 Qz150d Qz1565 Qz172e Qz45e Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30f0 Qz2b8e Qz3157 Qz312 Qz34c Qz1e3 Qzf Qz15 Qza01 Qz1583 Qz1a0.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Example tail_ts:keeps_key (strlit "ts") no_fresh_tx process_child_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Example system_accounts:keeps_key (strlit "bal_accounts") after_builder_name body=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

(* The parameter of the directory read predicate is instantiated at the
   initial heap and recovered at the transaction actually used by launch. *)
Lemma history_heap_origin_seed {F}(s:state 64 F)bo arr pl rows n bs cell:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->
history_read_seed s (fun owner _ _=>heap_ptr_at s owner).
Proof.
intros Prior hp dir H Name.
destruct(heap_read_seed s bo arr pl rows n bs cell Prior hp dir H Name)
as(h & ps & rs & zs & D & _ & _ & Lists).
exists h,ps,rs,zs;split;[exact D|].
split;[intros;exact H|split;[intros;exact H|]].
intros ad I k;exact(resident_list_enlarge s (heap_reads hp) (fun _ _=>heap_ptr_at s hp)
ad _ _ (fun _ _ _=>H) (Lists ad I k)).
Qed.

Theorem history_launch_heap input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail after ->reached process_child_tail after process_launch_tail launch ->
FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->
heap_ptr_at sys tx.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail At Ts.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _
(reached_trans _ _ _ _ _ _ Out To))as C.
pose proof(proj1(forallb_forall _ _)miss_layout_keys (strlit "ts") ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ (path_code _ _ C _ _ Tail) tail_ts At))in Ts.
pose proof Prior as(_ & _ & _ & h & dir & _ & _ & _ & _ & _ & (_ & Account & _) & _).
assert(Name:FLOOKUP(globals after)(strlit "bal_accounts")=Some(ValWord dir)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 accounts_key_preserved) _ _ _ _ C system_accounts Tail));exact Account. }
destruct(history_open_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx dir
(fun owner _ _=>heap_ptr_at sys owner)(history_heap_origin_seed sys bo arr pl rows n bs cell Prior)
D Out To U P Cut Run Prior Cell Tail Ts Name)as(hp & ps & rs & zs & (_ & _ & _ & _ & Index & _) & Read & _).
destruct(directory_index_layout after hp dir ps rs Index)
as(ks & ns & ord & pos & cap & Layout & End & Min & Cap & Sep).
apply(Read dir 88);left;exists ks,ns,ord,pos,cap.
exact(conj Layout(conj End(conj Min(conj Cap(conj Sep (or_introl(conj eq_refl eq_refl))))))).
Qed.

Lemma history_entry_live (start sys:state 64 HostMemory.HostMemory)bs arr:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start body sys ->entry_cache start sys bs arr ->
exists ws item,live_cache sys ws item.
Proof.
intros M B Root (hp & ws & item & H & (Low & _) & Cache & _).
assert(Fresh:reached Qz15.entry_call start Qz9ab.fresh_tx_call sys)
by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Qz9ab.fresh_tx_site_heap start sys Qz9ab.fresh_tx_call M B eq_refl Fresh)
as(base & P & _ & Hi & Al).
unfold heap_ptr_at in H;rewrite H in P;injection P as <-.
exists ws,item,hp;refine(conj H(conj Al(conj Hi(conj _ Cache)))).
exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low).
Qed.

(* Take the buffer from the named index in the prior catalog. The
   transaction and floor may come from independent launch witnesses. *)
End Qz354d.

Module Qz354e.
Import Qz3018.
Import Qzb Qzf63 Qz1029.
Import Qz301c Qz3017 Qz301b Qz301d Qz1a98 Qz2207 Qz1c6b.
Import Qzd Qz769 Qz2d0 Qzef0.
Import Qz9b Qz1a0 Qzee9 Qz122f Qz13d3 Qz45f.
Import Qz309f Qz21dd Qz31a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz208a Qz1b29 Qz1c6d Qz21dd Qz28b7 Qz284b Qz293b Qz2867 Qz293d Qz1f71 Qz12c Qz45f Qz13e7 Qz13e2 Qz96 Qz274 Qz206 Qz207 Qz136 Qz1b20 Qz36a Qz26 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz2ef Qz1c5b Qz7ca Qzf0e Qz1d0 Qz2ec3 Qz2ec5 Qz3066 Qz3063 Qz2ec2 Qz1b21 Qz1857 Qz1e3 Qzf Qz15 Qz363 Qz1a0 Qz1b1f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qz307d.
Import Qz3081.
Import Qz3019 Qz1029 Qz477 Qz1ebd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz208a Qz1f71 Qz12c Qz47d Qz13e7 Qz33d Qzf5c Qz202 Qz274 Qz206 Qz207 Qz136 Qz1b20 Qz36a Qzd9f Qz3c6 Qz13d6 Qz483 Qz351 Qzf58 Qz70 Qz2c4 Qz2df Qz1c5b Qz7ca Qzf0e Qz1d0 Qza0 Qz2ec3 Qz2ec5 Qz308a Qz3067 Qz3069 Qz2ec2 Qz1e3 Qzf Qz15 Qz122d Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.


Import Qz1c6e Qz2dc Qz204c Qz788 Qzf0e Qz474 Qz3019 Qz2069 Qz3016 Qz2429 Qz2068 Qz204d Qz2064 Qz475 Qz96 Qz13d6 Qz2df Qzda6 Qz2063 Qz13e3 Qzef0 Qz1c6b Qz352 Qz33d Qzfc5 Qz1e Qz15.
Local Opaque evaluate guest_table.
(* Recover the facts constructed inside clean_bank_watch at the precise
   finish invocation, including the no-exception branch. *)
Lemma timed_history_actual_facts input ctxt s0 k cut head(x y:state 64 HostMemory.HostMemory) j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start (cut+1) ->unpaired_releases_from Qz15.entry_call start(cut+1) ->saved_pair_words Qz15.entry_call start(cut+1) ->
clean_residuals start cut ->
reached Qz15.entry_call start driver head ->Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cleanup_step(dec_clock x)y j ->cut+1<=clock y ->
banked_buffer_head start x ->
exists mid ep en child rec parent prev rv z,
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) /\
evaluate(Qz47d.epilogue_call,mid)=(None,ep) /\
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz33d.finish_body en /\
evaluate(Qz33d.finish_body,en)=(Some(panSem.Return rv),z) /\state_frame y=state_frame z /\
finish_entry_facts en child rec parent prev /\gas_cell en parent 216=panSem.Word(n2w 0) /\
(forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid parent 216=panSem.Word(n2w 0)).
Proof.
intros D start Layout U P Res H Pre On Run Ony Step Low Bx.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
set(lower:=cut+1)in *.
destruct Bx as(child & rec & tail & root & stack & Ex & N & Ch & L & Pk & PB & fp & Fm & Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Loop:reached Qz15.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ H(buffer_prefix_reached head x Pre)).
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
assert(Iter:reached Qz15.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:driver_active y)by(destruct(frame_loop_enter y Ony)as(w' & G' & Pos' & _);exists w';split;assumption).
destruct(continuing_epilogue_trace_timed(dec_clock x)y j(proj1 Mx)Run Act Step)
as(mid & ep & en & AtMid & Frame & Sel & Epi & Route & Edge & Visit & Before & Out).
assert(Ven:reached Qz15.entry_call start Qz33d.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
destruct(timed_entry_transport input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi & Keys).
pose proof Ex as((Act0 & Cur0 & _ & _) & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi1 & SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold active_child in *;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(reached_finish_kind start en rec(proj1 M)Ven CurEn)as(kd & G16 & Nz).
assert(K:gas_cell x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_ & FrH & _).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)
by(apply Hi;rewrite frame_slot_offset by exact Bd;change(w2n heap_limit)with scratchStart;lia).
unfold gas_cell in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold gas_cell in Z;rewrite Z in G16;injection G16 as <-;reflexivity. }
destruct(bank_start_facts x child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent & prev & rest & base & sp & cap & -> & Ord & Ev & Cr & Mr & R8 & G0 & Fc & Fp & Gap & Gp & Sc & PlP & B & S & C & Rm & Lim & Stop & End & PBp & Fpl & Rlo' & Rhi).
pose proof(SO parent rec Cr Mr)as SOx.
assert(RfMake:forall ep en r z,
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz33d.finish_body en ->
reached Qz15.entry_call start Qz33d.finish_body en ->evaluate(Qz33d.finish_body,en)=(r,z) ->lower<=clock z ->rollback_ready en child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(timed_entry_transport input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
pose proof(evaluate_clock _ _ _ _ Run0)as Bound;apply(timed_ready_fin input ctxt s0 k lower en0 child D Layout ltac:(lia) Ven0);[|exact Fc].
unfold active_child;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(RcMake:forall ep en r z,
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz33d.finish_body en ->
reached Qz15.entry_call start Qz33d.finish_body en ->
evaluate(Qz33d.finish_body,en)=(r,z) ->lower<=clock z ->
forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(timed_entry_transport input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(timed_ready_creation input ctxt s0 k lower en0 z0 r0 child D rec Layout Cur0' Rlo ltac:(lia) U P Ven0 Run0 L0);[|exact Fc].
unfold active_child;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(Ord8:scratch_order(w2n(rec+n2w 8)%w)(globals x)).
{ pose proof Ex as((_ & _ & _ & (b9 & sp9 & c9 & fp9 & top9 & _ & _ & _ & _ & _ & _ & _ & T9 & F9 & _ & Fo9 & _)) & (bb9 & cc9 & top8 & _ & _ & T8 & Le8 & _) & _).
rewrite T9 in T8;injection T8 as <-.
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
exists fp9,top9;split;[exact F9|split;[exact T9|rewrite frame_slot_offset by lia;lia]]. }
assert(R216:gas_cell x parent 216=panSem.Word(n2w 0))by exact(proj1 SOx).
assert(CrMake:forall ep en r z,
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz33d.finish_body en ->
reached Qz15.entry_call start Qz33d.finish_body en ->
evaluate(Qz33d.finish_body,en)=(r,z) ->lower<=clock z ->
(forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell en parent 16 /\gas_cell mid parent 232=gas_cell en parent 232 /\gas_cell mid parent 8=gas_cell en parent 8)).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(timed_entry_transport input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(timed_creation_callback input ctxt s0 k lower en0 z0 r0 child parent prev D rec Layout Cur0' Rlo ltac:(lia) U P Ven0 Run0 L0).
- unfold active_child;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
- exact Fc.
- exact Fp.
- lia.
- exact(placed_stack_kept(dec_clock x)en0 parent rec Hi0 Keys0 Fp Rlo Rhi PlP).
- left;unfold gas_cell;rewrite(parent_cell_kept(dec_clock x)en0 parent rec Hi0 Fp Rlo Rhi 216 ltac:(lia));exact R216. }
pose proof(load_cell_word x parent 144)as R144.

assert(Shared:forall r z,evaluate(Qz33d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
finish_entry_facts en child rec parent prev /\finish_push_room en).
{ intros r z FRun Fl Lz.
destruct(CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz)as(Mg & CMg & IC).
exact(
let RC:=RcMake ep en r z Route Edge Ven FRun Lz in
let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in
let RF:=RfMake ep en r z Route Edge Ven FRun Lz in
let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in
let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in
let EF:=timed_finish_entry_from_start input ctxt s0 k lower head x en ep child rec parent prev _ (n2w 0) base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi
Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(room_from_facts en child rec parent prev EF Cr2)). }
destruct Out as[(rv & z & FRun & Fz & Cz)|(exn & z & Raised & _ & Ck)].
- exists mid,ep,en,child,rec,parent,prev,rv,z.
refine(conj Sel(conj Epi(conj Edge(conj FRun(conj Fz(conj(proj1(Shared _ _ FRun Logic.I ltac:(lia)))_)))))).
assert(Zero:gas_cell en parent 216=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite(parent_cell_kept(dec_clock x)en parent rec Hi Fp Rlo Rhi 216 ltac:(lia));exact R216. }
split;[exact Zero|];intros sn last Sn Fs Chd Last.
assert(ActEn:active_child en child)by(unfold active_child;rewrite(Keys(strlit "ev"))by(cbn;tauto);exact Ev).
assert(Child:has_word sn(strlit "child")child)by(unfold has_word;rewrite Chd;exact ActEn).
assert(Addr:w2n(parent+n2w 216)%w=w2n parent+216)by exact(Qz1c6b.frame_offset parent 216 Fp ltac:(lia)).
pose proof(f_equal (@memory _ _) Fs)as Mem;change(memory sn=memory en)in Mem.
destruct(classic(has_word sn(strlit "kind")(n2w 2)))as[Create|Other].
+ assert(Llast:lower<=clock last)by(pose proof(lreach_tail_clock _ _ _ _ Sn _ _ _ _ FRun Last);lia).
destruct(creation_kept_from_heads input ctxt s0 k lower en sn last child rec D Layout Ven ActEn CurEn Rlo Fc
(lreach_reached _ _ _ _ Sn)Fs Child Create Last Llast)as(_ & Keep & _).
unfold gas_cell;rewrite(Keep (parent+n2w 216)%w ltac:(lia) ltac:(right;lia)),Mem;exact Zero.
+ rewrite(noncreation_finish_skip sn last Other Last);unfold gas_cell;rewrite Mem;exact Zero.
- exfalso;exact(finish_with_room_cannot_throw en z exn (path_mapped _ _ _ _ M Ven)
(proj2(Shared _ _ Raised eq_refl ltac:(lia))) Raised).
Qed.
End Qz354e.

Module Qz354f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21d1 Qz2083 Qz21c9 Qzd Qzb Qz202 Qz274 Qz206 Qz207 Qz203 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz2ef Qzeb Qz8a Qz26ce Qz1d0 Qza0 Qzf Qz6f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f71 Qz476 Qz13e3 Qz11ad Qz357 Qz2ea5 Qz953 Qz47c Qz47d Qz202 Qza1 Qz2861.

Lemma bank_move_earlier_clock {F}(start pre x:state 64 F):
state_frame x=state_frame pre ->clock x<=clock pre ->
banked_buffer_head start pre ->banked_buffer_head start x.
Proof.
intros Same Time(ev & rec & tail & root & stack & Ex & Nested & Chain & Launch & Banks & Buf & fp & Ptr & Saved).
assert(M:memory x=memory pre)by exact(f_equal (@memory 64 F) Same).
assert(G:globals x=globals pre)by exact(f_equal (@globals 64 F) Same).
assert(MG:memory_globals x=memory_globals pre)by(unfold memory_globals;now rewrite M,G).
exists ev,rec,tail,root,stack;refine(conj(executing_stack_data pre x ev rec MG Ex)(conj Nested(conj _(conj _(conj _(conj(buffer_data_transfer pre x ev MG Buf)_)))))).
- refine(transport_spill_chain pre x ev rec _ (fun _=>True) Chain _ _);[intros f I i K;exact Logic.I|intros;now rewrite M].
- refine(transport_launch_chain start pre x root rec stack Launch Time _);unfold launch_cells;rewrite M;auto.
- now rewrite M.
- exists fp;now rewrite G,M.
Qed.

(* The payment history and the actual selection need not have identical
   clocks. Earlier loop visits are in the history. Later ones inherit
   the launch witnesses by decreasing the clock. *)
Lemma actual_payment_bank {F}(start head pre x:state 64 F) (L:state 64 F->Prop) lower:
live_history L head pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
(forall u,live_history L head u ->enters_loop frame_guard u=true ->lower+1<=clock u ->banked_buffer_head start u) ->
Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
state_frame x=state_frame pre ->banked_buffer_head start x.
Proof.
intros Hist On Cut Heads Past Active Same.
destruct(N.le_ge_cases(clock x)(clock pre))as[Late|Early].
- exact(bank_move_earlier_clock start pre x Same Late(Heads pre Hist On Cut)).
- assert(Trace:forall u,live_history L head u ->layout_trace head (live_history L head) u).
{ intros u H;induction H;[constructor|eapply layout_next;eassumption]. }
exact(Heads x (trace_through head _ pre x (Trace pre Hist) Past Hist Early) Active ltac:(lia)).
Qed.

Lemma child_iteration_go {F}(x a ep b:state 64 F):
enters_loop frame_guard x=true ->0<clock b ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,a) ->
evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
evaluate(child_arm,ep)=(None,b) ->
enters_loop frame_guard (leave_local(dec_clock x)b(strlit "done"))=true.
Proof.
intros On Time Sel Epi Arm.
pose proof(keeps_local_sound(strlit "go") (frame_step_select,before_selection(dec_clock x)) ltac:(vm_compute;reflexivity) _ _ Sel (or_introl eq_refl))as K1.
pose proof(keeps_local_sound(strlit "go") (Qz47d.epilogue_call,a) ltac:(vm_compute;reflexivity) _ _ Epi (or_introl eq_refl))as K2.
pose proof(keeps_local_sound(strlit "go") (child_arm,ep) ltac:(vm_compute;reflexivity) _ _ Arm (or_introl eq_refl))as K3.
set(y:=leave_local(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,leave_local;cbn [set_locals locals];rewrite res_var_lookup;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(set_var_key(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go") ltac:(discriminate)). }
assert(Guard:eval y frame_guard=eval x frame_guard)by(unfold frame_guard;cbn[eval];now rewrite G).
unfold enters_loop in *;rewrite Guard;destruct(eval x frame_guard)as[[[w]| | ]|];try discriminate.
apply Bool.andb_true_iff in On as(T & _);apply Bool.andb_true_iff;split;[exact T|].
apply Bool.negb_true_iff,N.eqb_neq;change(clock b<>0);lia.
Qed.
End Qz354f.

Module Qz3550.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21d1 Qz2083 Qz21c9 Qzd Qzb Qz202 Qz274 Qz206 Qz207 Qz203 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz2ef Qzeb Qz8a Qz26ce Qz1d0 Qza0 Qzf Qz6f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f71 Qz2ea5 Qz2ea6 Qz354f Qz2861 Qz202 Qz47c Qz47d Qz208a Qz309f Qz15 Qz1e3.
Import SourceSemantics Parameters.

Lemma actual_child_cleanup start (head mid ep b:state 64 HostMemory.HostMemory) L lower:
mapped head ->reached Qz15.entry_call start driver head ->clean_residuals start lower ->
reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->lower+1<=clock b ->
payment_origin L head mid lower ->
(forall u,live_history L head u ->enters_loop frame_guard u=true ->lower+1<=clock u ->banked_buffer_head start u) ->
evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
exists x z j,Qzf58.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,z) /\enters_loop frame_guard z=true /\
clock z=clock b /\state_frame b=state_frame z /\cleanup_step(dec_clock x)z j /\
state_frame mid=state_frame x /\evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) /\
banked_buffer_head start x /\receipt_saved_output x.
Proof.
intros M Root Clean Hit Done Run Time (pre & Prev & OnPre & Cut & Same & Hist) Heads Epi Arm.
destruct(reached_finish_selection head mid (proj1 M) Hit)as(x & Past & On & Sel).
set(z:=leave_local (dec_clock x)b(strlit "done")).
assert(Step:evaluate(frame_iteration,dec_clock x)=(None,z)).
{ unfold z.
change frame_iteration with (Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite (evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(frame_step_select,?st)]=>change(evaluate(frame_step_select,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite (proj2 (bool_decide_spec _) eq_refl);reflexivity.
}
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).

pose proof(finish_work (dec_clock x) z mid j (proj1(path_mapped _ _ _ _ M (buffer_prefix_reached head x Past))) Step W Sel Done)as Work.
pose proof Work as(mid' & u & n & Sel' & _ & Frame & _).
rewrite Sel in Sel';injection Sel' as <-.
change(state_frame mid=state_frame x)in Frame.
pose proof(actual_payment_bank start head pre x L lower Hist OnPre Cut Heads Past On (eq_trans(eq_sym Frame) Same))as Bank.
assert(Next:enters_loop frame_guard z=true)by exact(child_iteration_go x mid ep b On ltac:(lia) Sel Epi Arm).
pose proof(proj1(Clean head x z j Root Past On Step Next Work Time Bank))as Saved.
exists x,z,j;exact(conj Past(conj On(conj Step(conj Next(conj eq_refl(conj eq_refl
(conj Work(conj Frame(conj Sel(conj Bank Saved)))))))))).
Qed.
End Qz3550.

Module Qz3551.
Import Qzd Qz769 Qz2d0 Qzef0.
Import Qz9b Qz1a0 Qzee9 Qz122f Qz13d3 Qz45f.
Import Qz309f Qz21dd Qz31a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz208a Qz1b29 Qz1c6d Qz21dd Qz28b7 Qz284b Qz293b Qz2867 Qz293d Qz1f71 Qz12c Qz45f Qz13e7 Qz13e2 Qz96 Qz274 Qz206 Qz207 Qz136 Qz1b20 Qz36a Qz26 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz2ef Qz1c5b Qz7ca Qzf0e Qz1d0 Qz2ec3 Qz2ec5 Qz3066 Qz3063 Qz2ec2 Qz1b21 Qz1857 Qz1e3 Qzf Qz15 Qz363 Qz1a0 Qz1b1f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qz307d.
Import Qz3081.
Import Qz3019 Qz1029 Qz477 Qz1ebd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz208a Qz1f71 Qz12c Qz47d Qz13e7 Qz33d Qzf5c Qz202 Qz274 Qz206 Qz207 Qz136 Qz1b20 Qz36a Qzd9f Qz3c6 Qz13d6 Qz483 Qz351 Qzf58 Qz70 Qz2c4 Qz2df Qz1c5b Qz7ca Qzf0e Qz1d0 Qza0 Qz2ec3 Qz2ec5 Qz308a Qz3067 Qz3069 Qz2ec2 Qz1e3 Qzf Qz15 Qz122d Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.


Import Qz1c6e Qz2dc Qz204c Qz788 Qzf0e Qz474 Qz3019 Qz2069 Qz3016 Qz2429 Qz2068 Qz204d Qz2064 Qz475 Qz96 Qz13d6 Qz2df Qzda6 Qz2063 Qz13e3 Qzef0 Qz1c6b Qz352 Qz33d Qzfc5 Qz1e Qz15.
Local Opaque evaluate guest_table.
(* Recover the facts constructed inside clean_bank_watch at the precise
   finish invocation, including the no-exception branch. *)
End Qz3551.

Module Qz3552.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21d1 Qz2083 Qz21c9 Qzd Qzb Qz202 Qz274 Qz206 Qz207 Qz203 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz2ef Qzeb Qz8a Qz26ce Qz1d0 Qza0 Qzf Qz6f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f71 Qz2ea5 Qz2ea6 Qz354f Qz2861 Qz202 Qz47c Qz47d Qz208a Qz309f Qz15 Qz1e3.
Import SourceSemantics Parameters.


Import Qz17ec Qzf5c Qz33d Qz13e3 Qz13d3 Qz1928 Qzf0e Qzd9f Qz2068 Qz7ca Qz3550.

Lemma unique_finish_entry {F}(s t u:state 64 F):
child_run child_invoke s Qz33d.finish_body t ->
child_run child_invoke s Qz33d.finish_body u ->t=u.
Proof.
intros A B;inversion A;subst;inversion B;subst;
match goal with
|H:Qz1d0.entry_call s ?f ?args _ ?ls _,K:Qz1d0.entry_call s ?f ?args _ ?ls' _ |- _ =>
destruct(entry_call_det s f args _ _ _ _ _ _ H K) as(_ & Eq & _);congruence
end.
Qed.

Lemma banked_stack_frame {F}(start y z:state 64 F):
banked_buffer_head start y ->state_frame y=state_frame z ->driver_stack_placed z.
Proof.
intros(ev & rec & tail & root & stack & (Start & _ & e & r & A & C & Fr & Lo & Hi & _) & _) Same.
pose proof Start as(A' & C' & _).
unfold active_child in A,A';rewrite A in A';injection A' as <-.
rewrite C in C';injection C' as <-.
exists e,r;refine(conj Fr(conj Lo(conj Hi _))).
change(startup_stack(state_frame z)e r);rewrite <-Same;exact Start.
Qed.
End Qz3552.

Module Qz3553.
Import Qz301c Qz3017 Qz301b Qz301d Qz1a98 Qz2207 Qz1c6b.
Import Qz354e Qz477 Qz1029.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21d1 Qz2083 Qz21c9 Qzd Qzb Qz202 Qz274 Qz206 Qz207 Qz203 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz2ef Qzeb Qz8a Qz26ce Qz1d0 Qza0 Qzf Qz6f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f71 Qz2ea5 Qz2ea6 Qz354f Qz2861 Qz202 Qz47c Qz47d Qz208a Qz309f Qz15 Qz1e3.
Import SourceSemantics Parameters.


Import Qz17ec Qzf5c Qz33d Qz13e3 Qz13d3 Qz1928 Qzf0e Qzd9f Qz2068 Qz7ca Qz3550.


Import Qz3551 Qz3552 Qz12c Qz483.
Lemma timed_history_finish_stack input ctxt s0 k cut head(mid ep b en z:state 64 HostMemory.HostMemory) r L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz15.entry_call start(cut+1) ->saved_pair_words Qz15.entry_call start(cut+1) ->
clean_residuals start cut ->mapped head ->reached Qz15.entry_call start driver head ->
reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->cut+1<=clock b ->
payment_origin L head mid cut ->
(forall u,live_history L head u ->enters_loop frame_guard u=true ->cut+1<=clock u ->banked_buffer_head start u) ->
evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz33d.finish_body en ->
evaluate(Qz33d.finish_body,en)=(r,z) ->
driver_stack_placed z /\exists child rec parent prev,
finish_entry_facts en child rec parent prev /\gas_cell en parent 216=panSem.Word(n2w 0) /\
(forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid parent 216=panSem.Word(n2w 0)).
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body.
destruct(actual_child_cleanup start head mid ep b L cut M Root Clean Hit Done Run Time Origin Heads Epi Arm)
as(x & y & j & Past & On & Iter & Next & Tick & Same & Work & Frame & Sel & Bank & Saved).
assert(Low:cut+1<=clock y)by lia.
destruct(timed_history_actual_facts input ctxt s0 k cut head x y j D Layout U P Clean Root Past On Iter Next Work Low Bank)
as(mid' & ep' & en' & child & rec & parent & prev & rv & z' & Sel' & Epi' & Edge' & Ret & Exit & Facts).
rewrite Sel in Sel';injection Sel' as <-.
rewrite Epi in Epi';injection Epi' as <-.
pose proof(unique_finish_entry _ _ _ Edge Edge')as Eq;subst en'.
rewrite Body in Ret;injection Ret as _ <-.
split;[|exists child,rec,parent,prev;exact Facts].
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(cost & W).
pose proof(finish_work (dec_clock x) y mid cost (proj1(path_mapped _ _ _ _ M (buffer_prefix_reached head x Past))) Iter W Sel Done)as CleanStep.
exact(banked_stack_frame start y z
(timed_clean_pop input ctxt s0 k cut D Layout U P Clean head x y cost Root Past On Iter Next Low Bank W CleanStep) Exit).
Qed.
End Qz3553.

Module Qz3554.
Import Qz3553 Qz3346 Qz1a98.
Import Qz1f71 Qzf58 Qz207 Qza1.
Import Qzeec Qz30f Qz487 Qzee9 Qz1977 Qz95a.
Import Qz1972 Qz17d0 Qz1c45 Qz1ebb Qz1029 Qz203b Qz3211 Qz320f Qz1b56 Qz2046 Qz3210 Qz1720 Qz197b.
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
Import Qzd80 Qz18b7 Qz1a82 Qz231f Qzd77 Qz12c Qz47c Qz47d Qzb Qz190f Qz477 Qz33d Qz474 Qz18e Qz206 Qz207 Qz36a Qz483 Qz70 Qz1e Qz2c4 Qz2ef Qz1928 Qz1d0 Qza0 Qz3313 Qz331f Qz3302 Qz3323 Qz2ea6 Qz3212 Qz2ea3 Qz3217 Qz2ea5 Qz308b Qz31a3 Qz30e2 Qz18bb Qz1e3 Qzf Qz819 Qz18b3.
Import Qz3324 Qz3325 Qz15 Qz45e Qzd7d.
Import Qz3327.
Import Qz3322 Qz2ec7 Qz1ba7 Qz1b21 Qz136.
Import Qz2ea1 Qz247e Qza14 Qz1a70 Qzf20 Qz9b Qzdfe Qzd9f Qzd.
Import Qz332d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz332e Qz332f Qz2068 Qz2035 Qz2038 Qz1c6b Qz1973 Qz28a7 Qzf63 Qz3018 Qz788 Qz7ca Qz9b Qz26 Qzef0.
Local Opaque guestAst.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Lemma timed_finish_rows_sound lower fin child rec parent prev:
finish_entry_facts fin child rec parent prev ->gas_cell fin parent 216=panSem.Word(n2w 0) ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid parent 216=panSem.Word(n2w 0)) ->
finish_rows bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns fin lower ->light_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns fin lower.
Proof.
intros Facts Zero Room Rows.
destruct Facts as(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Reg.
destruct(classify_finish f)eqn:Kind;try exact Logic.I.
- apply classify_stack in Kind;subst f;intros ev Active.
destruct(finish_push_writable_room fin x site args rec parent prev hp ew H1 H3 H5 H7 H11
(or_introl Zero) H10 H9 H15 H16 H17 H31 H32
(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap) end)
H34 H35 Lex Here)as(Parent & _ & Write).
unfold active_child in Parent,Active;rewrite Parent in Active;injection Active as <-;exact Write.
- apply classify_copy in Kind;subst f.
exact(finish_copy_extent x z args body ls rt r (path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex)) Enter Eval End
(saved_finish_copy_above fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- intros Choice ev Active;destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret.
+ apply bool_decide_spec in Ret;subst f;intro Nonliteral;left.
refine(nonliteral_capacity fin x site args rec parent ev H1 H3 H5 H7 Zero H31
(fun ds a T E R=>proj1(H32 ds a T E R)) _ H34 Lex Here Active Nonliteral).
exact Room.
+ refine(Rows site f args x body ls rt r z _ Lex Here Enter Eval End Cut Reg ev Active).
unfold light_call in Choice;rewrite Ret in Choice;cbn in Choice.
apply orb_true_iff in Choice as[T|T];apply bool_decide_spec in T;auto.
Qed.
End Driver.
End Qz3554.

Module Qz3555.
Import Qz3553 Qz3346 Qz1a98.
Import Qz3554.
Import Qz280 Qza14.
Import Qz1e33.
Import Qz1f71 Qzf58 Qz207 Qza1.
Import Qzeec Qz30f Qz487 Qzee9 Qz1977 Qz95a.
Import Qz1972 Qz17d0 Qz1c45 Qz1ebb Qz1029 Qz203b Qz3211 Qz320f Qz1b56 Qz2046 Qz3210 Qz1720 Qz197b.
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
Import Qzd80 Qz18b7 Qz1a82 Qz231f Qzd77 Qz12c Qz47c Qz47d Qzb Qz190f Qz477 Qz33d Qz474 Qz18e Qz206 Qz207 Qz36a Qz483 Qz70 Qz1e Qz2c4 Qz2ef Qz1928 Qz1d0 Qza0 Qz3313 Qz331f Qz3302 Qz3323 Qz2ea6 Qz3212 Qz2ea3 Qz3217 Qz2ea5 Qz308b Qz31a3 Qz30e2 Qz18bb Qz1e3 Qzf Qz819 Qz18b3.
Import Qz3324 Qz3325 Qz15 Qz45e Qzd7d.
Import Qz3327.
Import Qz3322 Qz2ec7 Qz1ba7 Qz1b21 Qz136.
Import Qz2ea1 Qz247e Qza14 Qz1a70 Qzf20 Qz9b Qzdfe Qzd9f Qzd.
Import Qz332d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz332e Qz332f Qz2068 Qz2035 Qz2038 Qz1c6b Qz1973 Qz28a7 Qzf63 Qz3018 Qz788 Qz7ca Qz9b Qz26 Qzef0.
Local Opaque guestAst.

Import Qz3346 Qz47b Qz208a Qz332e Qz207 Qzf58.
Lemma actual_child_path {F}(mid ep:state 64 F):
has_word mid(strlit "done")(n2w 1) ->
evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select mid child_arm ep.
Proof.
intros Done Epi Kind.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(Phase:reached frame_finish_select mid finish_when_done mid).
{ change(reached(If finish_condition finish_when_done panLang.Skip)mid finish_when_done mid).
eapply reached_child;[apply reached_root|exact(branch_run finish_condition finish_when_done panLang.Skip mid (n2w 1) On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached frame_finish_select mid(Seq Qz47d.epilogue_call choose_child)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Ch:reached frame_finish_select mid choose_child ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
eapply reached_child;[exact Ch|];exact(branch_run kind_test root_finish child_arm ep(n2w 0)Kind).
Qed.
Section Driver.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.


Let L:=fun s=>G s /\driver_stack_placed s.
Definition finish_rows_inputs (start s ep:state 64 HostMemory.HostMemory) lower :=
forall pre,live_history L s pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached child_arm ep Qz33d.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) Qz33d.finish_body en ->state_frame en=state_frame ep ->
epilogue_protected pre en ->mapped en ->
evaluate(Qz33d.finish_body,en)=(r,z) ->finish_or_error r ->lower+1<=clock z ->G en ->
forall child rec parent prev,finish_entry_facts en child rec parent prev ->
gas_cell en parent 216=panSem.Word(n2w 0) ->
finish_rows bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.

Lemma timed_rows_at_cleanup input ctxt s0 k lower head a ep b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(lower+1) ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
clean_residuals start lower ->mapped head ->reached Qz15.entry_call start driver head ->
reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower+1<=clock b ->
payment_origin L head a lower ->
(forall u,live_history L head u ->enters_loop frame_guard u=true ->lower+1<=clock u ->payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L u) ->
evaluate(Qz47d.epilogue_call,a)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->
finish_rows_inputs start head ep lower ->
light_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head ep lower.
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Kind Arm Rows pre Hist On Cut Head en r z Here Edge Entry Through Men Body Flow Low Ge.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
destruct(timed_history_finish_stack input ctxt s0 k lower head a ep b en z r L D Layout Up Sp Clean M Root Hit Done Run Time Origin
(fun u H O T=>proj1(proj1(Heads u H O T))) Epi Arm Edge Body)as(Stack & child & rec & parent & prev & Facts & Zero & Room).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Hit
(reached_trans _ _ _ _ _ _ (actual_child_path a ep Done Epi Kind) Here)))as Visit.
assert(End:lower+1<=clock z).
{ pose proof(reached_return_time _ _ _ _ Here)as T;rewrite Arm,Body in T;cbn[snd]in T;lia. }
split;[|exact Stack].
exact(timed_finish_rows_sound bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
lower en child rec parent prev Facts Zero Room
(Rows pre Hist On Cut Head en r z Here Edge Entry Through Men Body Flow End Ge child rec parent prev Facts Zero)).
Qed.
End Driver.
End Qz3555.

Module Qz3556.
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
Import Qz14d4 Qz1cd5 Qz13fc Qz14fd Qz1565 Qzf0f Qza0 Qz14f9 Qzf Qz819 Qza12 Qz1a0 Qz145a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz26ad Qz270d Qz2b80 Qz14ff Qzc46.


Import Qz2ba5 Qz2b8e Qz2bc2 Qz1566 Qz2b82 Qz2b8d.

Import Qz2bb1 Qz2b81 Qz1445 Qz19fb Qz1446.

Import Qz2bc3 Qz2bb0 Qz1e.

(* The directory witness used by a writer can contain unrelated entries.
   Restrict the earlier witness to actual records before applying the
   writer frame, so the two witnesses need not agree on unused slots. *)
Import Qzc42.

Lemma area_reads_step {F}(s t:state 64 F)dir bound hp top parts records zones ix:
history_reads_within s dir bound ->
catalog_directory s hp dir parts records zones ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->mapped s ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall c l,directory_read_piece s hp dir parts records zones c l \/instance_segments ix c l ->
forall a,contained_word c l a ->memory t a=memory s a) ->
history_reads_within t dir bound.
Proof.
intros(h & ps & rs & zs & Old & Read & Idx & Lists) D Name Ready M Ptr Grow Dom Byte A I Keep.
assert(h=hp)by(pose proof(proj1 D)as P;pose proof(proj1 Old)as H;unfold heap_ptr_at in H,P;rewrite H in P;now injection P).
subst h.
set(req:=necessary_record s hp dir).
pose proof(minimize_directory _ _ _ _ _ _ Old)as Mini.
assert(Seen:history_frozen s dir (w2n hp) ps req zs ix).
{ exists hp;refine(conj Mini(conj _ (conj Name Ready)));split.
- intros c l J;exact(proj2(proj2(directory_piece_bounds _ _ _ _ _ _ Mini c l J))).
- intros r N R c l J;exact(proj2(instance_span s hp r c l R J)). }
assert(W:forall c l,directory_read_piece s hp dir ps req zs c l ->
forall a,contained_word c l a ->memory t a=memory s a).
{ intros c l J;exact(Keep c l (or_introl(necessary_piece _ _ _ _ _ _ _ _ _ _ D J))). }
destruct(history_frozen_step s t dir _ ps req zs ix hp top Seen M (proj1 D) Ptr Grow Dom Byte A I
ltac:(intros c l [J|J];[exact(W c l J)|exact(Keep c l(or_intror J))]))
as(stop & New & _ & _ & After).
exists stop,ps,req,zs;split;[exact New|].
refine(catalog_reads_within_frame s t hp stop dir ps ps req zs bound ix Mini _ W Name I Ready After).
split;[|split;[exact Idx|]].
- intros c l J;exact(Read c l (necessary_piece _ _ _ _ _ _ _ _ _ _ Old J)).
- intros ad J;exact(Lists ad (J _ _ _ Old)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qz1cd5 Qz25e9 Qz5d7 Qz248 Qz206 Qz207 Qz30a Qz306 Qz5d5 Qz13d6 Qzf58 Qz70 Qz2c4 Qz5d8 Qz633 Qz30f Qz1d0 Qz3172 Qz30e3 Qz432 Qz34c Qz1e3 Qzf.
Import Qz2ef Qz13fa Qz257 Qz13fc Qz2df Qz2b8d Qz2ea5 Qz14fd Qz1a0 Qz819 Qz1e Qza0 Qz9b Qz32fb Qz1dd Qz14f9 Qz1566 Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example directory_checks:
forallb(entry_ok(strlit "bal_accounts")after_builder_name)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")after_builder_name frame_iteration=true /\
forallb(entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)after_builder_name frame_iteration=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz3306 Qz3302 Qz3350 Qz2b8e Qz2bc2 Qz2b82 Qz14d4.

Lemma area_reads_same {F}(s t:state 64 F)dir bound:
state_frame t=state_frame s ->history_reads_within s dir bound ->
history_reads_within t dir bound.
Proof.
intros Frame (hp & ps & rs & zs & D & Keep).
exists hp,ps,rs,zs;split;[exact(catalog_directory_same_frame s t hp dir ps rs zs Frame D)|].
change(catalog_reads_within (state_frame t) hp dir ps rs zs bound).
rewrite Frame;exact Keep.
Qed.

Lemma area_reads_head {F}(s:state 64 F)dir bound tx:
history_reads_within s dir (bounded_reads bound tx) ->
history_reads_within s dir bound.
Proof.
intros(h & ps & rs & zs & D & Read & Idx & Lists).
exists h,ps,rs,zs;refine(conj D(conj _ (conj _ _))).
- intros p k J;exact(proj2(Read p k J)).
- intros ix N R p k J;exact(proj2(Idx ix N R p k J)).
- intros ad J k;exact(resident_list_enlarge s _ _ ad _ _ (fun p l (Q:bounded_reads bound tx p l)=>proj2 Q) (Lists ad J k)).
Qed.

(* Retain any fixed read region through the driver, including disjointness
   with the private storage registry. *)
Theorem area_reads_live {F}(Live:state 64 F->Prop)(s:state 64 F)dir bound ceiling lower lo owns:
mapped s ->covered_reads dir lo ceiling owns s ->
history_read_writes Live s dir ceiling lower lo owns ->
history_reads_within s dir bound ->
forall x,live_history Live s x ->enters_loop frame_guard x=true ->lower<clock x ->
history_reads_within x dir bound.
Proof.
intros M Seed Writes Start x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(area_reads_same s (initial_frames s) dir bound eq_refl Start).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(Early:lower<clock a)by lia.
pose proof(history_live_limit Live s dir ceiling lower lo owns M Seed Writes a P On Early)as Cover.
destruct(Writes a b Prefix P On Run Again Time La (Lb Again) Cover)
as(hp & parts & records & zones & index & H & Cap & (h & Dir & _ & Name & Ready) & Keep).
assert(h=hp)by(pose proof(proj1 Dir)as T;unfold heap_ptr_at in T,H;rewrite H in T;now injection T).
subst h.
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached s a Prefix))as Ma.
destruct(history_next_heap a b hp (proj1 Ma) H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct directory_checks as(C & K & I & J).
exact(area_reads_step a b dir bound hp top parts records zones index (IH On Early) Dir Name Ready Ma Pt Grow D B
(run_keeps_key _ _ C (frame_iteration,dec_clock a)(proj1 Ma) K _ _ Run)
(run_keeps_key _ _ I (frame_iteration,dec_clock a)(proj1 Ma) J _ _ Run) Keep).
Qed.
End Qz3556.

Module Qz3557.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qza12 Qz819 Qz1a0 Qz12c Qzd.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qzd81 Qzf0f.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz281 Qzd6c Qzdec.
Import Qz193b Qz1935 Qzf20 Qzd7b Qz1a6d.

Import Qzd80 Qz1a94 Qz19b9 Qz30e2 Qzd77 Qz15fd Qz1934.

(* Inner journal targets belong to the same group as the transaction
   tables. In particular every replay keeps the entire message interval. *)
Lemma message_journal_group {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior:
rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
journal_group x log fence (w2n first-w2n fence).
Proof.
intros Live.
pose proof Live as(count & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof Lay as(H & Al & Lim & _).
destruct(Ext hp old fresh warm Lay)as(Group & _).
refine(tracked_from_live x bs pl rows n bo arr tx log address builder msg fence first prior
(message_table_regions bs pl rows n bo arr tx log builder fence first) fence (w2n first-w2n fence)
(fun _=>False) Live (ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))
(or_intror(conj eq_refl eq_refl)) _ ltac:(intros;contradiction) ltac:(intros;contradiction)).
intros rn i h r Name Lt T Ptr Ready No c k Seg.
rewrite N in Name;injection Name as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q & I & E).
destruct(proj1 Group q (in_or_app _ _ _ (or_introl I)))as(R & Apart).
assert(q=r)by exact(reusable_address_unique x hp h q r R Ready E).
subst q;exact(Apart fence (w2n first-w2n fence) c k (or_intror(conj eq_refl eq_refl)) Seg).
Qed.

Lemma history_journal_message {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
group_pass x y log ->message_warm_order x msg ->message_warm_order y msg.
Proof.
intros (_ & _ & _ & addr & lo & prior & Low & State & Floor & Gap) Pass Warm.
pose proof(message_journal_group x bs pl rows n bo arr tx log addr (BuilderKeyBuffer buf) msg fence first prior State)as Group.
destruct State as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Fit & _ & _ & _ & _ & _ & _ & _ & Bounds) & _).
pose proof(proj1(Bounds fence (w2n first-w2n fence) (or_intror(conj eq_refl eq_refl))))as Base.
assert(Below:forall q,heap_ptr_at x q ->w2n fence+(w2n first-w2n fence)<=w2n q).
{ intros q Q;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
refine(message_warm_order_frame x y msg ltac:(pose proof(w2n_lt first);lia) _ Warm).
intros p I;apply(proj2(Pass fence (w2n first-w2n fence) (fun _=>False) Base ltac:(lia) Below Group)).
unfold contained_word in *;lia.
Qed.
End Qz3557.

Module Qz3558.
Import Qz2b8e Qz3350.
Import Qz118b.
Import Qz3341 Qz2de.
Import Qz316f.
Import Qz3169 Qz32c2.
Import Qz1935.
Import Qz3307 Qz2bb0.
Import Qz3357.
Import Qz2bb2.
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
Import Qzd80 Qz18b7 Qz1cd5 Qz193b Qz21cc Qz1a70 Qz1a82 Qz26d0 Qzd77 Qz190f Qz174c Qz174a Qz207 Qz26 Qz13d6 Qzd6c Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz2ef Qz1d0 Qza0 Qz2e75 Qz1a95 Qz2ea5 Qz31a3 Qz3311 Qz30e2 Qz3312 Qz2de Qzf Qz15 Qz1a0 Qz18b3.
Import Qz3305.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3557 Qz3359 Qz2ea6 Qz33de Qz3353 Qz19b9 Qz96 Qz819 Qz206 Qz1dd Qz1e3 Qz6f.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition enabled_warm_order (head:S) msg high:=
forall x y,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
high+1<clock y ->message_warm_order x msg ->message_warm_order y msg.

Lemma warm_order_prefix (head:S) msg high:
enabled_warm_order head msg high ->message_warm_order head msg ->
forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
high+1<clock x ->message_warm_order x msg.
Proof.
intros Step Warm x Prefix;induction Prefix as[|a b P IH On E];intros Next Cut.
- exact Warm.
- pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock b<=clock a-1)in Bound.
exact(Step a b P On E Next Cut (IH On ltac:(lia))).
Qed.

Lemma terminal_order (head last:S) ret high bs pl rows n bo arr tx log buf msg fence first floor (Live:S->Prop):
mapped head ->creation_journal_bounds bs tx log bo arr floor ->
evaluate(driver,head)=(Some(panSem.Return ret),last) ->high+1<=clock last ->
enabled_warm_order head msg high ->message_warm_order head msg ->
(forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->high<=clock x ->
live_history Live head x /\caller_table_links x) ->
(forall a,payment_origin Live head a high ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
message_warm_order last msg.
Proof.
intros M Geo Run Cut Steps Warm Ready Storage.
destruct(terminal_root_iteration head last ret (proj1 M) Run)as(x & mid & ep & fin & Pr & On & Lt & Frame & Epi & Root & End).
destruct(Ready x Pr On ltac:(lia))as(Hist & Links).
assert(Age:high+1<=clock x)by lia.
destruct(Storage x (ex_intro _ x(conj Pr(conj On(conj Age(conj eq_refl Hist))))))as(frames & Store).
pose proof(path_mapped _ _ _ _ M(buffer_prefix_reached head x Pr))as Mx.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Frame).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x mid frames Frame Store)as St.
destruct(receipt_history_restore mid ep bs pl rows n bo arr tx log buf msg fence first frames floor
Mid Geo (caller_table_links_frame x mid Frame Links) St Epi)as(_ & _ & _ & _ & Groups & _).
assert(W:message_warm_order mid msg).
{ change(message_warm_order(state_frame mid)msg);rewrite Frame;exact(warm_order_prefix head msg high Steps Warm x Pr On ltac:(lia)). }
pose proof(history_journal_message mid ep bs pl rows n bo arr tx log buf msg fence first frames St Groups W)as Order.
unfold message_warm_order;rewrite (f_equal(@memory _ _)End:memory last=memory fin),(root_restore_memory ep fin Root);exact Order.
Qed.

Lemma publish_message_order (last tailfin before:S) bs pl rows n bo arr tx log buf msg fence first packet stop:
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame tailfin=state_frame last ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
message_warm_order last msg ->message_warm_order before msg.
Proof.
intros (_ & _ & _ & Write & _) End Room Size Warm.
refine(message_warm_order_frame tailfin before msg ltac:(pose proof(w2n_lt stop);lia) _ _).
- intros a H;apply Write;intros i Small E;subst a;unfold contained_word in H.
rewrite frame_slot_offset in H by(pose proof(w2n_lt stop);lia);lia.
- change(message_warm_order(state_frame tailfin)msg);now rewrite End.
Qed.
End Qz3558.

Module Qz3559.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qzb Qz200 Qz206 Qz1e Qz2c4 Qz2ef Qz1928 Qz1d0 Qz1a8b Qz18bb Qz18c0 Qzf Qz1a0 Qzdfe Qz18b3 Qz13fd.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import Qz2ea6 Qz13d6.
Import Qz2b8d Qz3306 Qz14fd Qz1566 Qz819 Qza0c Qz176e Qz14f9 Qz14d4 Qz1509 Qza12 Qz13fc.
Import Qz3302.
Import Qz33c8 Qz31d0.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import HostMemory.
Import Qz3558 Qz3557 Qz33de Qz3359 Qz30e2 Qz190f Qz19b9 Qz174c Qz2de Qz47d Qzd77 Qz3402 Qz47c Qz474 Qz1989.
Section Driver.
Local Abbreviation F:=HostMemory.HostMemory.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.



Definition warm_child_site (s:state 64 F) lower:=
forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->
L a ->L b ->forall frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
forall ep,evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->
message_warm_order ep msg ->message_warm_order b msg.

Definition warm_dispatch_site (s:state 64 F) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->
message_warm_order a msg ->message_warm_order b msg.

Theorem enabled_warm_sites (s:state 64 F) high:
let lower:=high+1 in
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->
payment_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high ->
creation_journal_bounds bs tx log bo arr floor ->
(forall a,payment_origin L s a high ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
warm_child_site s lower ->warm_dispatch_site s lower ->
enabled_warm_order s msg high.
Proof.
intros lower M Own Room Init Sites Geo Storage Child Other pre y Prefix On0 Iter On Cut Warm.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
pose proof(payment_driver_history bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high M Own Room Init Sites)as Heads.
destruct(Heads pre Prefix On0 ltac:(lia))as(History & Old).
destruct(Heads y (prefix_next s pre y Prefix On0 Iter) On ltac:(lia))as(_ & Next).
assert(Gf:forall x y0,state_frame y0=state_frame x ->G x ->G y0).
{ intros x y0 E (R & W);split;[exact(registered_message_frame x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y0 E W). }
assert(Lf:forall x y0,state_frame y0=state_frame x ->L x ->L y0).
{ intros x y0 E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y0)ev rec);now rewrite E]]]]. }
destruct(frame_loop_enter _ On0)as(w0 & Guard0 & NZ & Pos0).

assert(Above:lower+1+1<=clock pre)by(unfold lower;lia).
pose proof(Lf pre (dec_clock pre) eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(history_iteration_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
+ assert(Origin:payment_origin L s mid (lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above (conj Frame History))))).

assert(Orig:payment_origin L s mid high)by(exists pre;refine(conj Prefix(conj On0(conj _ (conj Frame History))));lia).
destruct(Storage mid Orig)as(frames & Head).
pose proof(Lf pre mid Frame Old)as LM.
assert(Wmid:message_warm_order mid msg)by(change(message_warm_order(state_frame mid)msg);now rewrite Frame).
pose proof(path_mapped _ _ _ _ M Site)as Mm.
destruct(finish_branches_root mid fin Done End)as(ep & _ & Epi & Exit).
destruct(receipt_history_restore mid ep bs pl rows n bo arr tx log buf msg fence first frames floor
Mm Geo (proj2(proj1 LM)) Head Epi)as(_ & _ & _ & _ & Groups & _).
pose proof(history_journal_message mid ep bs pl rows n bo arr tx log buf msg fence first frames Head Groups Wmid)as Wep.
change(message_warm_order fin msg).
destruct Exit as[(_ & Root)|(Kind & Path & Arm)].
* unfold message_warm_order;rewrite(root_restore_memory _ _ Root);exact Wep.
* exact(Child mid fin Site Done End Cut Origin LM (Lf (leave_local (dec_clock pre) fin (strlit "done")) fin eq_refl Next)
frames Head ep Epi Kind Path Arm Wep).
+ set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Origin:payment_origin L s a (lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above (conj eq_refl History))))).
change(message_warm_order out msg).
destruct(classic(priced_stack_at a op))as[Test|No].
* pose proof La as(Ga & ev & rec & Fr & Low & Gap & St).
pose proof(proj1(proj1 Ga))as(hp & os & fs & ws0 & Ptr & _ & Max & _ & _ & _ & Msg & Bound & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(priced_dispatch_footprint a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).

apply(message_warm_order_frame a out msg ltac:(pose proof(w2n_lt hp);lia));[|exact Warm].
intros p [_ Hi];apply W;lia.
* assert(Edge0:history_dispatch_edge L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La (Lf (leave_dispatch (dec_clock pre) out pc) out eq_refl Next) Warm).
Qed.
End Driver.
End Qz3559.

Module Qz355a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qzb Qz200 Qz206 Qz1e Qz2c4 Qz2ef Qz1928 Qz1d0 Qz1a8b Qz18bb Qz18c0 Qzf Qz1a0 Qzdfe Qz18b3 Qz13fd.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import Qz2ea6 Qz13d6.
Import Qz2b8d Qz3306 Qz14fd Qz1566 Qz819 Qza0c Qz176e Qz14f9 Qz14d4 Qz1509 Qza12 Qz13fc.
Import SourceSemantics.
Import HostMemory.
Import Qz33e5 Qzc42 Qz14ff Qz190f Qz1bc8 Qz2192 Qz2197 Qz20b0 Qz15 Qzd44.
Import Qze0e Qz1518 Qz257 Qz9af Qz171a Qz1bc4 Qza01 Qz84f Qz1c71 Qzc81.
Import Qz3302.
Import Qz33c8 Qz31d0.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.


Import HostMemory.
Import Qz33e5 Qzc42 Qz14ff Qz190f Qz1bc8 Qz2192 Qz2197 Qz20b0 Qz15 Qzd44.
Import Qz33e6 Qz3214 Qz20e4 Qz20af Qz1f71 Qz3043 BBCopy Qz1429 Qz3217 Qz7ca Qz45e Qzd9f Qz26 Qz1bd9.
Import Qz2faa Qz2ee7 Qz2ee8 Qz1f75 Qz12c Qz1b53 Qz96 Qz36a Qz1c5b Qz31a2 Qz2ec2 Qz13e3 Qz45f Qz13b8 Qzfc5 Qzaf Qz7cd Qz1b30 Qz20ce.
Import Qz3302.
Import Qz33c8 Qz31d0.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz3559 Qz19b9 Qz2ec1.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition order_mutations (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->message_warm_order b msg.

Definition order_memory (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->read_case(w2n op) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->message_warm_order b msg.

Theorem order_memory_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
w2n sponge_frontier<=w2n arr+128 ->w2n arr+128<=w2n tx ->
payment_meter_origin head lower L ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
order_mutations head lower ->
order_memory head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads Write.
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)packet_writers))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)log_bytes))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & _) &
((_ & Full) & Floors & _) & _).
assert(Chain:current_chain pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l & Inv) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Logs:watched_logs(state_frame a)ev rec l)by(rewrite Eq;exact(watched_logs_start pre ev rec tail l Fr Inv)).
pose proof(packet_floor_log pre a ev msg _ (f_equal (@memory 64 _) Eq)
(Floors ev rec tail Chain ev rec (or_introl eq_refl)) (proj2(proj1 Logs)))as After.
pose proof(proj1(payment_dispatch_ranges start a pre (proj1 M) Site Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_intror(or_intror InLog)))))as Copy.
pose proof(consumer_arenas start pre frame_loop lower M (declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix)) ltac:(lia))as A.
assert(Arena:guest_arenas a)by(change(guest_arenas(state_frame a));now rewrite Eq).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Bf:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Fst & LimitHp & _).
change(w2n hp<=scratchStart)in Max.
assert(Storage:frame_log_storage a ev l hp (fun x=>w2n x+8<=w2n msg+176)).
{ change(watched_logs a ev rec l)in Logs.
destruct Logs as((_ & l' & data & n0 & cap & Slot & Vec & Min & High & Pos & Fit & End & _) & _ & Addr).
rewrite Addr in Slot;injection Slot as <-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases (w2n data) scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr (proj1 Vec) Heap);lia. }
destruct(watched_log_footprint start a b ev rec l (w2n op) hp _ Storage M Site Range Fetch
(path_mapped _ _ _ _ M Site) Fr Gap Entry Logs Bf Arena Copy E)as(_ & _ & _ & W & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [_ Hi];exact(W x Hi). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:read_memory_code a(w2n op)).
{ unfold read_memory_code.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(payment_dispatch_ranges start a pre (proj1 M) (reached_trans _ _ _ _ _ _ Root At) Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_introl Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Fst & LimitHp & _) & _) & _) & Stack).
destruct(payment_memory_interval input ctxt s0 k head pre a b lower (w2n op) hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)
as(_ & _ & W).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi];apply W;lia.
Qed.
Theorem order_from_memory input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start driver s ->
digit_workspace_before start pl ->w2n pl<=w2n arr+128 ->w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
order_memory s lower ->warm_dispatch_site bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros D start M Head Digit Pl KeyEnd (Bl & End & Gap & Arr & Floor) Writers.
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg & _) & _) & Stack).
destruct Reg as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & LimitHp & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(classic(read_arithmetic op))as[Ar|Ar].
{ destruct(arithmetic_interval input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_ & _ & _ & _ & W).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi];apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev & rec & Fr & Small & Space & St).
destruct(ancestor_sparse_dispatch start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia) Call)
as(_ & _ & W).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi];apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp (pending_read_byte a op Ar Hash Temp No) Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev & rec & Fr & Small & Space & St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k a D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k a b ev rec kb(block_key_address bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia) ltac:(lia) Call)as(_ & _ & W).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi];apply W;[unfold tload_keep;lia|lia].
Qed.
End Regions.
End Qz355a.

Module Qz355b.
Import Qzf20.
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
Import HostMemory.
Import Qz33e7 Qz3301 Qz2e80 Qz31ff.


Import Qz31d0.
Import Qz12c Qz45e Qz33e8 Qz33ea.
Import Qz2faa Qz18b7 Qz20af Qz20b0 Qzd77 Qzb Qz190f Qz14fd Qz13e3 Qz1b30 Qz200 Qz206 Qz207 Qz36a Qzd9f Qz1923 Qz70 Qz2c4 Qz13b8 Qz2ec8 Qz7ca Qz1928 Qz1c4a Qzf0e Qz1d0 Qza0 Qza1 Qz33f3 Qz2b8d Qz3302 Qz33eb Qz2ea6 Qz3217 Qz2ea5 Qz2ec5 Qz18bb Qz18c0 Qz1e3 Qzf Qz819 Qza12 Qz15 Qz352 Qz1a0 Qz18b3 Qz9b.
Import Qz1bc3 Qza01.
Import Qz3043 BBCopy Qzfc5.
Import Qz33f6 Qz3300 Qz30e2.
Import Qz3401 Qz2e9a Qz2448 Qz304b Qz3050 Qz3052 Qzd80 Qzf20 Qzd6c Qz307e Qz31d2 Qz26 Qz265b.
Import Qz3402 Qz47d Qz47c Qz474 Qz2ef Qz1e.
Import Qz136 Qz33c8 Qz3020.
Import Qz355a Qz19b9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition order_no_tstore (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->message_warm_order b msg.

Theorem history_tstore_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached Qz15.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
order_no_tstore head lower ->
order_mutations bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start Sub Root Key (Bl & End & Gap & Arr & Floor) Heads Sites.
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & _) & _) & _ & _ & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables & _ & _ & _ & _ & _ & _ & J & Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fm & Mf & Fh & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi].
assert(Mode:journal_word a bs tx log msg fence first x).
{ exists owns,fence,(w2n first-w2n fence).
split;[exact R|split;[exact(Sub _ _ (or_intror(conj eq_refl eq_refl)))|split;[right;split;[lia|left;lia]|]]].
unfold contained_word;lia. }
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Entry Fr Space Tables Bl ltac:(lia) J Cap Mode).
Qed.
Definition order_no_self (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->message_warm_order b msg.

Theorem history_self_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached Qz15.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
w2n sponge_frontier<=w2n bs ->receipt_root_query head msg owns ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
order_no_self head lower ->
order_no_tstore head lower.
Proof.
intros D start U P Sub Root Key (Bl & End & Gap & Arr & Floor) Sponge Query EmptyHead Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16).
{ intros ev Active;destruct(unpriced_operands a op ev No Active)as(Enough & Empty).
split;[exact Enough|].
destruct(N.eq_dec(cell_nat a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_ & ev & rec & Fr & Small & Space & St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:active_child head ev)by(unfold active_child;now rewrite <-Gl).
specialize(EmptyHead ev EvH);unfold cell_nat,gas_cell in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _) & Keys) & _ & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables & _).
pose proof(receipt_lookup_indexes a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Tables (proj2(proj1 Live)) ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fm & Mf & Fh & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr [Low High];change(w2n heap_limit)with scratchStart in Max.
assert(Watch:exists c len,owns c len /\contained_word c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _ (or_intror(conj eq_refl eq_refl)))|unfold contained_word;lia]. }
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P (reached_trans _ _ _ _ _ _ Root At) Fetch E ltac:(lia) Entry Fr Space Ix
(readable_target_frame bs tx msg fence first pre a ev Eq Target) Sponge owns R addr ltac:(lia) ltac:(lia) _).
exact Watch.
Qed.
Definition order_no_account (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->message_warm_order b msg.

Theorem history_account_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->

(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
panSem.code start=guest_table ->payment_meter_origin head lower L ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
order_no_account head lower ->order_no_self head lower.
Proof.
intros D start U P Root Key (_ & JL & BO & Arr & _) Sub CodeStart Fuel Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60)))as[Kind|Else].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->copy_ready a).
{ intro Code;exact(proj1(payment_dispatch_ranges start a pre CodeStart
(reached_trans _ _ _ _ _ _ Root At) Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_intror(or_introl Code))))). }
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr [Low High];change(w2n heap_limit)with scratchStart in Max.
assert(Watch:exists c len,owns c len /\contained_word c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _ (or_intror(conj eq_refl eq_refl)))|unfold contained_word;lia]. }
refine(history_account_cell input ctxt s0 k a b (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Kind Copy BufA (reached_trans _ _ _ _ _ _ Root At) U P Sponge Nest Xa Res Handles (proj2 Links) Fetch E ltac:(lia) Order addr ltac:(lia) ltac:(lia) _).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exact Watch]]].
Qed.
End Regions.
End Qz355b.

Module Qz355c.
Import Qz21cc.
Import Qzf20.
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
Import HostMemory.
Import Qz33e7 Qz3301 Qz2e80 Qz31ff.


Import Qz31d0.
Import Qz12c Qz45e Qz33e8 Qz33ea.
Import Qz2faa Qz18b7 Qz20af Qz20b0 Qzd77 Qzb Qz190f Qz14fd Qz13e3 Qz1b30 Qz200 Qz206 Qz207 Qz36a Qzd9f Qz1923 Qz70 Qz2c4 Qz13b8 Qz2ec8 Qz7ca Qz1928 Qz1c4a Qzf0e Qz1d0 Qza0 Qza1 Qz33f3 Qz2b8d Qz3302 Qz33eb Qz2ea6 Qz3217 Qz2ea5 Qz2ec5 Qz18bb Qz18c0 Qz1e3 Qzf Qz819 Qza12 Qz15 Qz352 Qz1a0 Qz18b3 Qz9b.
Import Qz1bc3 Qza01.
Import Qz3043 BBCopy Qzfc5.
Import Qz33f6 Qz3300 Qz30e2.
Import Qz3401 Qz2e9a Qz2448 Qz304b Qz3050 Qz3052 Qzd80 Qzf20 Qzd6c Qz307e Qz31d2 Qz26 Qz265b.
Import Qz3402 Qz47d Qz47c Qz474 Qz2ef Qz1e.
Import Qz136 Qz33c8 Qz3020.
Import Qz355a Qz19b9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz355b Qz2e75 Qzd81 Qz819.

Definition message_record (msg p:word 64)(n:N):=p=msg /\n=176.

Lemma runtime_message_record {F}(s:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
owns fence (w2n first-w2n fence) ->
runtime_tables_owning s bs tx msg fence first (message_record msg).
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds) Own.
pose proof(Bounds _ _ Own)as(Min & _).
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k [-> ->];lia]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l [-> ->] P].
pose proof(Ap _ _ c l Own P);unfold segment_apart in *;lia.
Qed.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition order_no_store (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->message_warm_order b msg.

Theorem warm_store_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
panSem.code start=guest_table ->payment_light_sites start (lower+1) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
order_no_store head lower ->
order_no_account bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key (_ & JL & BO & Arr & _) Query Sub CodeStart Lights Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else.
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85). }
destruct Lights as(_ & _ & _ & _ & _ & Ready & _).
pose proof(history_dispatch_ready start head a b L lower op 85 _ Root
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Ready Edge0 At Fetch No Writer E Yes)as Memory.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:payment_origin L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames & Storage).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
pose proof(runtime_message_record a bs tx msg fence first owns R (Sub _ _ (or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:cache_clear_of (message_record msg) a).
{ intros ws0 it H p len [-> ->] c size Seg.
destruct(proj1 Storage)as(ws1 & other & Gaps & _ & H1 & _).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
refine(history_store_dispatch_region input ctxt s0 k (lower+1) a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames (message_record msg)
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Xa Fr Space (proj2 Links) _ _ (proj2(proj1 Live))
(readable_target_frame bs tx msg fence first pre a ev Eq Target) ltac:(lia) (Memory ev rec Entry Fr Space) BufA Bl _ End Storage
Reg Away ltac:(intros p len0 [-> ->];right;lia) Sponge
(runtime_subset b bs tx msg fence first _ owns (proj1(proj1(proj1 Next))) Sub)
msg 176 addr (conj eq_refl eq_refl) ltac:(lia) WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(dispatch_key_gap input ctxt s0 k a bs tx log D (conj CodeStart (Qz26.declaration_domain _ _ _ D))
(reached_trans _ _ _ _ _ _ Root At) Bs Ts Jname Fit).
Qed.
End Regions.
End Qz355c.

Module Qz355d.
Import Qz21cc.
Import Qzf20.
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
Import HostMemory.
Import Qz33e7 Qz3301 Qz2e80 Qz31ff.


Import Qz31d0.
Import Qz12c Qz45e Qz33e8 Qz33ea.
Import Qz2faa Qz18b7 Qz20af Qz20b0 Qzd77 Qzb Qz190f Qz14fd Qz13e3 Qz1b30 Qz200 Qz206 Qz207 Qz36a Qzd9f Qz1923 Qz70 Qz2c4 Qz13b8 Qz2ec8 Qz7ca Qz1928 Qz1c4a Qzf0e Qz1d0 Qza0 Qza1 Qz33f3 Qz2b8d Qz3302 Qz33eb Qz2ea6 Qz3217 Qz2ea5 Qz2ec5 Qz18bb Qz18c0 Qz1e3 Qzf Qz819 Qza12 Qz15 Qz352 Qz1a0 Qz18b3 Qz9b.
Import Qz1bc3 Qza01.
Import Qz3043 BBCopy Qzfc5.
Import Qz33f6 Qz3300 Qz30e2.
Import Qz3401 Qz2e9a Qz2448 Qz304b Qz3050 Qz3052 Qzd80 Qzf20 Qzd6c Qz307e Qz31d2 Qz26 Qz265b.
Import Qz3402 Qz47d Qz47c Qz474 Qz2ef Qz1e.
Import Qz136 Qz33c8 Qz3020.
Import Qz355a Qz19b9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz355b Qz2e75 Qzd81 Qz819.

Import Qz355c.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition order_no_load (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->w2n op<>84 ->message_warm_order b msg.

Theorem warm_load_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
order_no_load head lower ->
order_no_store bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key (_ & JL & BO & Arr & _) Sub Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85.
destruct(N.eq_dec(w2n op)84)as[Yes|No84].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85 No84). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:payment_origin L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames & Storage).
pose proof(runtime_message_record a bs tx msg fence first owns R (Sub _ _ (or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:cache_clear_of (message_record msg) a).
{ intros ws0 it H p len [-> ->] c size Seg.
destruct(proj1 Storage)as(ws1 & other & Gaps & _ & H1 & _).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
exact(history_sload_region input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first tail l aa ak
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Xa Fr Space (proj2 Links) U P ltac:(lia) BufA (proj1 Storage)
(message_record msg) Away ltac:(intros p len0 [-> ->];lia)
(message_record msg) Reg msg 176 addr (conj eq_refl eq_refl) (conj eq_refl eq_refl) ltac:(lia) WordIn).
Qed.
End Regions.
End Qz355d.

Module Qz355e.
Import Qz21cc.
Import Qzf20.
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
Import HostMemory.
Import Qz33e7 Qz3301 Qz2e80 Qz31ff.


Import Qz31d0.
Import Qz12c Qz45e Qz33e8 Qz33ea.
Import Qz2faa Qz18b7 Qz20af Qz20b0 Qzd77 Qzb Qz190f Qz14fd Qz13e3 Qz1b30 Qz200 Qz206 Qz207 Qz36a Qzd9f Qz1923 Qz70 Qz2c4 Qz13b8 Qz2ec8 Qz7ca Qz1928 Qz1c4a Qzf0e Qz1d0 Qza0 Qza1 Qz33f3 Qz2b8d Qz3302 Qz33eb Qz2ea6 Qz3217 Qz2ea5 Qz2ec5 Qz18bb Qz18c0 Qz1e3 Qzf Qz819 Qza12 Qz15 Qz352 Qz1a0 Qz18b3 Qz9b.
Import Qz1bc3 Qza01.
Import Qz3043 BBCopy Qzfc5.
Import Qz33f6 Qz3300 Qz30e2.
Import Qz3401 Qz2e9a Qz2448 Qz304b Qz3050 Qz3052 Qzd80 Qzf20 Qzd6c Qz307e Qz31d2 Qz26 Qz265b.
Import Qz3402 Qz47d Qz47c Qz474 Qz2ef Qz1e.
Import Qz136 Qz33c8 Qz3020.
Import Qz355a Qz19b9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz355b Qz2e75 Qzd81.

Import Qz355c.
Import Qz2faa Qz20af Qz1f71 Qz14fd Qz13e3 Qz200 Qz207 Qz136 Qzd9f Qz1923 Qz2eee Qz70 Qz2c4 Qz1928 Qz1d0 Qza1 Qz355d Qz2b8d Qz33c8 Qz3302 Qz2ea6 Qz2ea5 Qz3020 Qz18bb Qzf Qz819 Qza12 Qz15 Qz352 Qz1a0 Qz18b3 Qz9b.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition warm_launch (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->List.In(w2n op)launch_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->message_warm_order b msg.

Definition warm_destruct (s:state 64 HostMemory.HostMemory) lower:=
forall a b,reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->
(forall ev,active_child a ev ->0<cell_nat a ev 16) ->
(forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->destruct_fields a ev rec) ->
message_warm_order b msg.

Theorem warm_last_writers input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
w2n sponge_frontier<=w2n bs ->receipt_root_query head msg owns ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
panSem.code start=guest_table ->payment_meter_origin head lower L ->payment_light_sites start (lower+1) ->
warm_launch head lower ->warm_destruct head lower ->
order_mutations bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light Launch Destroy.
refine(Qz355b.history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D Sub Site Key Bounds Active _).
refine(Qz355b.history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Sub Site Key Bounds Sponge Query Empty Active _).
refine(Qz355b.history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Sub Code Fuel Active _).
refine(warm_store_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Query Sub Code Light Active Stored _).
refine(warm_load_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Sub Active Stored _).
destruct Light as(_ & _ & Ready & _).
assert(Heads:forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->banked_buffer_head start x)
by(intros x Past On Cut;exact(proj1(proj1(Active x Past On Cut)))).
intros a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound
N93 N71 Operands Diff Excl N85 N84.
assert(N49:w2n op<>49)by tauto.
assert(N63:w2n op<>63)by tauto.
assert(N59:w2n op<>59)by tauto.
assert(N60:w2n op<>60)by tauto.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(history_dispatch_ready start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound (fun ev A=>proj2(Operands ev A)) Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
clear -Writer NotLog N93 N71 N49 N63 N59 N60 N84 N85 No255.
unfold packet_writers in Writer;unfold log_bytes in NotLog;unfold launch_bytes.
cbn[List.In]in Writer,NotLog|-*.
repeat (destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End Regions.
End Qz355e.

Module Qz355f.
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
Import HostMemory.
Import Qzd80 Qz18b7 Qz20d3 Qz2448 Qz265b Qzd77 Qz190f Qz14fd Qz13e3 Qz1b30 Qz207 Qz36a Qzd9f Qzfc5 Qz1bc3 Qz70 Qz2c4 Qz13b8 Qz1c59 Qz2ec8 Qz7ca Qz1928 Qz1c4a Qzf0e Qz1d0 Qza0 Qza1 Qz3300 Qz2b8d Qz3421 Qz3422 Qz3302 Qz2ea6 Qz3217 Qz2ea5 Qz2eec Qz2ec5 Qz304b Qz31a3 Qz30e2 Qz3050 Qz3052 Qz18bb Qz18c0 Qz1e3 Qzf Qz819 Qza12 Qz15 Qza01 Qz1a0 Qz2f3e Qz18b3 Qz9b.
Import Qz2faa Qz1923 Qz200 Qz1e Qz33c8 Qz209c Qz1d74 Qz45f Qz26 Qz342c Qz2ef.
Import Qz352.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz355e Qz19b9.
Section History.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition warm_paid_creation (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->message_warm_order b msg.

Theorem warm_quiet_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
w2n arr+128<=w2n tx ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
warm_paid_creation head lower ->
warm_launch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Heads Arr Sub Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold launch_bytes in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl & Rows) & Child).
destruct(warm_links_from_rows a fl ev aa ak msg Rows Child)as(W1 & W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(cut_dispatch_arenas start a lower M (Qz45f.declaration_base _ _ _ D) U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low & High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b (w2n op) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Site E ltac:(lia) Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia) _).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|]]].
exists fence,(w2n first-w2n fence);split;[exact(Sub _ _ (or_intror(conj eq_refl eq_refl)))|unfold contained_word;lia].
Qed.
End History.
End Qz355f.

Module Qz3560.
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
Import HostMemory.
Import Qz209c Qz226d Qz20af Qz1f71 Qzd Qz1d74 Qz45f Qz200 Qz206 Qz136 Qz490 Qz26 Qz1923 Qz1e Qz47f Qzeb Qz33c8 Qz3435 Qz342d Qz3020 Qz32e0 Qz3024 Qz1197 Qz6f Qz352 Qzaf.
Import Qzd80 Qz18b7 Qz20d3 Qz2448 Qz265b Qzd77 Qz190f Qz14fd Qz13e3 Qz1b30 Qz207 Qz36a Qzd9f Qzfc5 Qz1bc3 Qz70 Qz2c4 Qz13b8 Qz1c59 Qz2ec8 Qz7ca Qz1928 Qz1c4a Qzf0e Qz1d0 Qza0 Qza1 Qz3300 Qz2b8d Qz3421 Qz3422 Qz3302 Qz2ea6 Qz3217 Qz2ea5 Qz2eec Qz2ec5 Qz304b Qz31a3 Qz30e2 Qz3050 Qz3052 Qz18bb Qz18c0 Qz1e3 Qzf Qz819 Qza12 Qz15 Qza01 Qz1a0 Qz2f3e Qz18b3 Qz9b.
Import Qz3436 Qz3446 Qz2f9a Qz209e Qz2fef Qz2fee Qz1a87 Qz12c Qz17d9 Qz2f5e Qzda6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz3447 Qz355f Qz355c Qz19b9 Qz3435.
Section History.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem warm_paid_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start (lower+1) ->saved_pair_words Qz15.entry_call start (lower+1) ->
reached Qz15.entry_call start driver head ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
warm_paid_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Sub.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
pose proof(runtime_message_record a bs tx msg fence first owns R (Sub _ _ (or_intror(conj eq_refl eq_refl))))as Reg.
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl & Rows) & Child).
destruct(warm_links_from_rows a fl ev aa ak msg Rows Child)as(W1 & W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(cut_dispatch_arenas start a (lower+1) M (Qz45f.declaration_base _ _ _ D) U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low & High).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & _ & Launch & _).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query)))as(Paid & Cr & Warm & _).
destruct Byte as[Kind|Kind].
{ pose proof(history_paid_fields start head a b L lower op Root (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_ & JL & BO & Arr & _).
exact(history_paid_dispatch_word (message_record msg) msg 176 addr input ctxt s0 k (lower+1) a b (w2n op) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Site E ltac:(lia) Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T
(readable_target_frame bs tx msg fence first pre a ev Eq Target) Jname Fields Reg (conj eq_refl eq_refl) WordIn ltac:(lia) ltac:(lia) ltac:(lia)).
}
pose proof(history_creation_ready input ctxt s0 k head a b L lower op D U P Root (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Warm Cr Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Ready.
destruct Bounds as(_ & JL & BO & Arr & _).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof T as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(proj2(proj1 Live) bs tx Bs Ts)as(Fields & TxRows & _).
refine(history_creation_dispatch_word (message_record msg) msg 176 addr root stack tail l input ctxt s0 k (lower+1) a b ev rec bs pl rows n bo arr tx log msg fence first buf (w2n op)
D Reg (conj eq_refl eq_refl) WordIn ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fetch U P Site Kind E ltac:(lia) Nest Xa Arena BufA Layout
(readable_target_frame bs tx msg fence first pre a ev Eq Target) Res Ready _ _ Jname Fields TxRows).
- rewrite !load_cell_word;exact(f_equal panSem.Word (proj1 Child)).
- intros h0 P0.
destruct(rebase_child_rows_to_runtime a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))
as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite A,(proj1 Child);apply load_cell_word|exact Ra].
Qed.
End History.
End Qz3560.

Module Qz3561.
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
Import HostMemory.
Import Qzd80 Qz18b7 Qz20d3 Qz2448 Qz265b Qzd77 Qz190f Qz14fd Qz13e3 Qz1b30 Qz207 Qz36a Qzd9f Qzfc5 Qz1bc3 Qz70 Qz2c4 Qz13b8 Qz1c59 Qz2ec8 Qz7ca Qz1928 Qz1c4a Qzf0e Qz1d0 Qza0 Qza1 Qz3300 Qz2b8d Qz3421 Qz3422 Qz3302 Qz2ea6 Qz3217 Qz2ea5 Qz2eec Qz2ec5 Qz304b Qz31a3 Qz30e2 Qz3050 Qz3052 Qz18bb Qz18c0 Qz1e3 Qzf Qz819 Qza12 Qz15 Qza01 Qz1a0 Qz2f3e Qz18b3 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz355e Qz355c Qz19b9 Qz2e75 Qz21cc Qzf20.
Section History.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem warm_destruct_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->

(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
warm_destruct bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Every.
destruct Bounds as(_ & JL & BO & _).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
pose proof(runtime_message_record a bs tx msg fence first owns R (Sub _ _ (or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:cache_clear_of (message_record msg) a).
{ intros wc it H p len [-> ->] c size Seg.
destruct(proj1 Storage)as(ws1 & other & Gaps & _ & H1 & _).
destruct(live_cache_unique a wc it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
refine(history_destruct_head (message_record msg) msg 176 addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l h
D U P Site Fetch E ltac:(lia) Layout (proj2(proj2(proj2 Links))) (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Jname (Fields ev rec Entry Fr Space) Bl End Ca Nest Xa Ptr BufA Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned) Storage
Reg Away (fun p len0 Q=>or_intror Q) (conj eq_refl eq_refl) WordIn ltac:(lia)).
Qed.
End History.
End Qz3561.

Module Qz3562.
Import Qzd44 Qz31a3.
Import Qz21cc.
Import Qzf20.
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
Import HostMemory.
Import Qz33e7 Qz3301 Qz2e80 Qz31ff.


Import Qz31d0.
Import Qz12c Qz45e Qz33e8 Qz33ea.
Import Qz2faa Qz18b7 Qz20af Qz20b0 Qzd77 Qzb Qz190f Qz14fd Qz13e3 Qz1b30 Qz200 Qz206 Qz207 Qz36a Qzd9f Qz1923 Qz70 Qz2c4 Qz13b8 Qz2ec8 Qz7ca Qz1928 Qz1c4a Qzf0e Qz1d0 Qza0 Qza1 Qz33f3 Qz2b8d Qz3302 Qz33eb Qz2ea6 Qz3217 Qz2ea5 Qz2ec5 Qz18bb Qz18c0 Qz1e3 Qzf Qz819 Qza12 Qz15 Qz352 Qz1a0 Qz18b3 Qz9b.
Import Qz1bc3 Qza01.
Import Qz3043 BBCopy Qzfc5.
Import Qz33f6 Qz3300 Qz30e2.
Import Qz3401 Qz2e9a Qz2448 Qz304b Qz3050 Qz3052 Qzd80 Qzf20 Qzd6c Qz307e Qz31d2 Qz26 Qz265b.
Import Qz3402 Qz47d Qz47c Qz474 Qz2ef Qz1e.
Import Qz136 Qz33c8 Qz3020.
Import Qz355a Qz19b9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz355b Qz2e75 Qzd81.

Import Qz355c.
Import Qz2faa Qz20af Qz1f71 Qz14fd Qz13e3 Qz200 Qz207 Qz136 Qzd9f Qz1923 Qz2eee Qz70 Qz2c4 Qz1928 Qz1d0 Qza1 Qz355d Qz2b8d Qz33c8 Qz3302 Qz2ea6 Qz2ea5 Qz3020 Qz18bb Qzf Qz819 Qza12 Qz15 Qz352 Qz1a0 Qz18b3 Qz9b.
Import Qz355e Qz355f Qz3560 Qz3561 Qz3559 Qz1e33 Qz32e0 Qz30e2 Qz3423 Qz33e6.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Theorem warm_all_dispatch input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
w2n sponge_frontier<=w2n bs ->receipt_root_query head msg owns ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
panSem.code start=guest_table ->payment_meter_origin head lower L ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
payment_seeds start lower ->mapped start ->digit_workspace_before start pl ->
w2n sponge_frontier<=w2n pl ->w2n pl<=w2n arr+128 ->
warm_dispatch_site bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Every Seeds M Digit Low PL.
destruct(raised_transaction_cut _ _ _ U P)as(Uplus & Pplus).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & Light & _).
pose proof Bounds as(_ & _ & _ & Arr & _).
refine(order_from_memory bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D M Site Digit PL Key Bounds _).
refine(order_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D M U P Site (N.le_trans _ _ _ Low PL) Arr Fuel Active _).
refine(warm_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light _ _).
- refine(warm_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Active Arr Sub _).
exact(warm_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D Uplus Pplus Site Seeds Bounds Query Key Active Sub).
- exact(warm_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Bounds Query Sub Active Every).
Qed.
End Regions.
End Qz3562.

Module Qz3563.
Import Qz11e9.
Import Qz331e Qz1210 Qz1723.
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
Import Qz2e9 Qz1f6b Qz1f69 Qz1f6a Qzd Qzb Qz197b Qz12dc Qz2d7 Qz136 Qz1b20 Qzd9f Qz2056 Qz120e Qz483 Qz1212 Qz1e Qzee9 Qz1af3 Qz95a Qz1af6 Qz30f Qz1d0 Qz3212 Qz18bb Qz1ba7 Qzf Qz1029 Qz1afe Qz1af0 Qz496 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qzf0e Qz308c Qz3072.
Import extra.
Import SourceSemantics.

Import Qzd80 Qz18b7 Qz1a70 Qzd77 Qz2d0 Qzef0 Qz2ec8 Qz307e Qz18d2 Qza01 Qz848.

Import Qz1978 Qz1b4f Qz1b50 Qz192b Qz1b51 Qz18bb Qzd81 Qza12 Qz819 Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz2ef Qz30f Qz1029 Qzb Qz12dc Qz12c Qz136 Qz9b Qz3c6 Qz1a0 Qzd.
Open Scope N_scope.
Import Qz192b Qz1aef Qzed Qz1c6 Qzd9f Qz2d7 Qz257 Qz1b4e.
Import Qz1b55 Qz1afe Qz1afd Qz496 Qz96 Qz248 Qz1b52.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).
Import Qz3345 Qz231f Qz18e.
Import Qz331e Qz3344 Qz3302 Qz1e3 Qz9b Qz331f Qz2068 Qz1ebd Qz377 Qz11e9 Qz1723 Qz18d2.
Section Body.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma message_success (pre en x z:state 64 HostMemory.HostMemory) child rec parent prev kind message rest site args body ls rt r:
mapped en ->empty_word en ->return_parent pre en child rec parent prev kind message rest ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
lreach (function_body guestFn_finish_child) en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
Qz1d0.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links call ->
(forall ev,active_child x ev ->frame_record ev ->~empty_merge_input call ev ->
history_parent_packet bs tx msg fence first x ev) ->
forall watch,contained_word msg 176 watch ->memory z watch=memory call watch.
Proof.
intros M EmptyEn (_ & _ & _ & _ & _ & _ & Low & Placed & High & Ev & Cur & Slot & _) Cover KeyGap Lex Here Enter call Body End R Packet watch Cell.
assert(Slot0:gas_cell en rec 0=panSem.Word parent)by(unfold gas_cell;rewrite(proj1 WORD_ADD_0);exact Slot).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
assert(Empty:empty_word x)by exact(reached_global_word _ _ _ _ _ (lreach_reached _ _ _ _ Lex)EmptyEn).
assert(Args:has_word x(strlit "child")child /\active_child x parent /\site=incorporate_success_call).
{ destruct(finish_incorporate_message_reach en x site args Lex Here)as[Arm|(ds & P & _ & Switch & _ & -> & Eq)].
- destruct(finish_incorporate_creation en x site args Lex Here Arm)as(sn & mid & ds & v & _ & _ & _ & _ & P & _ & Switch & _ & -> & Eq).
split;[|exact(conj(Switch rec parent Cur Slot0)Eq)].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child en ds P);exact Ev.
- split;[unfold has_word;rewrite(dispatch_child en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot0)Eq)]. }
destruct Args as(Ch & Actual & ->).
destruct Here as(_ & <-).
destruct(quiet_call_finishes_as_return x z (strlit "incorporate_child_on_success") _ body ls rt r (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
assert(Name:has_word call(strlit "child")child).
{ pose proof Enter as(vs & A & Lk & _);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & _).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:lookup_handles x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ exact(preserve_reservations_frame call x bs tx msg fence first eq_refl _
(runtime_table_restriction call bs tx msg fence first owns _ Cover (proj1(proj1 R)))). }
split.
- exact(receipt_lookup_indexes x _ _ _ _ _ _ _ _ _ _ _ _ Rx (caller_table_links_frame call x eq_refl (proj2 R)) KeyGap).
- split.
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 152 20 24 4)(or_introl eq_refl)).
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }

pose proof(proj1(proj1 R))as(hp & old & fresh & warm & L).
change(owned_rollback_layout call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Lim & _).
assert(Gap:w2n child+280<=w2n parent)by lia.

assert(Visit:reached incorporate_success_call x success call)by exact(reached_child _ _ _ _ _ _ (reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(classic(empty_merge_input call parent))as[Zero|Nonempty].
- change(w2n hp<=scratchStart)in Lim.
pose proof L as(_ & _ & _ & _ & _ & _ & MF & FH & _).
exact(proj2(proj1(empty_registered_merge call z parent rv Mx Actual Placed Zero Body))watch ltac:(unfold contained_word in Cell;lia)).
- refine(history_success_cells bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles (Packet parent Actual Placed Nonempty) L Cover Visit Body watch _).
left;left;left;right;right;left;exact Cell.
Qed.
End Body.
End Qz3563.

Module Qz3564.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd77 Qzd Qz190f Qz174c Qz17d2 Qz1935 Qz483 Qz1e Qz2ef Qz95a Qz30f Qz1d0 Qz3318 Qz3315 Qz1a95 Qz18bb Qzf Qz819 Qz1a0 Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.
Import Qz3557.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).

Local Abbreviation undo:=(function_body guestFn_state_restore).

Theorem warm_restore_word root:mapped entry ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns root ->
forall q args s body ls rt r z,reached root entry q s ->calls_here q(strlit "state_restore")args ->
Qz1d0.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call owns /\caller_table_links call ->
forall p,contained_word msg 176 p ->memory z p=memory call p.
Proof.
intros M Bounds Replay q args s body ls rt r z At Here Enter call Ev Flow Time (R & Links) p Cell.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
reflexivity.
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(_ & address & prior & Live & Floor).
destruct(restore_exit call z _ Ev)as(last & W & _ & ->).
destruct(payment_restore_iterations call last bs pl rows count bo arr tx log buf address msg fence first floor
Ms Links Bounds (rollback_live_p_live call bs pl rows count bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & _ & _ & Pass).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Fit & _) & _).
pose proof(message_journal_group call bs pl rows count bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior Live)as Group.
assert(Below:forall top,heap_ptr_at call top ->w2n fence+(w2n first-w2n fence)<=w2n top).
{ intros top Q;change(heap_ptr_at call hp)in H;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
assert(L:88<=w2n fence)by(pose proof(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & Bs & Tx0 & _);lia).
exact(proj2(Pass fence (w2n first-w2n fence) (fun _=>False)L ltac:(lia) Below Group)p
ltac:(unfold contained_word in *;lia)).
Qed.
End Writers.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qz12dc Qz2d0 Qz483 Qz1e Qz1977 Qz1c49 Qzeb Qz95a Qz1d0 Qz3212 Qz203b Qz18bb Qz142c Qzf Qz819 Qz6f Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Import SourceSemantics.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Lemma warm_retdata_word(x z:state 64 F) args body ls rt r watch:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n msg+176 ->empty_word x ->
Qz1d0.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z (strlit "set_retdata") args ->
G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Room Low Empty Enter call Body End Site R.
unfold payment_other_finish in Site.
assert(Rd:bool_decide(strlit "set_retdata"=strlit "set_retdata")=true)by(apply bool_decide_spec;reflexivity). rewrite Rd in Site.
destruct(Site R)as(ev & Active & Placed & Reuse).
assert(Before:forall a,a=watch ->w2n a+8<=w2n packet).
{ intros a ->;destruct(proj1(proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _ & TF & FM & _);lia. }
refine(proj2(registered_finish_retdata bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(fun a=>a=watch) x z args body ls rt r ev Mx Owned Room Before Active Placed Empty Enter _ Body End (proj1 R))watch eq_refl).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(Qz142c.retdata_arguments x _ body ls rt (proj1 Mx) Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(registered_buffer_read bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x)) ev len cap Mx Active Placed (Reuse Nonliteral) Cap NZ Fits).
Qed.

End Body.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qzd77 Qz47c Qz190f Qz12dc Qzd7d Qz1972 Qz17d0 Qz33d Qz2d0 Qz377 Qz483 Qz1e Qz2ef Qz30f Qz1d0 Qz3318 Qz3319 Qz3317 Qz2ea1 Qz2ea2 Qz3212 Qz2ea3 Qz18bb Qz1e3 Qzf Qz819 Qz1029 Qz15 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Import Qz331a.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.

Theorem warm_non_scratch initial (ep en:state 64 F) lower watch:
mapped initial ->reached Qz15.entry_call initial child_arm ep ->mapped ep ->
reached child_arm ep Qz33d.finish_body en ->
empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm ->
payment_publications ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ->
payment_finish_frames en bs tx msg fence first ->
contained_word msg 176 watch ->
history_four_calls bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch ->
history_other_calls bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)
Cell Four site f args x body ls rt o y Pick Lex Here Enter call Body End Time Kind Site R Same.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct(decide(f=strlit "state_restore"))as[->|Diff].
- split.
+ exact(history_child_restores ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+ exact(warm_restore_word ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R watch Cell).
- assert(Other:payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(payment_creation_at_finish en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx) Cur Active Creation Lex Here Enter)as(Ac & Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+ pose proof(entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(payment_other_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
initial site x body ls rt f args o y lower M0 (reached_trans _ _ _ _ _ _ Root Hit) Here Time Mx Owned Room
(reached_global_word _ _ _ _ _ At Empty) Enter Body End
(payment_publications_reach ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm body _ Inside All) Other R).
+ exact(Four site f args x body ls rt o y (finish_other_choices f Pick Kind Diff) Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End Qz3564.

Module Qz3565.
Import Qz70.
Import Qz1f71 Qzf58 Qz207.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd80 Qz18b7 Qzd77 Qz47c Qz47d Qzb Qz190f Qzd7d Qz33d Qz474 Qz1935 Qz206 Qz483 Qz1e Qz2c4 Qz2ef Qz1928 Qz1d0 Qza0 Qz3314 Qz3313 Qz3316 Qz32f6 Qz32f7 Qz3302 Qz2ea6 Qz3212 Qz30e2 Qz32e0 Qz18bb Qz18c0 Qzf Qz819 Qz18b3.
Import Qz3216 Qz3317 Qz2ea3 Qz377 Qz2d0 Qz1e3.
Import Qz331a Qz3318 Qz331b Qz2ea1 Qz331c Qz1d8a Qz1a9a Qz15 Qzd9f.
Import Qz331d Qz30f Qz1029.
Import Qza01 Qz331e Qz197b Qz136.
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
Import Parameters.
Import SourceSemantics.
Import Qzd80 Qz18b7 Qz1a82 Qz231f Qzd77 Qz12c Qz47c Qz47d Qzb Qz190f Qz477 Qz33d Qz474 Qz18e Qz206 Qz207 Qz36a Qz483 Qz70 Qz1e Qz2c4 Qz2ef Qz1928 Qz1d0 Qza0 Qz3313 Qz331f Qz3302 Qz3323 Qz2ea6 Qz3212 Qz2ea3 Qz3217 Qz2ea5 Qz308b Qz31a3 Qz30e2 Qz18bb Qz1e3 Qzf Qz819 Qz18b3.
Import Qz3324 Qz3325 Qz15 Qz45e Qzd7d.
Import Qz3327.
Import Qz3322 Qz2ec7 Qz1ba7 Qz1b21 Qz136.
Import Qz2ea1 Qz247e Qza14 Qz1a70 Qzf20 Qz9b Qzdfe Qzd9f Qzd.
Import Qz332d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Import Qz331f Qz3563 Qz3564 Qz3557 Qz3559 Qz19b9.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem warm_finish_arm start s lower sel:
mapped start ->reached Qz15.entry_call start driver s ->
(forall a,reached driver s frame_finish_select a ->creation_journal_names a log ->
payment_publications a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns frame_finish_select) ->
base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
(forall en,reached driver s Qz33d.finish_body en ->creation_journal_names en log ->
forall p,contained_word msg 176 p ->
history_code_accounts Qz33d.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start s lower sel ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
covered_reads dir (w2n arr+128) (w2n tx) sel x) ->
warm_child_site bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M0 Root Publish Addr Sponge Floor0 Arr Words M Room KeyBound Cover Bounds Storage Input Body Reads
a b At Done E Cut Origin (Ga & Sa) Live frames Head ep Epi Kind Path Arm Warm.
pose proof(proj1(proj1 Ga))as(h0 & os & fs & ws0 & Ptr & _ & Max & BL & TF & FM & MF & FH & _).
pose proof Bounds as(_ & _ & _ & ArrTx & _).
assert(Read:covered_reads dir (w2n arr+128) (w2n tx) sel a).
{ destruct Origin as(pre & Past & On & Tick & Same & Hist).
exact(covered_same _ _ _ _ pre a Same (Reads pre Hist On ltac:(lia))). }
refine(message_warm_order_frame ep b msg ltac:(pose proof(w2n_lt first);lia) _ Warm).
intros p Cell.
assert(Own:owns fence (w2n first-w2n fence))by exact(Cover _ _ (or_introl(or_intror(conj eq_refl eq_refl)))).
assert(WordIn:contained_word fence (w2n first-w2n fence) p)by(unfold contained_word in *;lia).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:payment_origin L s a lower).
{ destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
pose proof(covered_limit _ _ _ _ _ Read)as Keep.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds (proj2 Ga) Head Epi)
as(Links & Protected & Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_ & _ & _ & address & lo & prior & Low & State & Floor & Gap).
assert(Active:floored_live a bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)).
{ exists prior;split;[exact State|intros tab R;exact(N.le_trans _ _ _ Low (Floor tab R))]. }
exact(history_epilogue_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma (proj2 Ga) Bounds Head Epi
(history_replays_from_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep
(fun b len K=>Cover b len(or_introl K))
(frozen_replay_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma (proj2 Ga) Bounds Active (proj2(proj1 Ga)) Keep)) (proj1 Ga)). }
destruct(Input a b At Done E ltac:(lia) Here (conj Ga Sa) ep Epi Kind Arm Ge Read)as((pre & _ & _ & _ & Same & Bank & Seed) & Sites).
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max1 & _ & Tx & Fence & Msg & Fit & _).
change(w2n hp<=scratchStart)in Max1;unfold contained_word in Cell;lia. }
refine(history_child_word ep b p lower (mapped_preserved _ _ _ _ Epi Ma) ltac:(lia) Arm ltac:(lia) _).
intros en r z HereEn Edge Entry Run Flow Time.
assert(Gn:G en).
{ split;[exact(registered_message_frame ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry (proj1 Ge))|
exact(caller_table_links_frame ep en Entry (proj2 Ge))]. }
destruct(Sites en r z HereEn Edge Entry Run Flow Time Gn)as(Writers & Stack).
split;[|exact Stack].
pose proof(payment_finish_head start pre a ep en bs tx msg fence first (proj1 Ma) Same Bank Seed Epi Kind Entry Protected)as Frames.
pose proof(reached_trans _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:empty_word a)by(destruct Sa as(_ & _ & _ & _ & _ & _ & _ & Empty & _);exact Empty).
refine(history_finish_effects bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z r lower p
(path_mapped _ _ _ _ Ma ToEn) (reached_global_word _ _ _ _ _ ToEn Empty)
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Below Frames Writers _ Run Flow Time Gn).
assert(Restore:history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(history_epilogue_start bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma (proj2 Ga) Bounds Head (proj2(proj1 Ga)) Keep Epi)as Seed0.
pose proof Sa as(ev & rec & Fr & _ & _ & Act & _).
assert(Ae:active_child ep ev).
{ unfold active_child;rewrite (proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(history_start_operand bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(mapped_preserved _ _ _ _ Epi Ma) Bounds Seed0
(operand_heap_frame ep site call eq_refl (@child_restore_prefix HostMemory.HostMemory ep ev q site args (mapped_preserved _ _ _ _ Epi Ma) Ae Fr Hit Here0))). }
assert(Names:creation_journal_names a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(payment_publications_reach a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
frame_finish_select child_arm ep Path (Publish a At Names))as All.
refine(warm_non_scratch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower p M0 (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Path))
(mapped_preserved _ _ _ _ Epi Ma) HereEn (reached_global_word _ _ _ _ _ ToEn Empty)
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Cover Bounds Restore All Frames Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(lreach_reached _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(warm_retdata_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room
ltac:(unfold contained_word in Cell;lia) (reached_global_word _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToEn Reach) Empty)
Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+ exact(history_access_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o fence (w2n first-w2n fence) p Mx Own WordIn Below Enter Eval End Other Reg).
+ destruct(Body a b At Done E Cut Here (conj Ga Sa) ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success & Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")
by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
* assert(Create:history_creation_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower p).
{ refine(history_creation_from_code en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p
(path_mapped _ _ _ _ Ma ToEn) (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room
ltac:(unfold contained_word in Cell;lia) _).
refine(history_set_code_word start en lower Qz33d.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop owns p M0 Addr (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At ToEn))
Sponge Floor0 Arr ltac:(unfold contained_word in Cell;lia) (ex_intro _ fence(ex_intro _ _(conj Own WordIn))) Cover _).
intros wide Sub.
pose proof(creation_journal_reached frame_finish_select a _ en log (proj1 Ma) ltac:(split;reflexivity) ToEn Names)as Je.
refine(history_code_updates Qz33d.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop wide p (path_mapped _ _ _ _ Ma ToEn) (fun u l I=>Sub u l(Cover u l I)) Bounds Je
ltac:(split;reflexivity) Room fence _ (Sub _ _ Own) ltac:(lia) WordIn _).
intros more Next.
exact(Words en (reached_trans _ _ _ _ _ _ At ToEn) Je p Cell more (fun u l I=>Next u l(Sub u l I))). }
exact(Create site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
* pose proof(epilogue_trans pre a en(epilogue_frame pre a Same)
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as High.
destruct(selected_parent start pre ep en Bank Kind Entry High)
as(child & rec & parent & prev & tag & pm & rest & Chain).
refine(message_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
pre en x y child rec parent prev tag pm rest site args body ls rt o
(path_mapped _ _ _ _ Ma ToEn) (reached_global_word _ _ _ _ _ ToEn Empty) Chain
(fun u l I=>Cover u l(or_introl I)) ltac:(lia) Lex AtX Enter Eval End Reg _ p Cell).
exact(Success site args x body ls rt o y Lex AtX Enter Eval End Ty Reg).
Qed.
End Driver.
End Qz3565.

Module Qz3566.
Import Qz3555.
Import Qz3556.
Import Qz3310.
Import Qz334a.
Import Qz3390 Qz334d.
Import Qz3212 Qz2ea4.
Import Qz3349.
Import Qz3348 Qza14.
Import Qz332e.
Import Qz32e3.
Import Qzf0f.
Import Qz3391.
Import Qz2b8e Qz3350.
Import Qz118b.
Import Qz3392 Qz317b Qz21cc Qz145a Qz33c7.
Import Qz316f.
Import Qz33d8.
Import Qz33d7 Qz33d6 Qz33c9 Qz33ca.
Import Qz3169.
Import Qz2bae.
Import Qz30e3 Qz3351.
Import Qz33db Qz32da.
Import Qz33da.
Import Qz33d5.
Import Qz33d4 Qz432.
Import Qz33d2.
Import Qz33d1.
Import Qz33d0.
Import Qz33ce Qz33cf.
Import Qz33cd.
Import Qz31d1 Qz33dc Qz1966.
Import Qz3353.
Import Qz3307 Qz2bb0.
Import Qz3354.
Import Qz3357.
Import Qz33dd Qz13fa.
Import Qz2bb2.
Import Qz2ba5.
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
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz1a70 Qz265b Qz1f73 Qz2be Qzd77 Qzf1f Qzd Qzb Qz190f Qz150d Qz13e8 Qz45e Qz207 Qzd9f Qz26 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz2ef Qz7ca Qz1928 Qzda3 Qz1d0 Qz2e75 Qz30f0 Qz32e1 Qz33de Qz335e Qz3361 Qz2ea6 Qz2ea5 Qz3040 Qz32e0 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz312 Qz34c Qz782 Qz1e3 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz7b0 Qz18b3.
Import Qz270b Qz3206 Qz33df Qz3215 Qz3216 Qzd7d Qz1847.
Import Qz3043 Qzd81.
Import Qz30e2.
Import Qz33e4 Qz206.
Import Qz315a Qz3306 Qz2b8d Qz9b.
Import Qz33e8 Qz33e5 Qz33e6 Qz33e7.
Import Qz14fd Qza12 Qz3302 Qz3301 Qz19b9 Qz81c.
Import Qz33eb Qz3403.
Import Qz3300.
Import Qz3303.
Import Qz331f.
Import Qz2ea1.
Import Qz340a Qz334d Qz31a3.
Import Qz3405 Qz3327 Qz819 Qz33d.
Import Qz340b.
Import Qz3423 Qz3422.
Import Qz342d.
Import Qz3436.
Import Qz3447.
Import Qz2bb1 Qz3358 Qz3310 Qz32fb.
Import Qz3360 Qzc46 Qz1a0.
Import Qz3305.
Open Scope N_scope.
Import Qz2bc3 Qz2bc2 Qz3158 Qz2b8e Qz335c.
Local Opaque evaluate guest_table guestAst.

Import Qz338a Qz3362 Qz3217 Qz334f Qz338d Qz3448.
Import Qz338e.
Import Qz3173 Qz1cd5.
(* The driver needs the lower bound on each watched segment.
   A block-storage lookup is just one way to establish it. *)
Definition high_target_words (sys start finish:state 64 HostMemory.HostMemory) bs tx arr :=
forall q,target_clear sys bs tx arr q ->
forall c len,instance_segments q c len ->w2n arr+128<=w2n c ->
forall a,contained_word c len a ->memory finish a=memory start a.

Import Qz18ba Qz18c0 Qz176e Qz2ea6 Qz1574 Qz96 Qzf20 Qza0 Qz1a0 Qz1e.

Lemma payment_packet_published (last tailfin before:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation (stop:word 64) owns:
mapped last ->state_frame tailfin=state_frame last ->
w2n msg+176<=w2n reservation ->w2n reservation+96<=w2n stop ->
owns reservation (w2n stop-w2n reservation) ->
registered_heap last bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation (w2n stop-w2n reservation) ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop ->
runtime_registered_packet before bs pl rows n bo arr tx log buf ws dir floor reservation (w2n stop-w2n reservation).
Proof.
intros M End Room Size Owned R (_ & Dom & Byte & Write & Keys).
destruct(registered_message_frame last tailfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End R)as(Tables & Packet).
pose proof Tables as(hp & _ & _ & _ & H & _).
assert(Mt:mapped tailfin)by(change(mapped(state_frame tailfin));now rewrite End).
refine(packet_edits_keep_registration tailfin before bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first
owns reservation (w2n stop-w2n reservation) Mt Packet H _ (N.le_refl _) Tables Owned Room _ _ Dom Byte _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _ Outside;apply Write;intros i Small E;subst a.
rewrite frame_slot_offset in Outside by(pose proof(w2n_lt stop);lia);lia.
Qed.

Import Qz3558 Qz3559 Qz3562 Qz3565.
End Qz3566.

Module Qz3567.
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
Import Qzf Qzd Qzb Qz12c Qz96 Qz9b Qz1e Qz1a0 Qz1d0.
Import Qz3c6 Qz819 Qz81b Qz847 Qz81f Qz1c0 Qz1432 Qz1430.
Import Qz15fe Qz1601 Qz1602.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz1603 Qz10c4 Qz10c5 Qz160e Qz1661.

(* Keep list headers and their data, dropping the prior output packet.
   A 96-byte packet is neither a 24-byte header nor a multiple of 40. *)
Definition rebound_regions (R:word 64->N->Prop) (packet:word 64) b len:=
(R b len /\ len<>96) \/ (b=packet /\ len=96).

Lemma storage_packet_rebind {F}(s t:state 64 F) hp top R old packet:
storage_regions_inv s hp R old ->
w2n hp<=w2n packet ->w2n packet+96<=w2n top ->
heap_ptr_at t top ->aligned 3 top ->w2n top<=w2n heap_limit ->
(forall l,R l 24 ->forall a,contained_word l 24 a ->memory t a=memory s a) ->
storage_regions_inv t top (rebound_regions R packet) packet.
Proof.
intros (Below & Data & Apart & Formed & Old & _) New Fit Ptr Al Lim Keep.
assert(Low:88<=w2n packet)by(destruct(Below old 96 Old)as(L & _ & H);lia).
assert(Word:w2n top<dimword 64)by apply w2n_lt.
assert(Lists:forall l,R l 24 ->exists d u c,separated_builder_list t packet l d u c 40 /\R d(c*40)).
{ intros l Hl.
destruct(Formed l Hl)as(d & u & c & List).
pose proof(Data l d u c Hl List)as Hd.
destruct(Below l 24 Hl)as(_ & _ & L).
destruct(Below d _ Hd)as(_ & _ & B).
destruct(sep_list_kept s t old l d u c ltac:(lia)
(fun i I=>Keep l Hl _ (header_contained l i I ltac:(lia))) List)as(V & U & C & W & Gap & _).
exists d,u,c;split;[|exact Hd].
refine(conj V(conj U(conj C(conj W(conj Gap _))))).
unfold separate_from_output;lia. }
unfold storage_regions_inv.
refine(conj _ (conj _ (conj _ (conj _ _)))).
- intros b len [(H & _)|(-> & ->)];[destruct(Below b len H)as(A & B & C)|];lia.
- intros l d u c [(H & _)|(_ & Bad)] List;[|discriminate].
destruct(Lists l H)as(base & used & slots & (V & _) & D).
destruct List as(V0 & _ & _ & _ & _ & _ & _ & Width).
destruct(Below base _ D)as(_ & _ & End).
pose proof(w2n_lt heap_limit)as Max.
destruct(vector_words_unique t l base used slots d u c V V0 ltac:(lia) ltac:(lia))as(-> & ->).
left;split;[exact D|lia].
- intros b k c j [(B & _)|(-> & ->)] [(C & _)|(-> & ->)].
+ exact(Apart b k c j B C).
+ right;left;destruct(Below b k B)as(_ & _ & L);lia.
+ right;right;destruct(Below c j C)as(_ & _ & L);lia.
+ left;auto.
- intros l [(H & _)|(_ & Bad)];[|discriminate].
destruct(Lists l H)as(d & u & c & List & _);exists d,u,c;exact List.
- exact(conj(or_intror(conj eq_refl eq_refl))(conj Ptr(conj Al Lim))).
Qed.
End Qz3567.

Module Qz3568.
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
Import Qzf Qzd Qzb Qz12c Qz96 Qz9b Qz1e Qz1a0 Qz1d0.
Import Qz3c6 Qz819 Qz81b Qz847 Qz81f Qz1c0 Qz1432 Qz1430.
Import Qz15fe Qz1601 Qz1602.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz1603 Qz10c4 Qz10c5 Qz160e Qz1661.


Import Qz3567 Qz1607 Qze6a Qza12.

(* The directory can point to storage records whose tables and vector
   headers survive the two system calls. Use just those cells as a frame. *)
Definition registry_cells (rows:word 64->table_instance->Prop) (R:word 64->N->Prop) (a:word 64):=
(exists l,R l 24 /\contained_word l 24 a) \/
(exists ad r,rows ad r /\(a=ad \/exists c k,instance_segments r c k /\contained_word c k a)).

Theorem rebind_registry {F}(s t:state 64 F) hp top rows R old packet (X:word 64->N->Prop):
group_builder_inv s hp rows R old ->
w2n hp<=w2n packet ->w2n packet+96<=w2n top ->
heap_ptr_at t top ->aligned 3 top ->w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,registry_cells rows R a ->memory t a=memory s a) ->
x_separated X top rows (rebound_regions R packet) ->
xgroup_inv X t t top rows (rebound_regions R packet) packet.
Proof.
intros ((Rows & Pairs) & Regions) New Fit Ptr Al Lim Dom Byte Keep Sep.
refine(conj (conj _ (conj Sep _)) _).
- assert(Old:group_state t hp rows R).
{ split;[|exact Pairs].
intros ad r H.
destruct(Rows ad r H)as(Name & In & (Width & Row & Apart & Owned) & Rest).
assert(Same:forall c k a,instance_segments r c k ->contained_word c k a ->memory t a=memory s a).
{ intros c k a Part Cell;apply Keep;right;exists ad,r;split;[exact H|right;exists c,k;auto]. }
split;[rewrite Keep;[exact Name|right;exists ad,r;auto]|].
split;[now rewrite Dom|split;[|exact Rest]].
exact(conj Width(conj(truncate_row_segments s t hp r Row Dom Byte Same)
(conj Apart(owned_terminal_segments s t hp r _ _ Row Dom Same Owned)))). }
refine(group_state_step t t hp top rows R _ Old ltac:(lia) eq_refl eq_refl (fun a _ _=>eq_refl) _ _).
+ intros b len [(H & _)|(-> & _)];auto.
+ intros l H;left;split;[exact H|discriminate].
- intros b len a H W;reflexivity.
- refine(storage_packet_rebind s t hp top R old packet Regions New Fit Ptr Al Lim _).
intros l H a Cell;apply Keep;left;exists l;auto.
Qed.
End Qz3568.

Module Qz3569.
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
Import Qzf Qzd Qzb Qz12c Qz96 Qz9b Qz1e Qz1a0 Qz1d0.
Import Qz3c6 Qz819 Qz81b Qz847 Qz81f Qz1c0 Qz1432 Qz1430.
Import Qz15fe Qz1601 Qz1602.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz1603 Qz10c4 Qz10c5 Qz160e Qz1661.


Import Qz3567 Qz1607 Qze6a Qza12.


Import Qz3568 Qz197e Qzf20 Qz2135 Qz1210 Qzd81 Qzc45 Qza0c Qz819 Qz15fe.
Import lemmas.
Import ListNotations.

Definition registry_segments (rows:word 64->table_instance->Prop) (R:word 64->N->Prop) p len :=
(R p len /\len<>96) \/
exists ad r,rows ad r /\((p=ad /\len=24) \/instance_segments r p len).

Lemma registry_cell_segment rows R a:
registry_cells rows R a ->exists p len,registry_segments rows R p len /\contained_word p len a.
Proof.
intros[(l & H & C)|(ad & r & H & [->|(p & len & Part & C)])].
- exists l,24;split;[left;split;[exact H|discriminate]|exact C].
- exists ad,24;split;[right;exists ad,r;auto|unfold contained_word;lia].
- exists p,len;split;[right;exists ad,r;auto|exact C].
Qed.

Lemma registry_span {F} X (origin s:state 64 F) hp rows R out:
xgroup_inv X origin s hp rows R out ->
forall p len,registry_segments rows R p len ->
88<=w2n p /\24<=len /\w2n p+len<=w2n hp /\forall c k,X c k ->segment_apart c k p len.
Proof.
intros(((Rows & _) & Sep & _) & Below & _) p len [(H & Ne)|(ad & r & H & Case)].
- destruct(Below p len H)as(A & B & C);refine(conj A(conj B(conj C _))).
intros c k O;destruct(Sep c k O)as(_ & _ & _ & Clear & _);exact(Clear p len H).
- destruct(Rows ad r H)as(_ & _ & (_ & Tr & _) & _ & A & End).
destruct Case as[(-> & ->)|Part].
+ refine(conj A(conj (N.le_refl _) (conj End _))).
intros c k O;destruct(Sep c k O)as(_ & _ & _ & _ & Clear);exact(proj2(Clear ad r H)).
+ destruct(row_segment_bounds s hp r p len Tr Part)as(L & W & B).
refine(conj L(conj W(conj B _))).
intros c k O;destruct(Sep c k O)as(_ & _ & _ & _ & Clear);exact(proj1(Clear ad r H)p len Part).
Qed.

(* Word coverage suffices even for an unaligned intersection. *)
Lemma covered_segment_clear (p c:word 64) len k:
8<=len ->0<k ->
(forall a,contained_word p len a ->segment_apart a 8 c k) ->
segment_apart p len c k.
Proof.
unfold contained_word,segment_apart;intros W K Clear.
destruct(N.le_gt_cases (w2n c)(w2n p)).
- specialize(Clear p ltac:(lia));lia.
- set(i:=N.min (w2n c)(w2n p+len-8)).
assert(E:w2n(n2w i:word 64)=i).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt c);lia]. }
specialize(Clear (n2w i) ltac:(rewrite E;unfold i;lia)).
rewrite E in Clear;unfold i in Clear;lia.
Qed.

Import Qz14fc Qz19e7 Qz143e Qz1665.

Definition scan_private {F}(s:state 64 F) hp tab rows R X p len :=
registry_segments rows R p len \/
directory_table_piece s hp tab 20 24 (prot_regions rows R X) p len.

Lemma scan_private_span {F} X (origin s:state 64 F) hp rows R out tab:
xgroup_inv X origin s hp rows R out ->
accounts_inv s hp tab rows R X ->
forall p len,scan_private s hp tab rows R X p len ->
88<=w2n p /\24<=len /\w2n p+len<=w2n hp /\forall c k,X c k ->segment_apart c k p len.
Proof.
intros Group (_ & Floor & Accounts) p len [J|J];assert(88<=sourceBase)by(vm_compute;discriminate).
- exact(registry_span X origin s hp rows R out Group p len J).
- assert(Away:forall c k,X c k ->segment_apart c k p len).
{ intros c k O;destruct(account_table_piece_apart s hp tab (prot_regions rows R X) (acc_vals rows)
(prot_regions rows R X) p len c k Accounts J (or_intror(or_introl O)));[now right|now left]. }
destruct J as(ks & ns & ord & pos & cap & Layout & End & Min & _ & Sep & Piece).
pose proof(Qz143e.table_segments_fit s _ _ _ _ _ _ _ _ hp Layout End p len Piece)as Fit.
destruct Layout as((Tn & No & _) & Tk & Kn & _).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat split;try assumption;lia.
Qed.

Lemma scan_private_runtime {F} X (origin s:state 64 F) hp rows R out tab bs tx msg fence first owns:
xgroup_inv X origin s hp rows R out ->
accounts_inv s hp tab rows R X ->
runtime_tables_owning s bs tx msg fence first owns ->
covers_runtime_lookup s bs tx msg owns X ->
runtime_tables_owning s bs tx msg fence first (scan_private s hp tab rows R X).
Proof.
intros Group Accounts (h & old & fresh & warm & Ptr & A & Lim & BL & TL & MF & Ff & Fh & B & T & O & F0 & W & G & ND & _) Cover.
pose proof Group as(_ & _ & _ & _ & _ & _ & H & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H);subst h.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros p len J;destruct(scan_private_span X origin s hp rows R out tab Group Accounts p len J)as(L & K & U & _);auto]].
split;[|exact(proj2 G)].
intros r I;pose proof(proj1(proj1 G r I))as Ready;split;[exact Ready|].
intros c k p len J Part.
destruct(scan_private_span X origin s hp rows R out tab Group Accounts c k J)as(_ & Width & _ & Away).
assert(Wide:8<=len).
{ destruct Ready as(_ & _ & Stride & _).
destruct Part as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];nia. }
assert(Disjoint:segment_apart p len c k).
{ apply covered_segment_clear;[exact Wide|lia|].
intros a Cell.
destruct(Cover hp old fresh warm Ptr O F0 W G a
(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ p(ex_intro _ len(conj I(conj Part Cell)))))))))
as(b & n & D & Fit).
specialize(Away b n D);unfold contained_word in Fit;unfold segment_apart in *;lia. }
unfold segment_apart in *;tauto.
Qed.

Definition avoids_scan (P:word 64->N->Prop) (c:word 64) k:=
forall p n,P p n ->segment_apart c k p n.
End Qz3569.

Module Qz356a.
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
Import Qzf Qzd Qzb Qz12c Qz96 Qz9b Qz1e Qz1a0 Qz1d0.
Import Qz3c6 Qz819 Qz81b Qz847 Qz81f Qz1c0 Qz1432 Qz1430.
Import Qz15fe Qz1601 Qz1602.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz1603 Qz10c4 Qz10c5 Qz160e Qz1661.


Import Qz3567 Qz1607 Qze6a Qza12.


Import Qz3568 Qz19e8 Qz1505 Qz14d4 Qz1509.

(* An old reservation may be sliced. New allocations only need to
   start above the earlier heap and miss the new output packet. *)
Definition registry_reservations (old X:word 64->N->Prop) (hp top packet:word 64):=
forall b n,X b n ->
88<=w2n b /\24<=n /\w2n b+n<=w2n top /\segment_apart b n packet 96 /\
(w2n hp<=w2n b \/exists c k,old c k /\w2n c<=w2n b /\w2n b+n<=w2n c+k).

Import Qz3569.
Lemma registry_rebind_separated {F}(origin s:state 64 F) old hp top rows R out packet X (dir:word 64):
xgroup_inv old origin s hp rows R out ->registry_reservations (avoids_scan(scan_private s hp dir rows R old)) X hp top packet ->
x_separated X top rows (rebound_regions R packet).
Proof.
intros (((Rows & _) & Sep & _) & Below & _) Reserve b n Own.
destruct(Reserve b n Own)as(L & Size & Hi & Packet & Class).
refine(conj L(conj Size(conj Hi _))).
destruct Class as[New|(c & k & Prior & Lo & End)].
- split.
+ intros p len [(H & _)|(-> & ->)];[|exact Packet].
right;destruct(Below p len H)as(_ & _ & Bound);lia.
+ intros ad r H.
destruct(Rows ad r H)as(_ & _ & (_ & Row & _) & _ & _ & Bound).
split;[|right;lia].
intros p len Part;right;pose proof(row_segments_below s hp r p len Row Part);lia.
- split.
+ intros p len [(H & Ne)|(-> & ->)];[|exact Packet].
specialize(Prior p len (or_introl(or_introl(conj H Ne))));unfold segment_apart in *;lia.
+ intros ad r H;split.
* intros p len Part;specialize(Prior p len (or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_intror Part))))))).
unfold segment_apart in *;lia.
* specialize(Prior ad 24 (or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_introl(conj eq_refl eq_refl)))))))).
unfold segment_apart in *;lia.
Qed.

Lemma registry_rebind_private {F}(origin s:state 64 F) old hp rows R out packet
records zones records0 zones0:
xgroup_inv old origin s hp rows R out ->
private_storage_apart rows R records0 zones0 ->
(forall ad,records ad ->records0 ad \/w2n hp<=w2n ad) ->
(forall b len,catalog_regions records zones b len ->catalog_regions records0 zones0 b len \/w2n hp<=w2n b) ->
outside_catalog records zones packet 96 ->
private_storage_apart rows (rebound_regions R packet) records zones.
Proof.
intros (((Rows & _) & _) & Below & _) Private Ads Zones (Packet & Apart) c k Piece.
assert(Old:R c k \/(exists ad r,rows ad r /\instance_segments r c k) \/ (c=packet /\k=96)).
{ destruct Piece as[[(H & _)|Same]|Seg];auto. }
destruct Old as[H|[H|(-> & ->)]].
- destruct(Private c k (or_introl H))as(A & Z).
destruct(Below c k H)as(_ & _ & End).
split.
+ intros ad R0;destruct(Ads ad R0)as[K|K];[exact(A ad K)|right;lia].
+ intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- destruct(Private c k (or_intror H))as(A & Z).
destruct H as(ad & r & Member & Seg).
destruct(Rows ad r Member)as(_ & _ & (_ & Row & _) & _).
pose proof(row_segments_below s hp r c k Row Seg)as End.
split.
+ intros a R0;destruct(Ads a R0)as[K|K];[exact(A a K)|right;lia].
+ intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- split;[exact Packet|].
intros b len (ad & i & Key & Zone);exact(Apart ad i b len Key Zone).
Qed.
End Qz356a.

Module Qz356b.
Import Qz819 Qz1661 Qz1a28.
Import Qz1935.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import Qz3393 Qz2ba5 Qz3307 Qz1cd5 Qz30e3 Qz14fc Qz1565 Qz14fd Qz1666 Qz19ec Qz19e7 Qz1665 Qz1662 Qza12 Qz1a0 Qz1d0 Qza0.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3567 Qz356a Qz143e Qz3569.

Lemma accounts_rebind (s t:S) hp top dir registry R old packet X:
accounts_inv s hp dir registry R old ->
registry_reservations (avoids_scan(scan_private s hp dir registry R old)) X hp top packet ->
w2n hp<=w2n packet ->w2n packet+96<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord dir) ->
(forall c k,directory_table_piece s hp dir 20 24 (prot_regions registry R old) c k ->
forall a,contained_word c k a ->memory t a=memory s a) ->
accounts_inv t top dir registry (rebound_regions R packet) X.
Proof.
intros(_ & Low & A) Reserve New Fit Dom Byte Name Keep.
destruct(accounts_at_intro _ _ _ _ _ A)as(ks & ns & ord & half & AT).
refine(conj Name(conj Low (accounts_at_elim _ _ _ _ _ ks ns ord half _))).
refine(accounts_at_frame s t hp top dir _ _ _ _ ks ns ord half AT ltac:(lia) Dom Byte _ _ (fun _ V=>V)).
- intros c k a Part Word.
exact(Keep c k (accounts_at_table_piece s hp dir _ _ ks ns ord half c k AT Part) a Word).
- apply separated_from_parts;intros p len Own c k Seg.
pose proof(accounts_at_table_piece s hp dir _ _ ks ns ord half c k AT Seg)as Piece.
assert(End:w2n c+k<=w2n hp).
{ destruct Piece as(keys & nodes & order & pos & cap & Layout & Bound & _ & _ & _ & Part).
exact(table_segments_fit s _ _ _ _ _ _ _ _ hp Layout Bound c k Part). }
destruct Own as[[(Private & _)|(-> & ->)]|[Held|Member]].
+ exact(account_table_piece_apart _ _ _ _ _ _ _ _ _ _ A Piece (or_introl Private)).
+ left;lia.
+ destruct(Reserve p len Held)as(_ & _ & _ & _ & [Fresh|(b & n & Prev & Start & Stop)]).
* left;lia.
* pose proof(Prev c k(or_intror Piece))as Apart.
unfold segment_apart in *;lia.
+ exact(account_table_piece_apart _ _ _ _ _ _ _ _ _ _ A Piece (or_intror(or_intror Member))).
Qed.
End Qz356b.

Module Qz356c.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz3569 Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

(* Only the original directory, list headers and table words must be
   carried across the prior merge and the subsequent driver. *)
End Qz356c.

Module Qz356d.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

Import Qz3569 Qz356c.

Import Qz1583 Qz257 Qz13fa Qz143c Qz17e0 Qz209 Qza0.

Local Example history_keeps_directory:
keeps_key(strlit "bal_accounts")after_builder_name body=true.
Proof. vm_compute;reflexivity. Qed.
End Qz356d.

Module Qz356e.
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
Import Qzf Qzd Qzb Qz12c Qz96 Qz9b Qz1e Qz1a0 Qz1d0.
Import Qz3c6 Qz819 Qz81b Qz847 Qz81f Qz1c0 Qz1432 Qz1430.
Import Qz15fe Qz1601 Qz1602.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz1603 Qz10c4 Qz10c5 Qz160e Qz1661.


Import Qz3567 Qz1607 Qze6a Qza12.


Import Qz3568 Qz197e Qzf20 Qz2135 Qz1210 Qzd81 Qzc45 Qza0c.
Import ListNotations.

Import Qz2ba4 Qz3569 Qz1665.
Import Qz2b83 Qz2b84.
Import Qz144c.
Import SourceSemantics.
Import Qz19ba Qz3ce Qz19bb Qz1866 Qz1812 Qz150d Qz157b Qz1dd Qz15 Qz2ef Qz1e3 Qz7ca Qz1e2 Qzc8f Qz208 Qza0 Qz1754 Qz1755 Qz1757.
Import Qz19bc Qzcf9 Qzd73 Qzcf0 Qz1865 Qza01 Qzc44 Qz1839 Qz1db Qz15ac Qz17fa.
Import Qz19bd Qz10f8 Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz50a Qz351 Qz114a Qz9c9 Qz24e Qz30c Qzc7 Qz822 Qza16.
Import Qz19bf Qza14 Qze0d Qz45f Qz26.
Import Qz19c0 Qz81e.
Import Qz1513 Qz7b0 Qz7b1.
Import Qz7f8 Qza1 Qza2 Qz19c4 Qz7f7 Qz7b2.
Import Qz19c5 Qz145a Qzf0f Qz80b Qz84d Qz1bd Qz848.
Import Qz19c6 Qz15d7 Qz15d9.
Import Qz505.
Import extra.
Import Qz8a Qzb0 Qz8e Qz2e9 Qz9c Qz19b Qz3cf Qzc0 Qz197 Qz9d.
Import Qz209 Qz7d2 Qz7d8 Qz7d6 Qz7ad.
Import Qz7da Qz7d9.
Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz5bd Qz19f Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz55b.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.

Import Qz22.
Import Qz83a Qz82b Qz839.
Import Qz823.
Import Qz9a4 Qz9a6 Qz846 Qz545 Qzc4 Qz202.
Import Qz1cb.
Import Qz19c7 Qz9a7 Qzd7b Qz15cf Qz172d Qz89e Qz257 Qz9af Qz9fa Qzc42.
Import Qz19c8 Qz118b Qz1ef8 Qz2a34.
Import Qz2ab6 Qz1aa4 Qz15fd Qz2ab7.
Import Qz2ab8 Qz1aa8 Qz2ab9 Qz26d5 Qz1a69.
Import Qz2aba Qz2abb Qz1734 Qz1a57 Qz19cd Qzd8d.
Import Qz2aa8 Qz2689 Qz1a28 Qz1a3e Qz268c.
Import Qz2abc Qz2abe Qz166b.
Import Qz1773 Qz2ba3 Qz15d3 Qzd80 Qzd7d Qzd77 Qz15af.
Import Qz116e.
Import Qz265b.
Import Qz156a.
End Qz356e.

Module Qz356f.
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
Import Qzf Qzd Qzb Qz12c Qz96 Qz9b Qz1e Qz1a0 Qz1d0.
Import Qz3c6 Qz819 Qz81b Qz847 Qz81f Qz1c0 Qz1432 Qz1430.
Import Qz15fe Qz1601 Qz1602.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz1603 Qz10c4 Qz10c5 Qz160e Qz1661.


Import Qz3567 Qz1607 Qze6a Qza12.


Import Qz3568 Qz197e Qzf20 Qz2135 Qz1210 Qzd81 Qzc45 Qza0c Qz819 Qz15fe.
Import lemmas.
Import ListNotations.

Import Qz3569 Qz13f3 Qza0 Qz166b Qz19e7 Qz1665 Qz14fc.


Lemma registry_through_mark {F} X (origin last en z finish sys:state 64 F) hp rows R packet tab (h:word 64):
xgroup_inv X origin last hp rows R packet ->
accounts_inv last hp tab rows R X ->
state_frame en=state_frame last ->
owns_kept (scan_private last hp tab rows R X) en z ->
state_frame sys=state_frame finish ->w2n hp<=w2n h ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory finish a=memory z a) ->
owns_kept (scan_private last hp tab rows R X) last sys.
Proof.
intros Group Accounts E Keep S Le Mark p len a Part W.
destruct(scan_private_span X origin last hp rows R packet tab Group Accounts p len Part)as(_ & _ & End & _).
transitivity(memory finish a);[exact(f_equal(fun x=>memory x a)S)|].
rewrite Mark;[|unfold contained_word in W;lia|].
2: { intros Eq;subst a.
destruct Group as(((Rows & _) & _) & Below & _ & Sep & _ & Out & _).
destruct(Below packet 96 Out)as(_ & _ & Bound).
pose proof(frame_slot_offset packet 40 ltac:(pose proof(w2n_lt hp);lia))as Off.
unfold contained_word in W.
destruct Part as[[(L & Ne)|(ad & r & H & Case)]|Table].
- destruct(Sep packet 96 p len Out L)as[(_ & Eq)|Apart];[congruence|unfold segment_apart in Apart;lia].
- destruct(Rows ad r H)as(_ & _ & (_ & _ & Clear & _) & Free & _).
destruct Case as[(-> & ->)|Part].
+ specialize(Free packet 96 Out);unfold outside_bytes in Free;lia.
+ specialize(Clear packet 96 p len Out Part);unfold segment_apart in Clear;lia.
- pose proof(account_table_piece_apart last hp tab (prot_regions rows R X) (acc_vals rows)
(prot_regions rows R X) p len packet 96 (proj2(proj2 Accounts)) Table (or_introl Out))as Apart.
unfold segment_apart in Apart;lia. }
rewrite(Keep p len a Part W);exact(f_equal(fun x=>memory x a)E).
Qed.
End Qz356f.

Module Qz3570.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qz1cd5 Qz84d Qz19c8 Qzc45 Qz3179 Qz2bae Qz317a Qz3169 Qzf Qza12 Qza0c.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A prior inner is separate from the block rows even after read-mark
   relocation. A writer may use the snapshot at its own entry. *)
Import Qz317b Qz1839 Qz819 Qz166b Qza01.

(* A target is used only for its footprint. Place the 24-byte order
   segment over a requested word and fit the other three segments
   inside one reserved 96-byte buffer. *)
Definition scan_window (base pos:word 64):table_instance:=
{|table_address:=base;table_bytes:=8;table_lanes:=1;
table_arrays_at:={|array_keys:=base;array_nodes:=base;array_order:=pos;array_half:=1|}|}.

Lemma scan_window_cover (P:word 64->N->Prop) (tx:word 64):
(forall p n,P p n ->24<=n /\w2n p+n<=w2n tx) ->
(exists base n,P base n /\96<=n) ->
forall p n a,P p n ->contained_word p n a ->
exists q, (forall c k,instance_segments q c k ->24<=k /\
exists b len,P b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len) /\
exists c k,instance_segments q c k /\contained_word c k a.
Proof.
intros Bounds (base & size & Buf & Big) p n a Piece W.
destruct(Bounds p n Piece)as(Min & Upper).
set(i:=N.min (w2n a)(w2n p+n-24)).
set(pos:=n2w i:word 64).
assert(H:w2n pos=i).
{ unfold pos;rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt a);lia]. }
unfold contained_word in W.
exists(scan_window base pos);split.
- intros c k Case.
change((c=base /\k=88) \/ (c=base /\k=24) \/ (c=base /\k=96) \/ (c=pos /\k=24))in Case.
destruct Case as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];split;try lia.
+ exists base,size;repeat split;try assumption;lia.
+ exists base,size;repeat split;try assumption;lia.
+ exists base,size;repeat split;try assumption;lia.
+ exists p,n;unfold i in *;repeat split;try assumption;lia.
- exists pos,24;split;[right;right;right;split;reflexivity|].
unfold contained_word;unfold i in *;lia.
Qed.
Definition clear_scan (sys:S) bs (tx arr:word 64) (P:word 64->N->Prop) :=
(forall c len,P c len ->
w2n arr+128<=w2n c /\24<=len /\w2n c+len<=w2n tx) /\
(exists base n,P base n /\96<=n) /\
(exists w prev,live_cache sys w prev /\forall b k c len,instance_segments prev b k ->P c len ->segment_apart b k c len) /\
(forall u,account_snapshot sys u bs tx ->
forall hp old,List.Forall2(represents_block_row u bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready u hp r) ->
forall r,List.In r old ->forall b k c len,instance_segments r b k ->P c len ->segment_apart b k c len).

Theorem clear_scan_kept (sys s t:S) bs tx arr P:
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
clear_scan sys bs tx arr P ->
(forall q,target_clear sys bs tx arr q ->
forall c k,instance_segments q c k ->w2n arr+128<=w2n c ->
forall a,contained_word c k a ->memory t a=memory s a) ->
owns_kept P s t.
Proof.
intros Floor Key (Bounds & Buffer & (w & prev & Cache & Gap) & Rows) Keep p n a Piece W.
destruct(scan_window_cover P tx (fun b len J=>proj2(Bounds b len J)) Buffer p n a Piece W)
as(q & Cover & c & k & Seg & Cell).
assert(Limits:forall b len,instance_segments q b len ->
w2n arr+128<=w2n b /\24<=len /\w2n b+len<=w2n tx).
{ intros b len Part;destruct(Cover b len Part)as(Size & d & m & D & L & R).
specialize(Bounds d m D);lia. }
refine(Keep q _ c k Seg (proj1(Limits c k Seg)) a Cell).
split;[intros b len Part;specialize(Limits b len Part);lia|].
split.
- intros b len d m (-> & ->) Part;left;unfold receipt_region_size;specialize(Limits d m Part);lia.
- split.
+ exists w,prev;split;[exact Cache|].
intros b len d m B Part;destruct(Cover d m Part)as(_ & e & l & E & L & R).
specialize(Gap b len e l B E);unfold segment_apart in *;lia.
+ intros u Step hp old O Ready r I b len d m B Part.
destruct(Cover d m Part)as(_ & e & l & E & L & R).
specialize(Rows u Step hp old O Ready r I b len e l B E);unfold segment_apart in *;lia.
Qed.
End Qz3570.

Module Qz3571.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Qz33a5 Qz317a Qz3169 Qz19c8 Qz19c5 Qza01 Qz1839 Qzc42 Qz819 Qza12 Qz12c Qz96 Qz166b.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3570 Qz3569 Qz1661 Qz1665 Qz19ec Qz1666 Qz26ad Qz2bae Qz1cd5 Qza0c Qz3c6 Qz9b Qz84d.
End Qz3571.

Module Qz3572.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Qz33a5 Qz317a Qz3169 Qz19c8 Qz19c5 Qza01 Qz1839 Qzc42 Qz819 Qza12 Qz12c Qz96 Qz166b.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3570 Qz3569 Qz1661 Qz1665 Qz19ec Qz1666 Qz26ad Qz2bae Qz1cd5 Qza0c Qz3c6 Qz9b Qz84d.

Import Qz317b Qz2ba6.
Import finite_map.

(* The index arrays may have moved after the packet was allocated.
   Use their actual segment bounds, including at the later snapshot. *)
Theorem saved_index_clear (last z sys:S) bs arr tx packet hp h0 previous prior oldOwn oldTx world item ws ix:
instance_ready last hp ix ->
w2n arr+128<=w2n(table_address ix) ->
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->
top_state z h0 oldOwn bs oldTx arr previous prior ->
oldOwn packet 96 ->
(forall b k,instance_segments ix b k ->oldOwn b k) ->
live_cache last ws item ->live_cache sys world item ->
(forall v q,live_cache last v q ->forall b len c k,
instance_segments ix b len ->instance_segments q c k ->w2n bs<w2n c+k ->
segment_apart b len c k) ->
(forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
target_clear sys bs tx arr ix.
Proof.
intros R Floor Order KeyBound Before Age Upper Top Packet Inc Start Live Cache Write.
assert(Span:forall c len,instance_segments ix c len ->
w2n arr+128<=w2n c /\24<=len /\w2n c+len<=w2n tx).
{ intros c len Part.
destruct(instance_span last hp ix c len R Part)as(A & C).
destruct R as(Base & _ & Stride & Contents).
pose proof(table_contents_segments last hp _ _ _ _ Contents Base Stride c len Part)as(_ & B & _);lia. }
split;[intros c len Part;specialize(Span c len Part);lia|].
split.
- intros b len d m (-> & ->) Part;left;unfold receipt_region_size;specialize(Span d m Part);lia.
- split.
+ exists world,item;split;[exact Live|].
intros b k c len Seg Part.
destruct(N.lt_ge_cases (w2n bs)(w2n b+k))as[High|Low].
* specialize(Cache ws item Start c len b k Part Seg High);unfold segment_apart in *;lia.
* left;specialize(Span c len Part);lia.
+ intros build FromSys ht old Table Fresh r I b k c len Seg Part.
pose proof Top as(_ & _ & _ & _ & _ & Rows & _ & Ready & (Group & _) & _ & Gap & Bounds & _ & Key & _).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h0)as Cap.
assert(Slots:forall i,i<=72 ->gas_cell sys bs i=gas_cell z bs i).
{ intros i Bound;unfold gas_cell;apply Write.
- rewrite frame_slot_offset by lia;lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Kept:forall q,List.In q(previous++prior) ->instance_ready z h0 q ->owns_kept(instance_segments q)z sys).
{ intros q In ReadyQ p width a Piece0 Cell.
pose proof(proj2(instance_span z h0 q p width ReadyQ Piece0))as Fit.
pose proof(proj2(Group q In) packet 96 p width Packet Piece0)as Away.
unfold contained_word in Cell;unfold segment_apart in Away.
apply Write;[lia|]. intros ->;rewrite frame_slot_offset in Cell by lia;lia. }
pose proof(saved_account_snapshot z sys bs tx h0 previous Rows Ready Slots
(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases (w2n b) (w2n tx))as[Early|Late].
* destruct(account_snapshot_segments z build bs tx h0 previous Rows Ready
(account_snapshot_trans z sys build bs tx Seed FromSys) ht old Table Fresh r I b k Seg Early)
as(q & Q & Piece).
destruct(proj2(Group q (in_or_app _ _ _(or_introl Q))) c len b k (Inc c len Part) Piece);[now right|now left].
* right;specialize(Span c len Part);lia.
Qed.
End Qz3572.

Module Qz3573.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Qz33a5 Qz317a Qz3169 Qz19c8 Qz19c5 Qza01 Qz1839 Qzc42 Qz819 Qza12 Qz12c Qz96 Qz166b.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3570 Qz3569 Qz1661 Qz1665 Qz19ec Qz1666 Qz26ad Qz2bae Qz1cd5 Qza0c Qz3c6 Qz9b Qz84d.

Import Qz317b Qz2ba6.
Import finite_map.

Import Qz3572 Qz2ba7 Qzf0f Qz145a Qz1603 Qz13fc Qz1a40.
Import panProps.

(* The merge keeps index segments. The mark only writes to the
   packet, which is disjoint from each segment even after growth. *)
Theorem marked_storage_clear (last origin z sys:S) bs arr tx packet hp h0 previous prior oldOwn oldTx world item ix registry regions X:
xgroup_inv X origin last hp registry regions packet ->
instance_ready last hp ix ->
(forall b k,instance_segments ix b k ->X b k) ->
w2n arr+128<=w2n(table_address ix) ->
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->
top_state z h0 oldOwn bs oldTx arr previous prior ->
oldOwn packet 96 ->
(forall b k,instance_segments ix b k ->oldOwn b k) ->
owns_kept (instance_segments ix) last z ->
memaddrs sys=memaddrs last ->be sys=be last ->
FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
storage_cache_header sys bs ->live_cache sys world item ->
(forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
instance_ready sys tx ix /\ target_clear sys bs tx arr ix.
Proof.
intros ((_ & Sep & _) & _ & _ & _ & _ & Region & _) Ready Covered Floor Order Key Before Age Upper
Top Packet Inc Kept Dom Byte Name (q & Named & Read & Cache) Live Write.
assert(At:forall bound:word 64,w2n hp<=w2n bound ->instance_ready sys bound ix).
{ intros bound Grow;destruct Ready as(Base & Width & Wide & Contents).
refine(conj Base(conj Width(conj Wide(table_contents_frame last sys hp bound _ _ _ (table_lanes ix) _
Contents Grow Width eq_refl Dom Byte _)))).
intros b len a Part Cell.
destruct(Sep b len (Covered b len Part))as(_ & _ & End & Apart & _).
specialize(Apart packet 96 Region).
refine(eq_trans (Write a _ _) (Kept b len a Part Cell));unfold contained_word in Cell;[lia|].
intros ->;unfold segment_apart in Apart.
pose proof Top as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
rewrite frame_slot_offset in Cell by(pose proof(w2n_lt h0);lia);lia. }
rewrite Named in Name;injection Name as Same.
rewrite Same,(read_reusable_instance sys h0 ix (fresh_instance_is_reusable sys h0 ix (At h0 Age)))in Read.
subst q;split;[apply At;lia|].
exact(saved_index_clear sys z sys bs arr tx packet h0 h0 previous prior oldOwn oldTx world item world ix
(At h0 Age) Floor Order Key Before (N.le_refl _) Upper Top Packet Inc Live Live Cache Write).
Qed.
End Qz3573.

Module Qz3574.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qzd80 Qzc42 Qz1cd5 Qz26a9 Qz13fc Qz13fa Qzd77 Qz2689 Qz12c Qzd Qz257 Qz19f Qzd7d Qz96 Qz268c Qz1e Qz2ba4 Qz1dd Qz1d0 Qz2ba7 Qz2ba6 Qz1a3e Qz19cd Qzf Qz819 Qza12 Qz15 Qz2aa8 Qza01 Qz1a28 Qz1a57 Qz26d5 Qz2135 Qz19c5 Qz7af Qz118b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3573 Qz317b Qz2bc1 Qz19c8 Qz166b Qz1661 Qz1cd5 Qz1a56 Qz1a4f Qz1603 Qz1a0.

Theorem merge_storage_reentry (initial s z sys:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X h bound world item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached Qz15.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
account_scan_workspace s bs tx buf arr msg owns X ->
stable_source_rows s bs tx sources ->
builder_storage_peer_facts s bs bo buf(storage_iterator_segments sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
rows_at_base s bs arr ->transaction_fields_after_record s tx ->
storage_iterator_directory s tx hp0 outer sources ->storage_iterator_rows s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall bw,gas_cell s bs 32=panSem.Word bw ->root_known_empty s bw) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
storage_index_protected s bs tx buf arr ->scan_headers s msg ->named_storage_index_covered s X ->
96<=bytes ->(forall r,List.In r sources ->table_bytes r=32 ->w2n packet+96<=w2n(table_address r)) ->
w2n bs+80<=w2n arr+128 ->w2n bs+80<=w2n packet ->
heap_ptr_at z h ->w2n h<=w2n bound ->
memaddrs sys=memaddrs s ->be sys=be s ->
FLOOKUP(globals sys)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
storage_cache_header sys bs ->live_cache sys world item ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
exists ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\instance_ready sys bound ix /\target_clear sys bs bound arr ix /\
w2n arr+128<=w2n(table_address ix) /\(forall b k,instance_segments ix b k ->X b k).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers Cover Big Late OrderB RoomB Hp Bound Dom Byte Key Cache LiveSys Write.
destruct(indexed_storage_workspace_layout s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)
as(origin & registry & reg & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & Name & Size & (Live & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End & _ & ReadApart & Apart).
pose proof(storage_index_reservation s bs tx msg fence first owns buf arr hpt st (proj1 Reg)
Protected Headers Ht Name Live)as Reserve.
assert(Sep:forall r,List.In r sources ->table_bytes r=32 ->apart_from(instance_segments st)r).
{ intros r I Width;apply apart_instances;intros b k c l Seg.
apply(Apart b k c l);exists r;auto. }
destruct(merge_registered_catalog initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
(instance_segments st) Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep)
as(_ & (region & Inc & Keep & _) & _).
destruct(beacon_packet_registry initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
(instance_segments st) Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep Big Late)
as(top & previous & prior & oldOwn & Top & _ & Packet & More & (limit & _ & Limit & Grow) & _).
assert(top=h)by(pose proof(proj1 Top)as H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H);subst top.
specialize(Grow hpt Ht).
assert(Low:w2n arr+128<=w2n(table_address st)).
{ destruct(proj1 Reg)as(hp & old & fresh & warm & H & Al & Cap & B & Gl & F & Msg & End0 & Bs & Ts & Bl & Tr & W & Group & _).
unfold heap_ptr_at in Ht,H;rewrite Ht in H;injection H as <-.
exact(proj1(Protected hpt old fresh st Ht Bl Tr
(fun r I=>proj1(proj1 Group r (in_or_app _ _ _ (or_introl I)))) Name Live)). }
pose proof(Cover hpt st Ht Name Live)as Covered.
pose proof Reg as(_ & hp & parts & records & zones & old & fresh & index & A & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & (start & registry' & regions & Group0 & _) & _) & _).
unfold heap_ptr_at in Ht,A;rewrite Ht in A;injection A as <-.
assert(Kept:owns_kept(instance_segments st)s z).
{ intros b k a Part Word;exact(Keep b k a (Inc b k(or_intror(or_intror Part))) Word). }
pose proof(marked_storage_clear s start z sys bs arr bound packet hpt h previous prior oldOwn tx world item st registry' regions X
Group0 Live Covered Low OrderB ltac:(lia) RoomB ltac:(lia) Bound Top Packet More Kept Dom Byte (eq_trans Key Name)
Cache LiveSys Write)as(Ready & Clear).
exists st;exact(conj(eq_trans Key Name)(conj Size(conj Ready(conj Clear(conj Low Covered))))).
Qed.
End Qz3574.

Module Qz3575.
Import Qz2ba6 Qz26a9.
Import Qz1a37.
Import Qza0.
Import Qz1a4f.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qzd80 Qzc42 Qz1cd5 Qz26a9 Qz13fc Qz13fa Qzd77 Qz2689 Qz12c Qzd Qz257 Qz19f Qzd7d Qz96 Qz268c Qz1e Qz2ba4 Qz1dd Qz1d0 Qz2ba7 Qz2ba6 Qz1a3e Qz19cd Qzf Qz819 Qza12 Qz15 Qz2aa8 Qza01 Qz1a28 Qz1a57 Qz26d5 Qz2135 Qz19c5 Qz7af Qz118b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2ba9 Qz2b92 Qz26ad Qz1661 Qz1665 Qz1a40 Qz1a56 Qz1a0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2baa Qz2bab Qz19c8 Qza0c Qz2ba6.

Import Qz2bac Qz3569 Qz356e Qz356f Qzd80 Qz9b Qz19e8 Qz2a6f Qz26d2 Qz166b.

(* A single scan supplies all the witnesses. The memory equalities here
   reach the history entry, before the next packet is allocated. *)
Definition saved_scan (sys:S) bs (arr:word 64) item (last:S) hp dir origin packet registry regions records zones X :=
exists ws pl msg,
xgroup_inv X origin last hp registry regions packet /\
accounts_inv last hp dir registry regions X /\
private_storage_apart registry regions records zones /\
scan_cache_data last ws bs pl msg X item /\
X (n2w 88)(w2n arr+128-88) /\
FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) /\
directory_floor sys bs hp /\
(forall top,heap_ptr_at sys top ->w2n hp<=w2n top) /\
memaddrs sys=memaddrs last /\be sys=be last /\
owns_kept (scan_private last hp dir registry regions X) last sys.

Import Qz3570 Qz3571 Qz2bc1 Qzd81.
Import Qz14d4 Qz197e.
Import Qz2ba4 Qz2b83 Qz15d3 Qz14fd Qz2ef Qz1e Qz96 Qz1e3 Qz12c.

Import Qz3574 Qz1a3c Qz2713 Qz317b.

Definition saved_storage (sys:S) bs tx arr (oldX:word 64->N->Prop) :=
exists ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\instance_ready sys tx ix /\target_clear sys bs tx arr ix /\
w2n arr+128<=w2n(table_address ix) /\(forall b k,instance_segments ix b k ->oldX b k).

Definition saved_scan_sources (last sys:S) hp dir packet bs arr buf records zones X :=
exists pl rows n bo tx log cell floor stop msg fence first parts,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
indexed_storage_loop_state last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
account_scan_workspace last bs tx buf arr msg owns X /\
catalog_directory last hp dir parts records zones /\
storage_index_protected last bs tx buf arr /\carries_residents last sys dir /\builder_index_origin last sys /\
storage_cache_layout last bs /\scan_headers last msg /\same_storage_index last sys /\
(exists st,FLOOKUP(globals last)(builder_index_name true)=Some(ValWord(table_address st)) /\
table_bytes st=60 /\catalog_instance last hp parts records zones st) /\

(forall bound,heap_ptr_at sys bound ->storage_cache_header sys bs ->saved_storage sys bs bound arr X).
End Qz3575.

Module Qz3576.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b Qza01.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

Import Qz3569 Qz356c.

Import Qz1583 Qz257 Qz13fa Qz143c Qz17e0 Qz209 Qza0.

Import Qz356d Qz3575 Qz3570 Qz2bac Qz317b Qza01.

(* The saved scan needs only separation from the old registry. Its
   original directory may have used larger zones than the current one. *)
Definition registry_clear_area (registry:word 64->table_instance->Prop)
(regions:word 64->N->Prop) (b:word 64) n:=
forall c k,regions c k \/ (exists ad r,registry ad r /\instance_segments r c k) ->
segment_apart b n c k.
Definition clear_records registry regions:=fun ad=>registry_clear_area registry regions ad 40.
Definition clear_zones registry regions:list_zones:=fun _ _=>registry_clear_area registry regions.




(* The earlier scan gives the backing memory. Only the reservation and
   catalog obligations for the current builder need its new layout. *)
Definition current_scan_inputs (sys b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
hp0 oldX records0 zones0 :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
exists X,
storage_index_protected b bs tx buf arr /\message_warm_order b msg /\named_builder_indices_apart b /\
storage_index_origin sys b /\named_storage_index_covered b X /\
account_scan_workspace b bs tx buf arr msg owns X /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
(forall ad,records ad ->records0 ad \/w2n hp0<=w2n ad) /\
(forall c k,catalog_regions records zones c k ->catalog_regions records0 zones0 c k \/w2n hp0<=w2n c) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) .
End Qz3576.

Module Qz3577.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qz1565 Qz14fd Qz14d4 Qza12 Qz819 Qza0c Qz13fc Qzf0f Qz145a.

Import Qz1445 Qz1446 Qz10c4 Qz12c Qz96 Qz9b.
Import Qz2b82.
Open Scope N_scope.


(* Retain just the portions of a catalog zone also covered by the
   history driver's read invariant. Both descriptions read the same
   vector header, including the capacity word. *)
Definition shared_zones (zs:list_zones)(area:word 64->N->Prop):list_zones:=
fun ad k b len=>covers_list_region (zs ad k) b len /\ covers_list_region area b len.

Lemma shared_catalog {F}(s:state 64 F) hp dir ps rs zs area:
catalog_directory s hp dir ps rs zs ->resident_reads s rs area ->
catalog_directory s hp dir ps rs (shared_zones zs area).
Proof.
intros(H & Name & Low & Bounds & Index & [At Rc Cov Sep Pair Fit]) Reads.
refine(conj H(conj Name(conj Low(conj Bounds(conj Index _)))));constructor.
- intros ad A k;destruct(At ad A k)as(l & d & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span & Head & Buf).
destruct(Reads ad A k)as(r & q & m & c & S & (D & _ & C) & _ & _ & _ & _ & _ & Room & Hd & Data).
rewrite Slot in S;injection S as <-.
destruct W as(D0 & Count & C0);rewrite D0 in D;injection D as <-.
rewrite C0 in C;injection C as Eq.
pose proof(w2n_lt heap_limit)as Limit.
rewrite !N.mod_small in Eq by nia;subst c.
exists l,d,n,cap;split;[exact Slot|split;[unfold vector_words;auto|]].
do 6(split;[assumption|]);split.
+ exists l,24;split;[split;assumption|lia].
+ exists d,(cap*account_list_width k);split;[split;assumption|lia].
- exact Rc.
- intros ad k b n A [(p & m & Z & L & U) _].
destruct(Cov ad k p m A Z)as(q & r & Q & B & E);exists q,r;split;[exact Q|lia].
- intros ad peer k b n A B [(p & m & Z & L & U) _].
specialize(Sep ad peer k p m A B Z);unfold segment_apart in *;lia.
- intros ad peer i j A B Diff b n p k [(q & m & Z & L & U) _] [(r & t & T & E & G) _].
specialize(Pair ad peer i j A B Diff q m r t Z T);unfold segment_apart in *;lia.
- intros ad k b n A [(p & m & Z & L & U) _];specialize(Fit ad k p m A Z);lia.
Qed.
End Qz3577.

Module Qz3578.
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
Import Qz14d4 Qz13fc Qz143d Qz14fe Qz1509 Qz1566 Qz14fd Qz1565 Qz176e Qz1e Qz819 Qza12 Qz1a0 Qza0c.
Open Scope N_scope.

Import Qz1666 Qz14fc Qz19e7 Qz1665 Qz3569 Qz2b8d Qz166b.

(* A directory segment is determined by the header, independently of
   which account reservations were used to certify its separation. *)
Lemma scan_directory_piece {F}(s:state 64 F) hp dir registry R X parts b n:
accounts_inv s hp dir registry R X ->
directory_table_piece s hp dir 20 24 parts b n ->
scan_private s hp dir registry R X b n.
Proof.
intros(_ & _ & Accounts)(ks & ns & ord & pos & cap & Layout & Limit & Min & Count & Sep & Piece).
right;exists ks,ns,ord,pos,cap;do 4(split;[assumption|]);split;[|exact Piece].
apply separated_from_parts;intros p len Own c k Seg.
refine(account_table_piece_apart s hp dir _ _ parts c k p len Accounts _ Own).
exists ks,ns,ord,pos,cap;repeat first[assumption|split].
Qed.

Theorem scan_record_index {F}(s t:state 64 F) hp top dir registry R X parts records zones:
accounts_inv s hp dir registry R X ->
catalog_directory s hp dir parts records zones ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
owns_kept (scan_private s hp dir registry R X) s t ->
builder_index t top dir 20 24 parts (fun _ ad=>records ad).
Proof.
intros Accounts (_ & _ & _ & _ & Index & _) Grow D B Keep.
refine(directory_table_piece_frame s t hp top dir 20 24 3 parts parts records Index Grow D B eq_refl
(or_introl(or_introl eq_refl)) (or_introl eq_refl) _).
intros b n P a W;exact(Keep b n a(scan_directory_piece s hp dir registry R X parts b n Accounts P) W).
Qed.

Lemma scan_records_meet {F}(s:state 64 F) hp tab parts records zones more others:
catalog_directory s hp tab parts records zones ->
builder_index s hp tab 20 24 more (fun _ ad=>others ad) ->
catalog_directory s hp tab parts (fun v=>records v /\others v) zones.
Proof.
intros(H & N & L & B & Index & Lists)Alt.
refine(conj H(conj N(conj L(conj B(conj (history_builder_meet s hp tab parts records more others Index Alt) _))))).
destruct Lists as[A C D E G I];constructor.
- intros v [R _];exact(A v R).
- intros v [R _];exact(C v R).
- intros v k b len [R _];exact(D v k b len R).
- intros v q k b len [R _][Q _];exact(E v q k b len R Q).
- intros v q k j [R _][Q _];exact(G v q k j R Q).
- intros v k b len [R _];exact(I v k b len R).
Qed.
End Qz3578.

Module Qz3579.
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
Import Qz14d4 Qz13fc Qz143d Qz14fe Qz1509 Qz1566 Qz14fd Qz1565 Qz176e Qz1e Qz819 Qza12 Qz1a0 Qza0c.
Open Scope N_scope.

(* Only values actually stored at allocated terminals must be in both sets. *)
Lemma memory_builder_meet {F}(s x:state 64 F) top hp tab parts records more others:
builder_index s hp tab 20 24 parts(fun _ v=>records v) ->
builder_index (set_memory (memory s) x) top tab 20 24 more(fun _ v=>others v) ->
builder_index s hp tab 20 24 parts(fun _ v=>records v /\ others v).
Proof.
intros [E|(Live & ns & nx & Nodes & Next & Values)] Alt;[now left|right;split;[exact Live|]].
exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v Range Tag Val t Agree;split;[exact(Values i v Range Tag Val t Agree)|].
destruct Alt as[(ks & ms & ord & half & _ & Header & _)|(_ & ms & mx & M & X & Entries)].
- pose proof(proj2(Header 64 (n2w 1) (or_intror(or_introl eq_refl))))as One.
change(Qz12c.gas_cell s tab 64=Word(n2w 1))in One;rewrite (proj2 Next) in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
- pose proof(proj2 M)as N;change(Qz12c.gas_cell s tab 40=Word ms)in N;rewrite(proj2 Nodes)in N;injection N as <-.
pose proof(proj2 X)as P;change(Qz12c.gas_cell s tab 64=Word mx)in P;rewrite(proj2 Next)in P;injection P as <-.
exact(Entries i v Range Tag Val s (fun _ _ _ _ _=>eq_refl)).
Qed.


Import Qz2b8e Qz2bc2 Qz2b82 Qz316f Qz3353 Qz14fc Qz96 Qza0.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The two indices need not have the same allocator frontier. Transport
   the first on its own domain, then compare terminal words in memory. *)
Theorem published_resident_index (x tailfin before b:S) dir area tx packet stop bs pl rows count bo arr log buf msg fence first hp parts records:
history_reads_within x dir (bounded_reads area tx) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows count bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
builder_index b hp dir 20 24 parts (fun _ ad=>records ad) ->
exists others,builder_index b hp dir 20 24 parts (fun _ ad=>records ad /\others ad) /\
(forall ad,records ad /\others ad ->area ad 40) /\
resident_reads b (fun ad=>records ad /\others ad) area.
Proof.
intros(top & ps & rs & zs & D & Read & _ & Lists) Past (_ & _ & _ & Write & _) Frame Low Fit Index.
assert(Keep:forall p n,directory_read_piece x top dir ps rs zs p n ->
forall a,contained_word p n a ->memory b a=memory x a).
{ intros p n P a W;destruct(directory_piece_bounds x top dir ps rs zs D p n P)as(L & N & _).
pose proof(proj1(Read p n P))as U.
rewrite(f_equal(fun z=>memory z a)Frame : memory b a=memory before a).
rewrite Write;[exact(Past p n a L N U W)|].
intros i I ->;unfold contained_word in W;rewrite frame_slot_offset in W by(pose proof(w2n_lt stop);lia);lia. }
exists rs;split.
- refine(memory_builder_meet b x top hp dir parts records ps rs Index _).
destruct D as(_ & _ & _ & _ & Alt & _).
refine(directory_table_piece_frame x (set_memory (memory b) x) top top dir 20 24 3 ps ps rs Alt
(N.le_refl _) eq_refl eq_refl eq_refl (or_introl(or_introl eq_refl)) (or_introl eq_refl) _).
intros p n P;exact(Keep p n (or_introl P)).
- split;[intros ad [_ A];exact(proj2(Read ad 40 (or_intror(or_introl(conj A eq_refl)))))|].
pose proof(resident_reads_frame x b top dir ps rs zs _ Lists Keep)as After.
intros ad [_ A] k;refine(resident_list_enlarge b (bounded_reads area tx) area _ _ _ _ (After ad A k)).
intros p n P;exact(proj2 P).
Qed.
End Qz3579.

Module Qz357a.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qz1569 Qz1507 Qz1565.
Import Qz156a Qz176d Qz14eb Qz1446.
Import Qz1773 Qz1770 Qz176f Qz1210 Qzd8d.
Import Qzd7d.
Import Qz197e.
Import Qz176e.


Import Qz19cd Qz3577 Qz2b82 Qz143d Qz3578 Qz1505 Qz14ff Qz1564 Qz1509 Qz1a3c Qz1445 Qz14d4 Qz13fc.

(* An independent directory index can restrict the records. The read
   invariant can restrict the storage assigned to each account list. *)
Lemma refine_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(extra next:word 64 -> (word 64->N->Prop) -> (word 64->Prop) -> list_zones ->Prop)
more (others:word 64->Prop) area top:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
heap_ptr_at s top ->builder_index s top dir 20 24 more (fun _ ad=>others ad) ->
resident_reads s others area ->
(forall ps rs zs, catalog_directory s top dir ps rs zs ->extra top ps rs zs ->
next top ps (fun ad=>rs ad /\others ad) (shared_zones zs area)) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns next.
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & H & Dir & Rows & Tx & Group & Ready & Sep & Name & Bytes & Low & Live & Apart & Away & Safe & Floor & Bound & Scan & ((Prot & Warm) & E) & IX) Hp Alt Reads Step.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
set(rs:=fun ad=>records ad /\others ad);set(zs:=shared_zones zones area).
assert(P:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region parts rs zs b k).
{ intros b k (Cov & Rec & Z);split;[exact Cov|split].
- intros ad [A _];exact(Rec ad A).
- intros ad j p len [A _] [(q & m & Q & L & U) _].
specialize(Z ad j q m A Q);unfold segment_apart in *;lia. }
assert(Table:forall r,catalog_separates_table parts records zones r ->catalog_separates_table parts rs zs r).
{ intros r R b k K;exact(P b k (R b k K)). }
split;[exact T|exists top,parts,rs,zs,old,fresh,index].
split;[exact Hp|split].
- apply shared_catalog.
+ exact(scan_records_meet s top dir parts records zones more others Dir Alt).
+ intros ad [_ A];exact(Reads ad A).
- do 4(split;[assumption|]);split;[intros r R;exact(Table r (Sep r R))|].
do 6(split;[assumption|]);split;[exact(Table index Safe)|split].
+ destruct Floor as(L & A & Z);split;[exact L|split].
* intros ad [R _];exact(A ad R).
* intros ad j b k [R _] [(q & m & Q & B & U) _];specialize(Z ad j q m R Q);lia.
+ split;[exact Bound|split].
* destruct Scan as(B & X & C & Y & K);exact(conj(P _ _ B)(conj(P _ _ X)(conj(P _ _ C)(conj(P _ _ Y)(P _ _ K))))).
* split;[|exact IX];split;[|exact(Step parts records zones Dir E)].
split;[exact(P _ _ Prot)|].
destruct Warm as(W & warm & Rep & All);split;[exact(P _ _ W)|exists warm;split;[exact Rep|]].
intros r R;destruct(All r R)as(A & B);exact(conj A(Table r B)).
Qed.
End Qz357a.

Module Qz357b.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qz1569 Qz1507 Qz1565.
Import Qz156a Qz176d Qz14eb Qz1446.
Import Qz1773 Qz1770 Qz176f Qz1210 Qzd8d.
Import Qzd7d.
Import Qz197e.
Import Qz176e.


Import Qz19cd Qz3577 Qz2b82 Qz143d Qz3578 Qz1505 Qz14ff Qz1564 Qz1509 Qz1a3c Qz1445 Qz14d4 Qz13fc.


Import Qz3579 Qz357a Qz2b8e Qz2bc2 Qz316f Qz3353 Qz356a Qz1534.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem published_scan_clear (x tailfin before b:S) dir area tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor owns oldX X hp0:
history_reads_within x dir (bounded_reads area tx) ->
(forall p len,covers_list_region area p len ->area p len) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
let bytes:=w2n stop-w2n packet in
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
(forall ad,records ad ->area ad 40 \/w2n hp0<=w2n ad) /\
(forall c k,catalog_regions records zones c k ->
catalog_regions (fun ad=>area ad 40) (fun _ _=>area) c k \/w2n hp0<=w2n c) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix).
Proof.
intros Read Down Past Pub Frame Low Fit bytes Scan.
pose proof Scan as(_ & hp & parts & records & zones & old & fresh & index & H & (_ & _ & _ & _ & I & _) & _).
destruct(published_resident_index x tailfin before b dir area tx packet stop bs pl rows n bo arr log buf msg fence first
hp parts records Read Past Pub Frame Low Fit I)as(others & Alt & Ad & Lists).
refine(refine_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns _ _
parts _ area hp Scan H Alt Lists _).
intros ps rs zs D (Res & ix & Name & Width & Ready & Protected).
split;[exact Res|split;[intros ad [_ A];left;exact(Ad ad A)|split]].
- intros c k (ad & i & [_ A] & _ & Cover);left;exists ad,i;split;[exact(Ad ad A)|exact(Down c k Cover)].
- exists ix;split;[exact Name|split;[exact Width|split;[exact Ready|]]].
intros p len P;destruct(Protected p len P)as(Cov & Rec & Z);split;[exact Cov|split].
+ intros ad [A _];exact(Rec ad A).
+ intros ad j q m [A _] [(r & t & R & L & U) _].
specialize(Z ad j r t A R);unfold segment_apart in *;lia.
Qed.
End Qz357b.

Module Qz357c.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b Qza01.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

Import Qz3569 Qz356c.

Import Qz1583 Qz257 Qz13fa Qz143c Qz17e0 Qz209 Qza0.

Import Qz356d Qz3575 Qz3570 Qz2bac Qz317b Qza01.

Import Qz3576 Qz357b Qz2b8e Qz2bc2 Qz316f Qz3353 Qz1445.

Definition current_reservations (sys b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
hp0 oldX :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
exists X,
storage_index_protected b bs tx buf arr /\message_warm_order b msg /\named_builder_indices_apart b /\
storage_index_origin sys b /\named_storage_index_covered b X /\
account_scan_workspace b bs tx buf arr msg owns X /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) .

Theorem current_from_publication (sys x tailfin before b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
hp oldX registry regions:
history_read_seed sys (bounded_reads (bounded_reads (registry_clear_area registry regions) tx)) ->
(forall area,history_read_seed sys (bounded_reads area) ->history_reads_within x dir area) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
current_reservations sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX ->
current_scan_inputs sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX
(clear_records registry regions) (clear_zones registry regions).
Proof.
intros Seed At Past Pub Frame Low Size (X & P & W & A & O & C & Work & Scan).
exists X;do 6(split;[assumption|]).
refine(published_scan_clear x tailfin before b dir (registry_clear_area registry regions) tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor _ oldX X hp (At _ Seed) _ Past Pub Frame Low Size Scan).
intros p len (q & m & Q & L & U) c k K;specialize(Q c k K);unfold segment_apart in *;lia.
Qed.
End Qz357c.

Module Qz357d.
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
Import Qz14d4 Qz13fc Qz143d Qz14fe Qz1509 Qz1566 Qz14fd Qz1565 Qz176e Qz1e Qz819 Qza12 Qz1a0 Qza0c.
Open Scope N_scope.

Import Qz1666 Qz14fc Qz19e7 Qz1665 Qz3569 Qz2b8d Qz166b.


Import Qz2b82 Qz2bc2 Qz1661 Qz1a22 Qz19e8 Qz1445 Qz1446.

(* The directory, account index and resident vectors all avoid the
   saved storage registry. The protected region can be larger than
   the live words that need to survive the merge. *)
Lemma private_scan_reads {F}(origin s:state 64 F) hp tab parts records zones bs X registry R packet
(area:word 64->N->Prop):
xgroup_inv X origin s hp registry R packet ->
accounts_inv s hp tab registry R X ->
catalog_directory s hp tab parts records zones ->
private_storage_apart registry R records zones ->
account_index_tables_covered s bs X ->
(forall b len,(forall c k,R c k \/ (exists ad r,registry ad r /\instance_segments r c k) ->
segment_apart b len c k) ->area b len) ->
catalog_reads_within s hp tab parts records zones (bounded_reads area hp).
Proof.
intros((_ & Sep & _) & _) (_ & _ & Accounts) Dir Private Ind Clear.
pose proof Dir as(H & _ & _ & _ & _ & Lists).
pose proof Lists as[At _ _ _ _ Limit].
assert(Zone:forall b len,catalog_regions records zones b len ->bounded_reads area hp b len).
{ intros b len Z;split.
- destruct Z as(ad & j & A & J);exact(Limit ad j b len A J).
- apply Clear;intros c k K;exact(proj2(Private c k K)b len Z). }
split.
- intros b len Piece;split;[exact(proj2(proj2(directory_piece_bounds s hp tab parts records zones Dir b len Piece)))|].
apply Clear;intros c k K;destruct Piece as[T|[(A & ->)|(ad & j & A & Slot & ->)]].
+ refine(account_table_piece_apart s hp tab _ _ parts b len c k Accounts T _).
destruct K as[P|(ad & r & V & W)];[now left|right;right;exists ad,r;auto].
+ exact(proj1(Private c k K)b A).
+ destruct(catalog_header_cover s hp parts records zones ad j b Lists A Slot)as(p & n & Q & L & U).
pose proof(proj2(Private c k K)p n (ex_intro _ ad (ex_intro _ j(conj A Q))))as Away.
unfold segment_apart in *;lia.
- split.
+ intros r Name Ready b len B.
destruct(Sep b len (Ind hp r H Ready (or_intror Name) b len B))as(_ & _ & End & Regions & Rows).
split;[exact End|apply Clear];intros c k [P|(ad & v & V & W)].
* exact(Regions c k P).
* exact(proj1(Rows ad v V)c k W).
+ intros ad A k;refine(resident_list_enlarge s (zones ad k) _ ad _ _ _ (At ad A k)).
intros b len Z;apply Zone;exists ad,k;auto.
Qed.
End Qz357d.

Module Qz357e.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz14fc Qz14fd Qz14d4 Qz143d Qz81f Qz818 Qz1c0 Qz5be Qz1b6 Qz81e Qz1bd Qz1a0 Qz819 Qz13f3 Qz96 Qz12c Qzb Qz81b Qz1446.

Open Scope N_scope.


Import Qz1565 Qz3578 Qz357d Qz3575 Qz3576 Qz3569 Qz2b8e Qz2bc2 Qz2b83 Qz166b Qz2b82 Qz1a22 Qz1665 Qz1661 Qz19e8 Qzc42 Qz13fc Qz1445 Qza0c Qza12 Qzf Qza0 Qz317a.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The directory locations can be recovered from its five header
   fields without assuming the account records themselves are frozen. *)
Lemma recorded_table_piece (s t:S)hp top tab segments more records zones registry R X b len:
accounts_inv s hp tab registry R X ->
catalog_directory s hp tab segments records zones ->
owns_kept (scan_private s hp tab registry R X) s t ->
directory_table_piece t top tab 20 24 more b len ->
directory_table_piece s hp tab 20 24 segments b len.
Proof.
intros Ac Dir Same Table.
pose proof Dir as(_ & _ & _ & _ & Index & _).
destruct(directory_index_layout s hp tab segments records Index)
as(ks & ns & ord & pos & cap & Layout & End & Min & Cap & Sep).
assert(Head:directory_table_piece s hp tab 20 24 segments tab 88).
{ exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep (or_introl(conj eq_refl eq_refl))))))). }
assert(Header:forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off).
{ intros off Off;unfold gas_cell;apply(Same tab 88);[exact(scan_directory_piece s hp tab registry R X segments tab 88 Ac Head)|];unfold contained_word.
pose proof(directory_piece_bounds s hp tab segments records zones Dir tab 88 (or_introl Head))as(_ & _ & Fit).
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
Qed.
End Qz357e.

Module Qz357f.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b Qza01.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

Import Qz3569 Qz356c.

Import Qz1583 Qz257 Qz13fa Qz143c Qz17e0 Qz209 Qza0.

Import Qz356d Qz3575 Qz3570 Qz2bac Qz317b Qza01.

Import Qz3576 Qz357b Qz2b8e Qz2bc2 Qz316f Qz3353 Qz1445.

Import Qz357c Qz1684 Qzf0f Qz145a Qz3566.

Lemma storage_at_builder (sys before b:S) p bs tx arr oldX msg fence first owns:
heap_ptr_at sys tx ->code sys=guest_table ->reached body sys p before ->
state_frame b=state_frame before ->
high_target_words sys sys before bs tx arr ->
saved_storage sys bs tx arr oldX ->
runtime_tables_owning b bs tx msg fence first owns ->
storage_index_origin sys b /\ named_storage_index_covered b oldX.
Proof.
intros HP Code Site Frame Through (ix & Name & Size & Ready & Clear & Floor & Covered)
(top & old & fresh & warm & Ptr & _ & _ & _ & F & G & H & I & _).
assert(Dom:memaddrs b=memaddrs sys)by exact(eq_trans(f_equal(fun x=>memaddrs x)Frame)(reached_domain _ _ _ _ Site)).
assert(Byte:be b=be sys)by exact(eq_trans(f_equal(fun x=>be x)Frame)(reached_be _ _ _ _ Site)).
assert(Key:FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix))).
{ change(FLOOKUP(globals(state_frame b))(builder_index_name true)=Some(ValWord(table_address ix))).
rewrite Frame;exact(eq_trans(proj1(system_reached_builder_globals sys before p Code Site)) Name). }
assert(Live:instance_ready b top ix).
{ pose proof Ready as(Base & Width & Wide & Contents).
refine(conj Base(conj Width(conj Wide(table_contents_frame sys b tx top _ _ _ (table_lanes ix) _
Contents ltac:(lia) Width eq_refl Dom Byte _)))).
intros c len a Part Cell.
pose proof(proj1(instance_span sys tx ix c len Ready Part)).
exact(eq_trans(f_equal(fun x=>memory x a)Frame)(Through ix Clear c len Part ltac:(lia) a Cell)). }
split;[exact(storage_index_origin_from_row sys b tx top ix HP Name Ready Key Live)|].
intros hp q _ Named R;rewrite Key in Named;injection Named as Same.
rewrite <-(reusable_address_unique b top hp ix q (fresh_instance_is_reusable b top ix Live)
(fresh_instance_is_reusable b hp q R) Same);exact Covered.
Qed.
End Qz357f.
