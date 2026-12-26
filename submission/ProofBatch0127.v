From Candidate Require Import ProofBatch0125 ProofBatch0097 ProofBatch0096 ProofBatch0098 ProofBatch0110 ProofBatch0099 ProofBatch0094 ProofBatch0053 ProofBatch0006 ProofBatch0000 ProofBatch0084 ProofBatch0121 ProofBatch0089 ProofBatch0081 ProofBatch0074 ProofBatch0033 ProofBatch0013 ProofBatch0061 ProofBatch0001 ProofBatch0083 ProofBatch0034 ProofBatch0082 ProofBatch0120 ProofBatch0066 ProofBatch0023 ProofBatch0039 ProofBatch0056 ProofBatch0003 ProofBatch0064 ProofBatch0002 ProofBatch0122 ProofBatch0124 ProofBatch0126 ProofBatch0046 ProofBatch0103 ProofBatch0102 ProofBatch0024 ProofBatch0063 ProofBatch0007 ProofBatch0054 ProofBatch0036 ProofBatch0012 ProofBatch0035 ProofBatch0062 ProofBatch0045 ProofBatch0022 ProofBatch0026 ProofBatch0021 ProofBatch0011 ProofBatch0086 ProofBatch0087 ProofBatch0101 ProofBatch0079 ProofBatch0095 ProofBatch0069 ProofBatch0088 ProofBatch0052 ProofBatch0057 ProofBatch0040 ProofBatch0108 ProofBatch0085 ProofBatch0014 ProofBatch0044 ProofBatch0092 ProofBatch0093 ProofBatch0004 ProofBatch0080 ProofBatch0119 ProofBatch0123 ProofBatch0091 ProofBatch0058 ProofBatch0018 ProofBatch0077 ProofBatch0055 ProofBatch0060 ProofBatch0076 ProofBatch0073 ProofBatch0070 ProofBatch0072 ProofBatch0019 ProofBatch0071 ProofBatch0051 ProofBatch0025 ProofBatch0109 ProofBatch0010 ProofBatch0059 ProofBatch0105 ProofBatch0038 ProofBatch0029 ProofBatch0032 ProofBatch0037 ProofBatch0048 ProofBatch0075 ProofBatch0068 ProofBatch0090 ProofBatch0118 ProofBatch0067 ProofBatch0113 ProofBatch0078 ProofBatch0043 ProofBatch0028 ProofBatch0100 ProofBatch0116 ProofBatch0020 ProofBatch0117 ProofBatch0042 ProofBatch0104 ProofBatch0114 ProofBatch0107 ProofBatch0047 ProofBatch0005 ProofBatch0049 ProofBatch0050 ProofBatch0041.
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
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.

Module Qz3200.
Import Qz314f Qz3152.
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
Import Qz235d Qz22b1 Qz23f7 Qz29a7 Qz242d Qz2322 Qz21c6 Qzd62 Qzdb Qz1 Qz1cad Qz2f40 Qz2f73 Qz1cae Qz1f27 Qz1b19 Qz17c2 Qz436 Qz1bf Qz113c Qz22 Qz1c39 Qzd57 Qz45b Qz1bed Qz1ca6 Qz45f Qz1f28 Qz2ed3 Qz2edb Qz17 Qz13a3 Qz2ff Qz60f Qzef9 Qz7e Qz12f9 Qz50 Qz51 Qz2fe1 Qz308f Qz315f Qz31fc Qz3091 Qz31ff Qz2fcf Qz3140 Qz2f87 Qz3087 Qz3115 Qz1b90 Qz1a3 Qz5 Qz1d Qz9ec Qz2f3f Qz5f.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Lemma creation_bundle_exit sel ws kb root stack tail l input ctxt s0 k lower(a u e t:S) ev rec bs pl rows n bo arr tx log msg fence first buf d r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
w2n(block_key_address bs)+64<=w2n log ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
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
(forall w last v,reached frame_dispatch_call a sc_call w ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
launch_for w msg ->evaluate(sc_call,w)=(v,last) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
pinned_bundle cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz314f.account_snapshot w last bs tx) ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz314f.account_snapshot a t bs tx.
Proof.
intros D start builder Work Front Before After Bundle High Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain (_ & _ & Setup) Run Flow Sender Child.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(creation_bundle_prefix_at cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target)as EarlyB.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
pose proof(creation_packet_prefix_at root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(creation_run e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
- exact(EarlyB t _ Early eq_refl).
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
destruct(EarlyB pre None Pre Logic.I)as(Bpre & Spre).
pose proof(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)as Ben.
pose proof(account_snapshot_frame a pre en bs tx Eq Spre)as Sen.
assert(Step:forall rr,evaluate(gc_body,en)=(rr,mid) ->finish_or_error rr ->
(pinned_bundle cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz314f.account_snapshot a mid bs tx) /\
(startup_stack mid ev rec \/ (rr=Some(panSem.Return(ValWord(n2w 1))) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks & Buffer & _) & Entry).
assert(Init:creation_live a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(qbb_frame e pre en ev rec Eq(conj Banks Buffer))(conj _ (conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(creation_launch_registered cacheTag sel ws kb input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Link Journal (conj Init(conj Ben Sen)) BodyRun Good)
as[(((((St & _) & _) & _) & _) & Done)|(h & z & w & last & v & V & Live & Zframe & Rest & Call & Iw & Test & Exit & Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:create_flow rr).
{ destruct Cases as[(_ & Ret)|(_ & Err)];[left;eexists;exact Ret|now right]. }
pose proof(receipt_child_launch input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V (proj1(proj1(proj1(proj1 Live)))) Call Rest F)as Launch.
split;[|right;destruct Cases as[(_ & Ret)|(_ & Err)];auto].
assert(ChildCase:v=None \/exists ex,v=Some(Exception(strlit "EvmErr")ex)).
{ destruct Cases as[(-> & _)|(-> & Err)];auto. }
destruct(Child w last v (reached_trans _ _ _ _ _ _ Rh (reached_trans _ _ _ _ _ _ V Call))
Iw Launch Test ChildCase)as(Blast & StepChild).
exact(conj(pinned_frame cacheTag last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Blast)
(account_snapshot_frame a last mid bs tx Exit(account_snapshot_trans a w last bs tx (proj2(proj2 Iw)) StepChild))). }
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
+ destruct(Step _ Throw eq_refl)as((Pin & Snap) & _).
exact(conj(pinned_frame cacheTag mid t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Pin)
(account_snapshot_frame a mid t bs tx Back Snap)).
+ set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:state_frame post=state_frame mid)by exact(Qz1cae.frame_set_var mid _ val _).
assert(Out:pinned_bundle cacheTag w bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz314f.account_snapshot a w bs tx).
2:{ exact(conj(pinned_frame cacheTag w t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back(proj1 Out))
(account_snapshot_frame a w t bs tx Back(proj2 Out))). }
destruct(Step _ Call Logic.I)as((Bmid & Smid) & Alt).
pose proof(account_snapshot_frame a mid post bs tx F Smid)as Spost.
pose proof(pinned_frame cacheTag mid post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Bmid)as Bpost.
destruct Alt as[St|[E|(ex & E)]].
* assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ Me At)).
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
pose proof(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr
(startup_stack_data mid post ev rec (f_equal (@memory_globals HostMemory.HostMemory) F) St) Tail Go)as Refund.
exact(conj(refund_bundle cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Refund Bpost)
(account_snapshot_trans a post w bs tx Spost
(pin_refund_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel post w Bpost Refund))).
* injection E as H;subst val.
assert(Hs:has_word post(strlit "started")(n2w 1))
by(unfold has_word,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return post w _ Hs Tail)as(ret & ->).
split;[|exact(account_snapshot_frame a post w bs tx ltac:(rewrite(Qz1c39.started_skip post w ret Hs Tail);reflexivity) Spost)].
exact(pinned_frame cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After ltac:(rewrite(Qz1c39.started_skip post w ret Hs Tail);reflexivity) Bpost).
* discriminate E.
Qed.
End TrackCache.
End Qz3200.

Module Qz3201.
Import Qz3152 Qz314f.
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
Import Qz239f Qz23e8 Qz260e Qz23e2 Qz25ff Qzd62 Qz319 Qz2f5 Qz1247 Qz437 Qz12c7 Qz436 Qze5 Qzd8a Qz22 Qz31a Qzd57 Qz43d Qz17 Qz4b3 Qz1b65 Qz2ee Qz19d Qz31f Qz7e Qz461 Qz3115 Qz3154 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma paid_dispatch_bundle input ctxt s0 k (p:S) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue p ->active_child p child ->frame_record child ->
sourceBase<=w2n bs ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p (fun u=>(Ready u /\Step u) /\account_snapshot p u bs tx) site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low Front Before After site args Here x b ls rt r y At ((Init & Old) & Snap) Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(stop & End & Span).
assert(Range:heap_in_range en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Pure:writes_other_heap precompile_dispatch=true)by(vm_compute;reflexivity).
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(precompile_dispatch,en)Hit Pure _ _ Run (finish_resumes r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Above Below.
destruct Old as(_ & item & address & inner & (_ & Cache) & _).
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
exact(world_dispatch_word input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front World Ptr Lim Above Below Run Flow).
}
split;[|exact(account_snapshot_trans p x y bs tx Snap
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep))].

split.
- exact(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x precompile_dispatch ls rt r y At Init Enter Run Flow).
- refine(world_bundle cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr End Align Span Dom Byte _ Before After Keep Old).
+ intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl _].
exact(run_keeps_key _ _ Cl (precompile_dispatch,en) C B _ _ Run).
Qed.
End Prologue.
End TrackCache.
End Qz3201.

Module Qz3202.
Import Qz3152 Qz314f.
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
Import Qz239f Qz21e5 Qz21e7 Qz260e Qz23e3 Qz23e2 Qz23e5 Qzd62 Qzdff Qz3 Qz2f5 Qz1247 Qz12c7 Qz13ae Qz46 Qze5 Qz13af Qzd8a Qz22 Qzd57 Qz45b Qz17 Qz2ff Qz945 Qz1b33 Qz467 Qz2ee Qz1b8e Qz19d Qz31f Qz7e Qz461 Qz51 Qz3115 Qz313b Qz3154 Qz1c44 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma paid_emit_bundle input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Ready x ->Step x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y /\account_snapshot x y bs tx.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After Init Old Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a _ Low.
refine(emitter_older_word input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap)) _)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite frame_slot_offset by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
split;[|exact(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep)].
refine(world_bundle cacheTag x y hp top bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Stop Align Span Dom Byte _ Before After Keep Old).
- intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[C B].
exact(run_keeps_key _ _ C (function_body guestFn_emit_transfer_log,x)(proj1 Mx) B _ _ Run).
Qed.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Both:=(fun x:S=>Ready x /\Step x).
Lemma paid_bundle_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B (Init & Old);split.
- exact(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- apply(pinned_operand cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Old].
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.

Lemma paid_prologue_bundle input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Both t /\account_snapshot p t bs tx) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p (fun u=>Both u /\account_snapshot p u bs tx) site(strlit "run_precompile")args) ->
Both z /\account_snapshot p z bs tx.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof prologue_effect_shared as Check.
set(Tracked:=fun u=>Both u /\account_snapshot p u bs tx).
assert(Data:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte (Ix & Sx);split;[exact(paid_bundle_data x y Eq Dom Byte Ix)|].
exact(account_snapshot_trans p x y bs tx Sx
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y (proj2 Ix) Dom Byte
(fun a _=>f_equal(fun d=>fst d a)Eq))). }
refine(checked_effects_sound prologue p Tracked Data prologue_mutates _ Mp _ Check p r z (reached_root _ _)(conj Init(account_snapshot_start p bs tx)) Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At (Prev & Sx) Enter Body Good.
assert(F:fresh_logs_above x child floor).
{ apply(fresh_log_fields_memory_frame p x child floor Fr Fresh).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At (ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ (proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(quiet_call_finishes_as_return x y (strlit "emit_transfer_log") args b ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x (set_locals ls(dec_clock x)) eq_refl (proj1 Prev))as TablesX.
destruct(paid_emit_bundle input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F Before After TablesX
(proj2(paid_bundle_data x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev)) Body)as(Pin & Snap).
split;[split;[|exact Pin]|].
+ exact(paid_emit_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F TablesX Body).
+ exact(account_snapshot_trans p x y bs tx Sx(account_snapshot_trans x (set_locals ls(dec_clock x)) y bs tx
(account_snapshot_frame x x (set_locals ls(dec_clock x)) bs tx eq_refl (account_snapshot_start x bs tx)) Snap)).
Qed.
End Prologue.
End TrackCache.
End Qz3202.

Module Qz3203.
Import Qz3152 Qz314f.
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
Import Qz1cb6 Qz3 Qz2f5 Qz2df Qz2d9 Qz352 Qz46 Qz2b2 Qze5 Qzd8a Qzd57 Qz2f0 Qz45b Qz17 Qz2ee Qz7e Qz50 Qz3140 Qz3115 Qz313b Qz3154 Qz13e8 Qz5 Qz1b1b Qz1b24 Qz2ed Qz162.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (bs pl rows n bo arr tx log buf msg fence first kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step:=(fun x:S=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Local Lemma paid_start_frame (x y:S):state_frame y=state_frame x ->Step x ->Step y.
Proof. exact(pinned_frame cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After). Qed.

Lemma paid_start_bundle (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Step z /\account_snapshot en z bs tx) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t /\account_snapshot s t bs tx.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(frame_start_bound_result _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before /\account_snapshot s before bs tx).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
destruct(Keep en z _ Site Entry B Logic.I)as(Pin & Snap).
exact(conj(paid_start_frame z before S0 Pin)
(account_snapshot_frame s z before bs tx S0(account_snapshot_trans s en z bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) Snap))).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S0.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(exception_catalog_footprint st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys & Words).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].

destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
destruct(Keep en z _ Site Entry B eq_refl)as(Pin & Snap).
pose proof(paid_start_frame z st Hst Pin)as Init.
pose proof(proj1 Init)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Hu:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite Keys by(left;reflexivity);exact H).
split.
2:{ refine(account_snapshot_frame s u before bs tx Res(account_snapshot_trans s st u bs tx
(account_snapshot_frame s z st bs tx Hst(account_snapshot_trans s en z bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) Snap))
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X st u hp Init H D Byte _))).
intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
apply(paid_start_frame u before Res).
refine(world_bundle cacheTag st u hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
H Hu Al (conj(N.le_refl _)Lim) D Byte _ Before After _ Init).
+ intros key [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
4:exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,st)(proj1 Mst) eq_refl _ _ Hand).
4:exact(Keys _ (or_intror(or_introl eq_refl))).
4:exact(Keys _ (or_intror(or_intror(or_introl eq_refl)))).
all:set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt"));
refine(run_keeps_key _ allow _ ((function_body guestFn_frame_exception),st)(proj1 Mst) _ _ _ Hand);vm_compute;reflexivity.
+ intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
destruct Pre as(R & Prev & Snap).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt ev);lia);lia.
}
split;[|exact(account_snapshot_frame s last t bs tx End(account_snapshot_trans s before last bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X before last Prev D Byte Low)))].
apply(paid_start_frame last t End).
apply(pinned_operand cacheTag before last bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Prev].
exact(conj G(conj D(conj Byte Low))).
Qed.
End Prologue.
End TrackCache.
End Qz3203.

Module Qz3204.
Import Qz314f Qz3152.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e66 Qz1f46 Qz22b1 Qz256a Qz1f47 Qz1a59 Qz2272 Qz1502 Qzd59 Qzd62 Qzdb Qz3 Qz2f5 Qz437 Qz12c7 Qz1bf Qze5 Qzdf8 Qz46b Qzd8a Qz22 Qz99a Qz1ebf Qzd57 Qzd06 Qzced Qz99b Qz45b Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz2e4 Qz9e5 Qz945 Qz2ee Qz1ec8 Qz19d Qz31f Qz1db0 Qz7e Qz12f9 Qz3115 Qz313b Qz31d8 Qz1a3 Qzf0b Qz5 Qz67b Qz1181 Qz1d Qz9ec Qz6b7.
Import Qz256b Qz256c.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).


Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem transfer_switch_reserved_snapshot buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>pinned_bundle cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start prologue en ->
witness_cache_after_workspaces start ws ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/reserved_address_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/reserved_address_key en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
runtime_tables_owning t bs tx anchor fence first X ->Step t /\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f46.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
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
destruct(ProofBatch0089.Qz1f47.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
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
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,separated_block_account_key block key \/reserved_address_key en block tx anchor fence first key ->
separated_block_account_key block key \/reserved_address_key m block tx anchor fence first key).
{ intros key [K|K];[now left|right;exact(reserved_address_key_keep en m _ _ _ _ _ _ Preserve K)]. }

intro Rt.
assert(Input:pinned_bundle cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(pinned_operand cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_ & item & address & inner & Place & Gap0 & JGap & High & Rows & Sep).
assert(Gap:journal_cache_gap j inner item).
{ intros b0 len c size [(-> & ->)|(q0 & I & Seg)] Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
destruct(transfer_placed_snapshot input ctxt s0 k ws item inner m t v lower buf address (pin_floor tx cacheTag) kb block pl rows n bo arr tx j anchor fence first sender recipient
D At Layout Gap AfterKey (conj Rows Place) Initial U P Run Time Sponge Sender Recipient
(Lift _ SR) (Lift _ RR) Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0))as((Next & Post) & Snap).
split;[|exact(account_snapshot_trans en m t block tx
(pin_low_snapshot cacheTag block pl rows n bo arr tx j buf anchor fence first ws kb X en m Old Dom
(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)) Snap)].
split;[exact Rt|].
exists item,address,inner;exact(conj Post(conj Gap0(conj JGap(conj High(conj Next Sep))))).
Qed.

Theorem transfer_switch_snapshot buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>pinned_bundle cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start prologue en ->
witness_cache_after_workspaces start ws ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/created_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
runtime_tables_owning t bs tx anchor fence first X ->Step t /\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
exact(transfer_switch_reserved_snapshot buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient
D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To
(readable_reserved _ _ _ _ _ _ _ SR) (readable_reserved _ _ _ _ _ _ _ RR)).
Qed.
Theorem transfer_switch_reserved buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>pinned_bundle cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start prologue en ->
witness_cache_after_workspaces start ws ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/reserved_address_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/reserved_address_key en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
runtime_tables_owning t bs tx anchor fence first X ->Step t.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT.
exact(proj1(transfer_switch_reserved_snapshot buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient
D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT)).
Qed.



End TrackCache.
End Qz3204.

Module Qz3205.
Import Qz3152 Qz314f.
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
Import Qz239f Qz22b1 Qz2404 Qz241d Qz28f0 Qz2425 Qz241f Qz2437 Qz29c0 Qz23e2 Qz242d Qz1a59 Qz1f42 Qzd59 Qzd62 Qzdb Qz2b9 Qz3 Qz2f5 Qz4ac Qz1 Qz2ef3 Qz1247 Qz12c7 Qz13ae Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qzdf8 Qzd8a Qz22 Qzd57 Qz2f0 Qz17 Qz946 Qz2ff Qz60f Qz1ec9 Qz19d Qzf5b Qz7e Qz12f9 Qz50 Qz3093 Qz315f Qz30ac Qz3140 Qz3201 Qz3202 Qz3203 Qz3204 Qz2f87 Qz3115 Qz313b Qz3154 Qz1a3 Qz5 Qz1d6a Qz1181 Qz1d Qzef0 Qz162 Qz1c8 Qz889 Qz5f.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma receipt_creation_bundle input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_frame_start)entry ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->Step entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->readable_key bs tx msg fence first entry recipient ->
Step final /\account_snapshot entry final bs tx.
Proof.
intros D start U P R Work Front Before After Bundle Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(paid_start_bundle cacheTag bs pl rows n bo arr tx log buf msg fence first kb ws X Before After entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C)as Key.
pose proof(creation_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) Key)as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
pose proof(launch_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) Key)as Rel.
pose proof(pinned_frame cacheTag entry p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Bundle)as Initial.
refine((fun result=>conj(proj2(proj1 result))(proj2 result))(paid_prologue_bundle cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first Before After input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ (conj Seed Initial) Body Flow Cut _
(paid_dispatch_bundle cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first input ctxt s0 k p child D Visit Act Fr Low Front Before After))).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(transfer_switch_snapshot cacheTag buf ws X kb input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Visit Work Initial Body Cut Act Fr (eq_trans(Cells _ _)Ptr)
(proj1 Seed) ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
Key site s args b ls rt Reach Here Enter outcome t Call Good
(proj1(Rel site s args b ls rt Reach Here Enter outcome t Call Good X (proj1 Initial))))as(Pin & Snap).
split;[split;[|exact Pin]|exact Snap].
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
Lemma creation_open_bundle ws kb sel input ctxt s0 k lower (a u e z last:S) ev rec bs pl rows n bo arr tx log buf msg fence first m v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached frame_dispatch_call a open_target z ->
start_bindings z ev rec m(n2w 2) ->scalar_locals z(strlit "csnap"::resume_args) ->
guest_arenas z ->creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel z ->
launch_for z msg ->evaluate(open_target,z)=(Some(panSem.Return v),last) ->
pinned_bundle cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot z last bs tx.
Proof.
intros D boot builder Work Front Before After U P Site DRun Time Fr Sep J0 Reach (_ & Ez & Cz & Cm & Kind) Sc Arena ((Bank & _ & _ & Ix & _) & Bundle & Previous) Launch Eval.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
destruct(launch_tables_at_live z bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(Tbl & Floor & cm & ca & sender & sp & fp & Cm0 & Target & K & From & Sender & _ & _ & Room & Ptr & _).
unfold has_word in Cm0;rewrite Cm in Cm0;injection Cm0 as <-.
destruct(executing_scratch_ptr z ev rec(proj1(proj1 Bank)))as(top & H & Bound0 & Cap).
rewrite Ptr in H;injection H as <-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_packet_site frame_dispatch_call a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & Other & Call & End).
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
destruct(prelude_frame_tables z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach (proj1 journal_globals_fixed));exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper;[exact From|rewrite frame_slot_offset by lia;lia]. }
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender
(preserve_reservations_trans z op entry _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)) Sender). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ At DRun Call)).

assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(De:memaddrs entry=memaddrs z)by(rewrite(reached_domain _ _ _ _ At);symmetry;exact(reached_domain _ _ _ _ Reach)).
assert(Be0:be entry=be z)by(rewrite(reached_byte_order _ _ _ _ At);symmetry;exact(reached_byte_order _ _ _ _ Reach)).
assert(Id:switch_heap entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Te)))as Fields.
unfold remaining_links;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Placed:pinned_bundle cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(receipt_creation_bundle entry bs pl rows n bo arr tx log buf kb ws sel msg fence first input ctxt s0 k lower entry final child cr m sender ca out
D U P (reached_trans _ _ _ _ _ _ Site At) Work Front Before After Placed Call TimeE Low Act C Fc Bottom Gap Link Order Fresh (conj Te Id) Journal Sent To SenderEntry (or_intror Ke))as(Fin & Snap).
assert(Dlast:memaddrs last=memaddrs final)by(now rewrite Dl,Df,De).
assert(Blast:be last=be final)by(now rewrite Bl,Bf,Be0).
assert(Older:forall q,w2n q+8<=scratchStart ->memory last q=memory final q).
{ intros;now rewrite(f_equal fst End:memory last=memory final). }
split.
- exact(pinned_operand cacheTag final last bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After
(conj(f_equal snd End)(conj Dlast(conj Blast Older))) Fin).
- refine(account_snapshot_trans z entry last bs tx _ (account_snapshot_trans entry final last bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel final last Fin Dlast Blast Older))).
refine(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z entry hp Bundle H De Be0 _).
intros q _ Bound0';change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
refine(world_bundle cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H (Hp hp H) Al
(conj(N.le_refl _)Lim) De Be0 _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0';change(w2n hp<=scratchStart)in Lim;apply Lower;lia.
Qed.
End TrackCache.
End Qz3205.

Module Qz3206.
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
Import Qz993 Qz2a0 Qz22b1 Qz2578 Qz25ac Qz256a Qz2625 Qz20fd Qz2416 Qz2606 Qz2157 Qzd62 Qzdb Qz3 Qz1 Qz2ee0 Qz2edf Qz1bf Qz22 Qzd57 Qz17 Qz2ff Qz7e Qz50 Qz51 Qz31d3 Qz313e Qz3159 Qz314f Qz1a3 Qz5 Qz67b Qz1181 Qz9fd Qz1d Qz9ec Qz6b0 Qz162 Qzd66 Qz889 Qz8c.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem creation_mark_snapshot (s t:S) bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->created_key s bs tx msg fence first addr ->
evaluate(function_body guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros builder M Before After I A K Run (R & item & address & L & (Placed & Cache) & Gap & J & High & Rows & Sep).
split.
2:{ rename M into Map,I into Ready,A into Addr,K into Safe.
rewrite created_mark_shape in Run.
destruct(returning_sequence created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply return_zero_state in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh created_row TxRows Member)as(pre & stored & post & TxRowsEq & (Slot & _)).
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
(f_equal (@memory_globals HostMemory.HostMemory) Entry)(f_equal (@memaddrs 64 HostMemory.HostMemory) Entry)(f_equal (@be 64 HostMemory.HostMemory) Entry)Ready)as LiveE.
refine(account_snapshot_frame s fin (empty_locals mid) bs tx Exit
(account_snapshot_trans s en fin bs tx (account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _)).
exact(tx_mutation_snapshot en fin bs pl rows n bo arr tx log builder msg fence first created_row (table_address row) value
(proj1 LiveE) Member Ce Me T (or_introl(ex_intro _ addr(ex_intro _ (n2w 1)(conj K(conj V Body)))))). }
destruct(resident_mark_created s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run)as(_ & Move & _).
split;[exact(Move sel R)|].
destruct(mark_created_layout s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(pin_floor tx cacheTag)L ws item kb addr ret
M Before After I A K Rows Cache Run)as(Next & Post).
exists item,address,L;refine(conj(conj _ Post)(conj Gap(conj J(conj High(conj Next Sep))))).
pose proof(proj1(cache_slot_below_block s ws bs item(proj1 Cache)Placed))as Base.
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;exact(resident_mark_early s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run cell ltac:(lia) Top).
Qed.

Theorem creation_clear_snapshot input ctxt initial k d (s t:S) bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call boot frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_destroy_storage)s ->
w2n(block_key_address bs)+64<=w2n log ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
created_key s bs tx msg fence first addr ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros D boot builder Root Path High I K J Run (RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Path)as Visit.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(child_indexed_destroy input ctxt initial k d s t bs pl rows n bo arr tx log builder msg fence first addr ret
D Root Path M I K J Run)as(_ & _ & (_ & Move) & _).

assert(Gap:journal_cache_gap log inner item).
{ intros b0 len c0 size [(-> & ->)|(q0 & In0 & Seg)] Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
destruct(cache_slot_below_block s ws bs item(proj1 Cache)Placed)as(Base & Span).
destruct(dispatch_table_bounds input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 I)J)
as(Order & Buf & Before & After & Cap).
split;[split;[exact(proj1(Move sel RT))|]|].
2:{ exact(clear_account_snapshot bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) boot s t ret inner ws item kb
Map Visit Base Span Gap Order High After I Buf Rows Cache Run). }
destruct(clear_layout_local bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) boot s t ret inner ws item kb
Map Visit Base Span Gap Order High After I Buf Rows Cache Run)as(Rend & Cend).
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
destruct I as(Rm & Idx & Floors & All).
destruct(returning_indexed_storage_clear_with_early s t bs pl rows n bo arr tx log builder msg fence first ret
M Rm Idx Floors All Order Buf Before After J Cap Run)as(_ & _ & _ & _ & _ & Early).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
End TrackCache.
End Qz3206.

Module Qz3207.
Import Qz31fa Qz3206 Qz314f.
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
Import Qz22b1 Qz2404 Qz2416 Qzd59 Qzd62 Qz198 Qzdb Qz1 Qz2ee0 Qz2edf Qz2ef3 Qz2eeb Qz436 Qz1bf Qz17 Qz946 Qz2ff Qz60f Qz7e Qz12f9 Qz3158 Qz3167 Qz3140 Qz3115 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_prelude_bundle sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(child_prelude,s)=(None,z) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s z bs tx.
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre Seed.
destruct(dispatch_table_bounds input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)
as(_ & _ & Before & After & _).
destruct(prelude_trace_run s z m ca (proj1 M) Cm Kind Cell Pre)as
(a & b & c & v & e & f & A & (At & _ & ret & Del) & B & (Ct & Addr & rv & Mark) & E & (Et & Arg & r & Inc) & F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite <-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd (proj1 journal_globals_fixed));exact J. }
destruct(prelude_frame_tables s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta & Ka).
destruct(child_indexed_destroy input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka (eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd) Del)
as(Tb & Kb & Step & High & DelKeep).
destruct(prelude_frame_tables b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & MarkKeep).
pose proof(created_key_keep c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(prelude_frame_tables v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te & Ke).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re (proj1 journal_globals_fixed))Jd).
destruct(creation_clear_snapshot cacheTag input ctxt s0 k d a b bs pl rows n bo arr tx log buf msg fence first ca ret ws kb sel
D Root Ra HighLog Ta Ka (eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd) Del
(pinned_frame cacheTag s a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After A Seed))as(Pb & Ab).
destruct(creation_mark_snapshot cacheTag c v bs pl rows n bo arr tx log buf msg fence first ca rv ws kb sel Mc Before After Tc Addr Kc Mark
(pinned_frame cacheTag b c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After B Pb))as(Pv & Av).
destruct(indexed_nonce_snapshot cacheTag sel ws kb input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log buf msg fence first r
D Work HighLog Root Re U P Me Te Arg (or_intror Ke) Je Floor Inc ltac:(lia)
(pinned_frame cacheTag v e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Pv))as(Pf & Af).
split;[exact(pinned_frame cacheTag f z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Pf)|].
pose proof(account_snapshot_trans s a b bs tx (account_snapshot_frame s s a bs tx A(account_snapshot_start s bs tx)) Ab)as Sb.
pose proof(account_snapshot_trans s c v bs tx (account_snapshot_frame s b c bs tx B Sb) Av)as Sv.
exact(account_snapshot_frame s f z bs tx F(account_snapshot_trans s e f bs tx (account_snapshot_frame s v e bs tx E Sv) Af)).
Qed.
End TrackCache.
End Qz3207.

Module Qz3208.
Import Qz314f Qz3152.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz22b1 Qz2404 Qz241e Qz29a7 Qzd59 Qzd62 Qzdb Qz2b9 Qz1 Qz2edf Qz2ef3 Qz2ef5 Qz1f27 Qz1bf Qz46 Qze5 Qz22 Qzd57 Qz1f28 Qz2ed3 Qz17 Qz2fd4 Qz2ff Qz60f Qzf5b Qz7e Qz12f9 Qz50 Qz3093 Qz3094 Qz3095 Qz315f Qz3091 Qz3207 Qz2fd5 Qz3140 Qz2f87 Qz3115 Qz313b Qz1a3 Qz5 Qz1d6a Qz1d Qzef0 Qz9ec Qz5f.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_throw_bundle sel ws kb input ctxt s0 k lower (a u w last e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
launch_for w msg ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
pinned_bundle cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot w last bs tx.
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Journal ((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous) Launch Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(launch_tables_at_live w bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & _ & _ & _ & _ & _ & Sp & _).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:indexed_start_for w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(indexed_exception_for msg w last ex(proj1 Mw)Seed Run)as(s & z & (_ & Kind & Name) & At & Frame & Pre & Data).
destruct(prelude_frame_tables w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts & Ks).
assert(Cms:has_word s(strlit "cm")m)by(unfold has_word;rewrite Name;exact Cm).
assert(CellS:gas_cell s m 32=panSem.Word ca)by(unfold gas_cell;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz & _ & B & _).
destruct(creation_prelude_bundle cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre
(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB))as(Pin & Snap).
assert(Dom:memaddrs last=memaddrs z)by(now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w)).
assert(Byte:be last=be z)by(now rewrite Bl,B,(f_equal be Frame:be s=be w)).
assert(Older:forall a,w2n a+8<=scratchStart ->memory last a=memory z a).
{ intros;now rewrite(f_equal fst Data:memory last=memory z). }
split.
- exact(pinned_operand cacheTag z last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (conj(f_equal snd Data)(conj Dom(conj Byte Older))) Pin).
- exact(account_snapshot_trans w s last bs tx (account_snapshot_frame w w s bs tx Frame(account_snapshot_start w bs tx))
(account_snapshot_trans s z last bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z last Pin Dom Byte Older))).
Qed.

Lemma creation_open_registered sel ws kb input ctxt s0 k lower (a u w mid e:S) ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
launch_for w msg ->evaluate(sc_call,w)=(None,mid) ->
exists child z last rv,reached frame_dispatch_call a open_target z /\
start_bindings z ev rec child(n2w 2) /\scalar_locals z(strlit "csnap"::resume_args) /\
guest_arenas z /\creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel z /\
launch_for z msg /\evaluate(open_target,z)=(Some(panSem.Return rv),last) /\state_frame mid=state_frame last /\account_snapshot w z bs tx.
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal ((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous) Launch Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(normal_sc_open w mid ev rec(proj1 Mw)(proj2(launch_forget w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)
as(child & s & z & caller & last & rv & Same & Seed & Kind & Names & R & Frame & Pre & Data & At & Bind & RunO & Exit & Keys).
subst caller.
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(rebind_launch_for w s msg Frame Seed Launch)as Start.
destruct(launch_tables_at_live s bs pl rows n bo arr tx log builder msg fence first Start
(lookup_indexes_frame w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:prelude_indexed s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(indexed_prelude_parent input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base (qbb_frame e w s ev rec Frame Bank) Pre))as Iz.
pose proof(creation_prelude_packet bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(executing_scratch_ptr s ev rec(proj1(proj1(qbb_frame e w s ev rec Frame Bank))))as(top & H & Bound & Cap).
rewrite Sp in H;injection H as <-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(creation_above a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q & W).
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,a))))by(now rewrite Body).
destruct(creation_prelude_bundle cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre
(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB))as(Pin & Snap).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj
(creation_open_arenas input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO (conj Exit(account_snapshot_trans w s z bs tx (account_snapshot_frame w w s bs tx Frame(account_snapshot_start w bs tx)) Snap))))))))).
{ pose proof(proj1(dispatch_table_bounds input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path (proj1 T) J))as Order.
split;[|exact(conj Pin(account_snapshot_trans a w z bs tx Previous
(account_snapshot_trans w s z bs tx (account_snapshot_frame w w s bs tx Frame(account_snapshot_start w bs tx)) Snap)))].
refine(conj Iz(conj Q(conj W(conj(indexed_transfer_lookup z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(packet_reservations_trans a w z _ _ _ _ _ _ Pack
(packet_reservations_trans w s z _ _ _ _ _ _ (packet_reservations_frame w s _ _ _ _ _ _ Frame) Step)). }
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a open_target z _ D Root Visit (proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path (proj1 journal_globals_fixed)))J)).
- unfold has_word;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(created_key_keep s z _ _ _ _ _ _ All Cr)].
- unfold has_word;rewrite Names by (right;left;reflexivity);exact MarkS.
- unfold has_word;rewrite Names by (right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End TrackCache.
End Qz3208.

Module Qz3209.
Import Qz3177 Qz314f.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz242d Qzd62 Qzdb Qz3 Qz1b19 Qz17c2 Qz436 Qz1bf Qz473 Qz113c Qz22 Qzd57 Qz2edb Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz12f9 Qz50 Qz3200 Qz3205 Qz2fd1 Qz3208 Qz2fcf Qz2fe0 Qz3140 Qz3115 Qz1b90 Qz1a3 Qz5 Qz1d6a Qz1d Qz9ec Qz2f3f Qz1175 Qz1173 Qz889 Qz5f.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_dispatch_bundle sel ws kb root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first buf op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
(op=240 \/op=245) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec) ->
gas_cell a ev 168=gas_cell a msg 152 ->linked_slot a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz314f.account_snapshot a u bs tx.
Proof.
intros D start builder Work High Front Before After Fetch U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
refine(launch_dispatch_snapshot cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb sel Ma Before After (or_introl Op) Fetch Body _).
intros e t r At Eq Run Flow _.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:function_body(opcode_decl op)=creation_handler d)by(rewrite Kind;destruct d;reflexivity).
rewrite Decl in At,Run.
pose proof(Ready d e Kind At Eq)as Ctx.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site At))as Me.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj2(receipt_handler_sender input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low (proj1 X) Fr Gap Pb Arena (proj1(proj2(proj2 Layout))) Target Link Init Journal Fields Links d e At Eq))as Sender.
split.
2:{ intros ex Bad;subst r.
destruct(creation_op_parent input ctxt s0 k lower a u e t d ev rec _ D U P Site At Body Low
Me Fr Gap Ctx Run eq_refl)as[(((St & _) & _) & _)|((v & Bad) & _)];[|discriminate Bad].
destruct(executing_scratch_ptr t ev rec St)as(sp & _ & L & H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))). }
refine(creation_bundle_exit cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first buf d r
D Work Front Before After Seed High Journal U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender _).
intros w mid v Hit Live Launch Test [->|(ex & ->)].
- destruct(creation_open_registered cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site Hit Body Low Fr Gap Journal Live Launch Test)
as(child & z & last & rv & Vis & Bind & Keys & Ga & Lz & SeedZ & Call & Exit & Snap).
destruct(creation_open_bundle cacheTag ws kb sel input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log buf msg fence first child rv
D Work Front Before After U P Site Body Low Fr Gap Journal Vis Bind Keys Ga Lz SeedZ Call)as(Pin & Step).
exact(conj(pinned_frame cacheTag last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Pin)
(account_snapshot_frame w last mid bs tx Exit(account_snapshot_trans w z last bs tx Snap Step))).
- exact(creation_throw_bundle cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first ex
D Work High Before After U P Site Hit Body Low Journal Live Launch Test).
Qed.
End TrackCache.
End Qz3209.

Module Qz320a.
Import Qz3177 Qz314f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1ace Qz2081 Qz21b1 Qz242d Qz1a59 Qzd62 Qz1b19 Qzd91 Qz1bf Qz1c5 Qz1c2 Qz2e3 Qz113c Qz22 Qz17 Qz13a3 Qz2ea9 Qz60f Qz7e Qz50 Qz2e71 Qz3209 Qz2fcf Qz30f2 Qz30ef Qz3115 Qz3040 Qz3143 Qz1b90 Qz1a70 Qzf0b Qz5 Qz1d Qz1197 Qz2f1f Qz2f3f Qz5f.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_dispatch_storage input ctxt s0 k lower (x u:S) pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X0 owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=frame_call_state(before_selection(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=240 \/op=245) ->runtime_tables_owning x bs tx msg fence first owns ->
receipt_journal a bs pl rows n bo arr tx log builder msg fence first ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer x ev ->guest_arenas a ->
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec) ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X0 ->
pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X0 /\Qz314f.account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op RuntimeAtX
(Tables & _ & Before & After & ActWarm & IxLive & CallerLinks & Jname & _) Store C Nest X Buf Arena K Target Chain Ready Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
pose proof(buffer_data_transfer x a ev eq_refl Buf)as Pb.
pose proof(proj1 X)as Ex.
pose proof(active_warm_frame bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)
as(_ & Links & W1 & W2).
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site (handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & Fit & _ & _ & _ & _ & Bs & Ts & _).
pose proof(dispatch_key_gap input ctxt s0 k a bs tx log D M Site Bs Ts Jname Fit)as KeyGap.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl (Store ev rec tail C))as Entry.
destruct(receipt_cache_at_dispatch input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Entry) K)
as(_ & w & old & _ & Work & _ & _ & _ & Cache & _).
pose proof Seed as(_ & item & _ & _ & (_ & Pref) & _).
destruct(live_cache_unique a ws item w old (proj1 Pref)(proj1 Cache))as(-> & _).
destruct(CallerLinks bs tx Bs Ts)as(Fields & Rows & _).
refine(creation_dispatch_bundle cacheTag X0 ws kb root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first buf op
D Work KeyGap (proj1 Work) Before After Fetch U P Site Op Call Low Nest X Arena Pb Lay Target Chain Ready _ _ Jname Fields Rows Seed).
- rewrite !load_cell_word;exact(f_equal panSem.Word (proj1 Links)).
- pose proof RuntimeAtX as R.
destruct ActWarm as(c & cr & r & t & _ & _ & _ & _ & _ & (floor & Access) & L & H).
intros h Ptr.
destruct(rebase_child_rows_to_runtime a bs tx h msg fence first owns c floor r t (preserve_reservations_frame x a bs tx msg fence first eq_refl owns R) Ptr Access L H)
as(A & _ & _ & _ & Ra & _).
exists r;split;[rewrite A,L;apply load_cell_word|exact Ra].
Qed.
End TrackCache.
End Qz320a.

Module Qz320b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2371 Qz2252 Qz2370 Qz236d Qz224f Qz2078 Qzf0a Qzf6c Qzf91 Qz2f07 Qz13ce Qz1bf Qze5 Qz11d2 Qz473 Qz17 Qzf88 Qz2076 Qz2ff Qz2f25 Qz1cd9 Qz31f Qz7e Qz50 Qz30b9 Qz1a3 Qzd6c Qz5 Qzf70 Qz2080 Qz2075 Qz1ad2 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Theorem paid_bundle_warm_origin (s e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->opcode_decl op=f0 ->
mapped e ->state_frame e=state_frame(dispatch_entry s(n2w op)) ->
frame_record ev ->executing_stack_state s ev rec ->guest_arenas s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
inner_read_setup (funds_setup op)e P ->
forall site x args p ls rt,reached(funds_setup op)e site x ->calls_here site(strlit "warm_address")args ->
Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
message_setup_state x ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
setup_key (set_locals ls(dec_clock x)) ev.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(setup_at_entry s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(funds_scan op Op)as(Cut & Only & Scan & _).
destruct(chain_reach wcall wcx(masked_operand_name op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe (or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(wcall_here _ _ _ Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz Scan).
assert(Code:inner_read_setup (funds_rest op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh (reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(paid_warm_cost op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(paid_at_marker op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe (or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(wcall_here _ _ _ Here eq_refl))as(Px & Kx).
assert(Word:setup_key (set_locals ls(dec_clock x)) ev).
{ destruct(wmark(masked_operand_name op)site)eqn:Mk.
- apply wmark_shape in Mk;subst site;destruct Here as(_ & <-).
apply(setup_masked_key x ev ls Fe (proj1 Px));exact(warm_actual_operand x _ _ p ls rt (path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(funds_other_warm op e x site args Op M At Here Mk)as(-> & ->).
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (proj1(paid_route op Op))
e x delegated_warm (proj1 M) At eq_refl)as(mid & Price & Tail).
destruct(paid_price_reached op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm & _) & _).
destruct(priced_relative (paid_tail op) _ e mid x (masked_operand_name op) ev rec ev bs pl rows n bo arr tx log builder msg fence first
(proj1(proj2(paid_route op Op))) ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad) M Fe Fe (or_introl eq_refl)Cb Price Pm Tail)as(key & Word & Rel).
exists key;split;[|exact Rel];exact(warm_actual_operand x _ key p ls rt (path_mapped _ _ _ _ Mz Rs)Word Enter). }
exact(conj Px Word).
Qed.
End Qz320b.

Module Qz320c.
Import Qz314f Qz3152.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz2365 Qz2252 Qz242d Qz1a59 Qz2257 Qzd62 Qz1ca3 Qzf0a Qzdb Qz3 Qz1569 Qz2f4 Qz1b19 Qz436 Qz1bf Qz46 Qz2bf Qz11d2 Qz2e3 Qz248 Qz473 Qz113c Qzd57 Qz45b Qz2edb Qz2ed8 Qz1f24 Qz17 Qz946 Qz971 Qz13a3 Qz2ff Qz2f08 Qz2f23 Qz2f30 Qz60f Qz31f Qz7e Qz461 Qz50 Qz51 Qz31f5 Qz31f4 Qz320b Qz31ec Qz31f3 Qz3115 Qz1a3 Qzd6c Qz5 Qz1d Qz162 Qz2080 Qz1ad2 Qz5f Qz4b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma paid_bundle_reads input ctxt s0 k lower (s u h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz1d.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
let Q:=bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(f=strlit "get_account" ->sender_site site=true) ->
reached(funds_setup op)h site x ->calls_here site f args ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->Qz7e.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->
((f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first) ->
preserves_reservations x z bs tx msg fence first /\Layout z /\account_snapshot x z bs tx) ->
forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->Qz2257.sender_site site=true ) ->
setup_snapshot_call cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X (before_mark funds_mark(function_body f0)) site f args.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Wr.
pose proof(proj1 Inv)as Ex.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(paid_dispatch_read input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args Name Here Sender x p ls rt rv z At Ix Enter Eval Good.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ (reached_root (function_body f0) h) At Here)as(site' & Path & Call).
assert(Visit:reached(function_body f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
exact(bundle_setup_expand_snapshot cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv
(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site LocalSite) Call
(path_mapped _ _ _ _ Ms LocalSite) Fr Gap Enter Eval Good Before After Ix). }
assert(Wm:member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 Mh)cc_no_alive At)as No.
subst f;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
pose proof Lay as(Floor & Order & Ind & Handles).
assert(J:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(setup_at_dispatch s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(paid_bundle_warm_origin s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as((_ & _ & _ & _ & R) & Key).
exact(bundle_setup_warm_snapshot cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At) Fr Gap Before After R Enter Eval Good Key Ix). }
pose proof(reached_trans _ _ _ _ _ _ Hit Visit)as Reach.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Body Eval))as Lz.
destruct Ix as((((R & St & Bank & Cell) & Old & High) & BG) & Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(paid_record_writers x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here
x p ls rt rv z At Bx Enter Eval Good)as(((Sz & _) & Bz) & Keep).
enough(Result:preserves_reservations x z bs tx msg fence first /\Layout z /\account_snapshot x z bs tx).
{ destruct Result as(Res & Next & Snap);split;[|exact Snap].
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold gas_cell;rewrite Keep;[exact(Record i I)|rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(regions_compose h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+ intros b c A B;unfold gas_cell in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+ rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr site f args x p ls rt rv z _ Sender At Here Reach Bx Old Enter Eval Good Lz _).
- destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(handler_setup_writer f W Ne Nw).
- intro Kind.
refine(fixed_paid_handler_seed input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Qz320c.

Module Qz320d.
Import Qz314f Qz3152.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz23c8 Qz23ca Qz2245 Qz2316 Qz1f44 Qz223e Qz2244 Qz1ca3 Qz3 Qz13d6 Qz13ce Qz1bf Qze5 Qz248 Qzd8a Qz1c32 Qzd57 Qz45b Qz45f Qz1f24 Qz191 Qz17 Qz946 Qz60f Qz1911 Qz7e Qz50 Qz51 Qz3140 Qz3115 Qz1a3 Qz5 Qz1d Qz96d Qz5f Qz64.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_bundle_exit input ctxt s0 k lower (s h t:S) f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot s x bs tx in
(forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre) ->
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->rjbL h ev rec pre ->Layout pre ->Layout mid) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Before After Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
assert(Reject:forall pre,rjbL h ev rec pre ->Layout pre ->rejection_tail pre t ev ->
Layout t /\driver_stack_placed t).
{ intros pre ((Ex & _) & _) (L & Snap) Tail.
destruct(creation_site pre ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Watch:copy_watch pre pre bs tx msg fence first ev rec (ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[split;[exact(refund_bundle cacheTag pre t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Path L)|exact(account_snapshot_trans s pre t bs tx Snap (pin_refund_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre t L Path))]|].
exists ev,rec;auto. }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(funds_run h t f0 r ev (fun _=>True) Kind Shape Exec (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & L).
destruct(Reject t LiveP L(rejection_tail_same t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & L).
destruct(classic(rejection_tail pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP L Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(function_body f0)h begin_generic en ->guest_arenas en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys A) _).
destruct(evaluate(begin_generic,en))as[res z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Here Exec E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(funds_success f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
split;[|rewrite Eq;intros;discriminate].
destruct(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP L)as(Pin & Snap).
exact(conj(pinned_frame cacheTag mid t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Back Pin)
(account_snapshot_frame s mid t bs tx Back Snap)).
Qed.
End Loss.
End TrackCache.
End Qz320d.

Module Qz320e.
Import Qz2322 Qz3152 Qz314f.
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
Import alignment.
Import Parameters.
Import Qzf61 Qz21c5 Qz2323 Qz2257 Qz21c7 Qz1ca3 Qzdb Qz3 Qz13ce Qze5 Qz2bf Qz248 Qz113c Qzd57 Qz45f Qz1f24 Qz17 Qz971 Qz31f Qz461 Qz31f3 Qz3115 Qz313b Qz5 Qz5f Qz64.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque evaluate guest_table guestAst.

Section Prefix.
Context (h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x /\above_active_frame h x ev).
Lemma paid_bundle_prefix f0 pre r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state h ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer h ev ->guest_arenas h ->Layout h ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->Qz2257.sender_site site=true) ->
setup_snapshot_call cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X (before_mark funds_mark(function_body f0)) site f args) ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
rjbL h ev rec pre /\Layout pre /\Qz314f.account_snapshot h pre bs tx /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(setup_log_site h ev rec 88 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 88)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Tracked:=fun x=>Extra x /\Qz314f.account_snapshot h x bs tx).
assert(Move:forall x y,setup_plain x y ev ->Tracked x ->Tracked y).
{ intros x y (Heap & _ & Above) ((L & High) & Snap);split.
- split;[exact(pinned_operand cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(_ & Dom & Byte & Low).
exact(account_snapshot_trans h x y bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((copy_watch h pre bs tx msg fence first ev rec a /\Tracked pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\
record_words h pre rec).
{ refine(paid_record_watch h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit (((Watch & Ext & Snap) & BG) & Rec) Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit (conj(conj(conj Watch Ext)BG)Rec) Enter Body Good)
as((((Wz & ExtZ) & BGz) & RecZ) & Next).
exact(conj(conj(conj Wz(conj ExtZ(account_snapshot_trans h x z bs tx Snap Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(account_snapshot_start h bs tx)]. }
destruct Inv as((((_ & Stack & _ & Word) & (L & High) & Snap) & BG) & Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap Word))).
intros q [[(i & I & ->)|Up] _];[apply Record;lia|exact(High q Up)].
Qed.
End Prefix.
End TrackCache.
End Qz320e.

Module Qz320f.
Import Qz1d6f.
Import Qz314f Qz3152.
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
Import alignment.
Import Parameters.
Import Qz2388 Qz1f44 Qz2257 Qz1ca3 Qzdb Qz3 Qz13cd Qz13ce Qz1b19 Qz436 Qz1bf Qz2bf Qzdf8 Qz2e3 Qz248 Qzd8a Qz473 Qz113c Qzd57 Qz45b Qz45f Qz1f24 Qz191 Qz17 Qz971 Qz13a3 Qz2ff Qz60f Qz1911 Qz31f Qz7e Qz461 Qz50 Qz51 Qz3140 Qz320d Qz320e Qz31f3 Qz3115 Qz313b Qz5 Qz1d Qz1197 Qz2db Qz96d Qz162 Qz5f Qz4b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma paid_bundle_sites input ctxt s0 k lower (s h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz1d.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->Qz2257.sender_site site=true) ->
setup_snapshot_call cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X (before_mark funds_mark(function_body f0)) site f args) ->
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->rjbL h ev rec pre ->log_between en ev rec ->current_chain en ev rec tail ->
guest_arenas en ->Qz13ce.executing_stack_state en ev rec ->
(exists stop,heap_ptr_at mid stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
Layout en ->Layout mid /\account_snapshot en mid bs tx) ->
(Layout t /\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms (_ & _ & Chain) N Inv Hp Layout Seed Buf Arena Wr Push.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
pose proof(f_equal (@memory_globals HostMemory.HostMemory)Eq:memory_globals h=memory_globals s)as MG.
assert(Ah:guest_arenas h)by(unfold guest_arenas,arena_pointers;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
assert(Prefix:forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\(Layout pre /\account_snapshot s pre bs tx) /\gas_cell pre ev 88=gas_cell s ev 88).
{ intros pre result E Fl.
destruct(paid_bundle_prefix cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre result Kind
(path_mapped _ _ _ _ Ms Hit) Fr Gap (executing_stack_data s h ev rec MG(proj1 Inv)) Before After
(buffer_data_transfer s h ev MG Buf) Ah
(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)
Wr E Fl)as(L & Q & Snap & Log).
refine(conj L(conj (conj Q(account_snapshot_trans s h pre bs tx
(account_snapshot_frame s s h bs tx Eq(account_snapshot_start s bs tx)) Snap)) _));rewrite Log;exact(f_equal(fun x=>gas_cell x ev 88)Eq).
}
refine(paid_bundle_exit cacheTag input ctxt s0 k lower s h t f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Kind Eq Run Flow Before After Ms Fr Gap (proj1 Inv) _ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank & Q & _);exact(conj Bank Q).
- intros pre u en mid v E Path Data0 Ret At Act Same Launch Fin Args Live (Q & Snap).
pose proof(eq_trans Data0(eq_sym Same))as Data.
destruct(Hp v Ret)as(stop & Ptr & Al & Max).
pose proof Live as((Ex & Obs) & _).
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Ex)as St.
assert(Log:log_between en ev rec).
{ intros p Cell;apply(log_between_packet s ev rec (proj1(proj1(proj2 Inv))) p).
rewrite <-(proj2(proj2(Prefix pre None E I))).
unfold gas_cell;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:current_chain en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(transport_spill_links s en ev rec _ _ Chain (proj1(nested_link_cells _ _ _ _ _ N))).
intros q W;rewrite <-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(End:heap_ptr_at mid stop)by(change(heap_ptr_at(state_frame mid)stop);rewrite <-Fin;exact Ptr).
assert(Heap:operand_heap pre en).
{ destruct(evaluate_invariants _ _ _ _ E)as(D0 & _ & B0 & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
refine(conj(eq_sym(f_equal snd Data))(conj _(conj _ _))).
* rewrite D0,(proj2 Mh);exact(proj2(path_mapped _ _ _ _ Mh At)).
* rewrite B0;exact(reached_byte_order _ _ _ _ At).
* intros;now rewrite(f_equal fst Data:memory pre=memory en).
}
destruct Heap as(Glo & Dom & Byte & Low).
assert(Aen:guest_arenas en).
{ unfold guest_arenas,arena_pointers;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj2(proj2 Live)).
}
destruct(Push pre u en mid v E Path Data0 Ret At Act Same Launch Fin Args Live Log Cs Aen St (ex_intro _ stop(conj End(conj Al Max)))
(pinned_operand cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After (conj Glo(conj Dom(conj Byte Low))) Q))as(Pin & Next).
exact(conj Pin(account_snapshot_trans s en mid bs tx (account_snapshot_trans s pre en bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre en Q Dom Byte Low)) Next)).
Qed.
End TrackCache.
End Qz320f.

Module Qz3210.
Import Qz314f Qz3152.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2252 Qz2388 Qz1f44 Qz242d Qz1a59 Qz2257 Qzd62 Qz1ca3 Qzf0a Qz3 Qz13ce Qz1b19 Qz1bf Qz2e3 Qz248 Qzd8a Qz473 Qz113c Qzd57 Qz45b Qz2edb Qz1f24 Qz191 Qz17 Qz946 Qz13a3 Qz60f Qz1911 Qz31f Qz7e Qz12f9 Qz50 Qz51 Qz31f8 Qz320c Qz320f Qz31f3 Qz3115 Qzd6c Qz5 Qz1d Qz9ec Qz96d Qz162 Qz1ad2 Qz5f Qz4b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma paid_bundle_accounts input ctxt s0 k lower (s u h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz1d.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
let Q:=bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
(f=strlit "get_account" ->sender_site site=true) ->
reached(funds_setup op)h site x ->calls_here site f args ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->Qz7e.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->
preserves_reservations x z bs tx msg fence first /\Layout z /\account_snapshot x z bs tx) ->
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->rjbL h ev rec pre ->log_between en ev rec ->current_chain en ev rec tail ->
guest_arenas en ->Qz13ce.executing_stack_state en ev rec ->
(exists stop,heap_ptr_at mid stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
Layout en ->Layout mid /\account_snapshot en mid bs tx) ->
(Layout t /\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Wr Push.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(paid_bundle_sites cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P (N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Body Run)) Op Eq Run Flow (proj1 Work) Before After Ms Chain N Inv Hp Seed Buf Arena _ Push).
refine(paid_bundle_reads cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Body Low Fa Op Eq Run Flow (proj1 Work) Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Enter Eval Good Lz Index.
destruct(classic(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost"))as[Kind|Other].
- exact(bundle_code_snapshot cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz (Index Kind)).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Names Other;tauto) Sender At Here Reach Bx Old Enter Eval Good Lz).
Qed.
End TrackCache.
End Qz3210.

Module Qz3211.
Import Qz315d Qz314f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2365 Qz2252 Qz1a59 Qzd62 Qz1ca3 Qzf0a Qz3 Qzf6c Qz1569 Qze7e Qz2f07 Qz13ce Qz1bf Qz46 Qze5 Qz11d2 Qz473 Qzd57 Qz45b Qz2ed3 Qz2edb Qz1f2a Qz17 Qz946 Qz2ff Qz2f2a Qz60f Qz19d Qz31f Qz7e Qz12f9 Qz50 Qz51 Qz31e0 Qz31ca Qz3140 Qz3115 Qz1a3 Qz5 Qz1d Qz1a2 Qz2080 Qz1ad2 Qz5f Qz4b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_bundle_alive input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(funds_setup 241)e site x ->
Qz7e.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->finish_or_error res ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
preserves_reservations x fin bs tx msg fence first /\
pinned_bundle cacheTag fin bs pl rows n bo arr tx log buf msg fence first ws kb X /\ account_snapshot x fin bs tx.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed.
destruct(cut_invocation_anchor a u e x fin funds_mark _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(paid_code_success input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call alive_clear
D U Saved (or_introl eq_refl) M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(alive_path_frame _ paid_alive_path _ _ _ (path_code _ _ (proj1 M) _ _ Rz) Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(lookup_indexes_frame z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(funds_alive_operand 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) M Fe (proj1 J) site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & High & Rows & Sep).
assert(Keep:preserves_reservations inner fin bs tx msg fence first).
{ intros own R;exact(proj1(receipt_alive_packet X input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D (reached_trans _ _ _ _ _ _ Site Rp) U Saved Lz Floor Ien Arg Range Run own R)). }
destruct(alive_rows_placed input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) _ ws item items
D Site Rp U Saved Lz Floor Before After Work Ien Arg Range (conj Rows Place) Run)as((Next & Post) & Snap).
split;[exact(preserve_reservations_trans x inner fin _ _ _ _ _ (preserve_reservations_frame x inner _ _ _ _ _ eq_refl) Keep)|].
split;[|exact(account_snapshot_trans x inner fin bs tx
(account_snapshot_frame x x inner bs tx eq_refl(account_snapshot_start x bs tx)) Snap)].
split;[exact(Keep X RT)|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Qz3211.

Module Qz3212.
Import Qz315d Qz314f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz22b1 Qz2252 Qz225b Qz242d Qz1a59 Qz2257 Qzd62 Qz1ca3 Qzf0a Qz3 Qze7e Qz13ce Qz1bf Qze5 Qzd8a Qz473 Qz113c Qz22 Qzd57 Qz1192 Qz45b Qz2edb Qz1f2a Qz17 Qz1aa8 Qz1aa4 Qz2ff Qz2f08 Qz2f3c Qz2f0f Qz60f Qz31f Qz7e Qz12f9 Qz50 Qz3164 Qz3156 Qz31e1 Qz3115 Qz2041 Qz1a3 Qzd6c Qz5 Qz1d Qz1a2 Qz1ad2 Qz5f.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_bundle_sender input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
sender_site site=true ->calls_here site(strlit "get_account")args ->
forall x p ls rt r z,reached(funds_setup op)e site x ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
preserves_reservations x z bs tx msg fence first /\
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X /\ account_snapshot x z bs tx.
Proof.
intros D start builder Work Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl Seed.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(cut_invocation_anchor a u e x z funds_mark _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(sender_lookup_address op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr Ev At Yes Here En Ix (runtime_readable_sender op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a x addr Reg Key)))as(key & Key & Arg).
assert(Res:preserves_reservations x z bs tx msg fence first).
{ intros own R;exact(proj1(receipt_lookup_packet X input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ Me At) En Run Fl (proj1 Lay) Ix
(or_introl(readable_key_reads bs tx msg fence first x key Key (proj2(proj2 Ix)))) Arg own R)). }
split;[exact Res|].
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct Seed as(RT & item & address & items & Place & Gap0 & Loc & High & Rows & Sep).

destruct En as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(destruction_same bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) kb ws item items Before After x en eq_refl (conj Rows Place))as(Old & Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Mode:account_key_phase true en tx key /\ account_block_key en bs key \/
table_resident_key_at en tx 8 20 key /\table_resident_key_at en bs 72 20 key).
{ destruct Key as[SeparateKey|New].
- assert(Mode:lookup_key en bs tx key).
{ destruct SeparateKey as[KeyLow|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first key Ien KeyLow)|now left]. }
left;exact(key_facts_of_lookup en bs tx key (proj2(proj2 Ien)) Mode).
- right;exact(created_key_reads en bs tx msg fence first key
(created_key_keep x en _ _ _ _ _ _ (preserve_reservations_frame x en _ _ _ _ _ eq_refl) New)(proj2(proj2 Ien))). }
destruct(dispatch_getter_rows_placed input ctxt s0 k lower a en z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items key rv ws item kb
D M0 Site Rp U P (conj Cache Old) Before After (proj1 Lay) Work Mode Arg Run Lz)as(Post & Next).
split;[split;[exact(Res X RT)|]|].
2:{ exact(account_snapshot_trans x en z bs tx (account_snapshot_frame x x en bs tx eq_refl(account_snapshot_start x bs tx))
(get_account_snapshot_mode input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) U P Run Lz (proj1 Lay) (proj1 Ien) key Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run).
Qed.
End TrackCache.
End Qz3212.

Module Qz3213.
Import Qz314f Qz3152.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qz1f44 Qz242d Qzd62 Qz1ca3 Qzf0a Qz3 Qz13ce Qz1b19 Qz1bf Qz2e3 Qz248 Qzd8a Qz473 Qz113c Qzd57 Qz45b Qz2edb Qz1f24 Qz191 Qz17 Qz13a3 Qz2ff Qz2f08 Qz60f Qz1911 Qz7e Qz12f9 Qz50 Qz51 Qz3210 Qz3211 Qz3212 Qz31f3 Qz3115 Qzd6c Qz5 Qz1d Qz9ec Qz96d Qz162 Qz1ad2 Qz5f Qz4b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma paid_bundle_to_launch input ctxt s0 k lower (s u h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz1d.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
let Q:=bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->rjbL h ev rec pre ->log_between en ev rec ->current_chain en ev rec tail ->
guest_arenas en ->Qz13ce.executing_stack_state en ev rec ->
(exists stop,heap_ptr_at mid stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
Layout en ->Layout mid /\account_snapshot en mid bs tx) ->
(Layout t /\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Push.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(paid_bundle_accounts cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _ Push).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Enter Eval Good Lz.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Names as[->|[-> ->]].
- exact(paid_bundle_sender cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low Op Mh Eq Fr Gap (proj1 Inv) Arena Lay Links W1 W2 Buf RM Targ (Sender eq_refl) Here
x p ls rt rv z At Enter Eval Good Old).
- pose proof(paid_dispatch_read input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap (proj1 Inv) Arena Lay Links W1 W2)as Cbk.
exact(paid_bundle_alive cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low eq_refl Mh Eq Fr Gap (proj1 Inv) Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old).
Qed.
End TrackCache.
End Qz3213.

Module Qz3214.
Import Qz3152 Qz314f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz22b1 Qz2252 Qz260f Qz2444 Qz242d Qzd62 Qz17dc Qzf0a Qz3 Qz1b19 Qz1bf Qzdf8 Qz2e3 Qzd8a Qz473 Qz113c Qzd57 Qz45b Qz2edb Qz17 Qz946 Qz13a3 Qz2ff Qz60f Qz1911 Qz7e Qz12f9 Qz50 Qz3213 Qz10a4 Qz31f3 Qz2ff3 Qz3115 Qz1a3 Qzd6c Qz1a51 Qz5 Qz1181 Qz1d Qz9ec Qz96d Qz162 Qz1c8 Qz1ad2 Qz5f Qz4b.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma paid_bundle_opening input ctxt s0 k lower (s u h t:S) op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz1d.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
let Q:=bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall h,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry s(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
indexed_transfer_tables pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
(forall en mid,
reached frame_dispatch_call s begin_generic en ->lower<=clock mid ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys en en bs tx msg fence first ->paid_layout_entry en mid rec ->
(exists stop,heap_ptr_at mid stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
Layout en ->Layout mid /\account_snapshot en mid bs tx) ->
(Layout t /\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Journal Fields Push.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(paid_bundle_to_launch cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _).
intros pre v en mid val Prefix (tgt & Path) Data Ret Reach Act Same0 Call End Args Live Between Cs Ga St Stop Len.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(receipt_sender_tables input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap (proj1 Inv) Arena Lay Links W1 W2 Buf RM Targ Journal Fields h Hit Eq pre Prefix Time)as(Tables & Log & Key).
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Eq:globals h=globals s);exact(proj1(proj1(proj1 Inv)))).
destruct(paid_keys_from_path h pre v en ev f0 tgt bs tx msg fence first Kind (path_mapped _ _ _ _ Ms Hit) Fr Ev Path Data Args Key)
as(sender & recipient & From & To & Sender & Recipient).
pose proof(eq_trans Same0(eq_sym Data))as Same.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B & _).
assert(Pass:forall addr,readable_key bs tx msg fence first pre addr ->readable_key bs tx msg fence first en addr).
{ intros addr [K|K];[now left|right].
refine(created_key_keep pre en bs tx msg fence first addr _ K).
intros owns R.
refine(runtime_tables_heap_frame pre en bs tx msg fence first owns R _ _ _ _).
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
refine(Push en mid At (N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Call)) Call Ien Jen Keys _ Stop Len).
refine(paid_layout_opening en en mid ev rec tail root stack (path_mapped _ _ _ _ Ms At) Ga eq_refl Fr Gap St Cs N Between _ Call).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
exact(conj Ien(conj Jen(conj From(conj To(conj (Pass sender Sender)(Pass recipient Recipient)))))).
Qed.
End TrackCache.
End Qz3214.

Module Qz3215.
Import Qz314f.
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
Import Qz239f Qz2437 Qz21bc Qz29c1 Qz23e2 Qz2444 Qz1a59 Qzd62 Qzdb Qz3 Qz1bf Qze5 Qzd8a Qz22 Qz45b Qz17 Qz2ff Qz60f Qz2ee Qz31f Qz7e Qz12f9 Qz50 Qz51 Qz3204 Qz3115 Qz1957 Qz1a3 Qzf0b Qz5 Qz1181 Qz1d Qz96d.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma paid_move_bundle sys input ctxt s0 k lower (en entry p:S) child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys begin_generic en ->
witness_cache_after_workspaces start ws ->Step p ->runtime_tables_owning pre bs tx msg fence first X ->
memory_globals en=memory_globals pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached begin_generic en(function_body guestFn_frame_start)entry ->
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->readable_paid_keys pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word cm ->
reached(function_body guestFn_frame_start)entry prologue p ->state_frame p=state_frame entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
Step t /\account_snapshot p t bs tx.
Proof.
intros D start U P Sys Main Layout Old Owners Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(readable_paid_entry_tables pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root) Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.

destruct Seed as(Tp & R & K & Links).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(proj2(launch_move_step pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E
ltac:(rewrite Whole;exact Time)))as Rel.
exact(transfer_switch_snapshot cacheTag buf ws X kb input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Pro)) Layout Old Whole Time ltac:(unfold active_child;rewrite G;exact Ev) Fr (eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C) site s args body ls rt
Reach Here Enter outcome t Run Good (proj1(Rel site s args body ls rt Reach Here Enter outcome t Run Good X Owners))).
Qed.
End Prologue.
End TrackCache.
End Qz3215.

Module Qz3216.
Import Qz3152 Qz314f.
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
Import Qz239f Qz260f Qz23e2 Qz2445 Qz2444 Qz243e Qzd62 Qz13ae Qz436 Qz1bf Qz46 Qzdf8 Qzd8a Qz22 Qzd57 Qz2f0 Qz17 Qz2ff Qz60f Qz7e Qz9ff Qz12f9 Qz50 Qz51 Qz3140 Qz3201 Qz3215 Qz3202 Qz3203 Qz3115 Qz313b Qz3154 Qz1a3 Qz5 Qz1181 Qz1d Qz96d Qz162.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma paid_child_bundle sys input ctxt s0 k lower (en t:S) rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys begin_generic en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n ws ->
witness_cache_after_workspaces start ws ->Step pre ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys pre en bs tx msg fence first ->paid_layout_entry en t rec ->
memaddrs t=memaddrs en ->be t=be en ->Step t /\account_snapshot pre t bs tx.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & Globals) Dt Bt.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).

assert(Started:Step final /\account_snapshot entry final bs tx).
2:{ destruct Started as(Final & Snap).
assert(LowWord:forall q,w2n q+8<=scratchStart ->memory t q=memory final q).
{ intros;now rewrite(f_equal fst End:memory t=memory final). }
split.
- exact(pinned_operand cacheTag final t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi))) LowWord))) Final).
- refine(account_snapshot_trans pre entry t bs tx _ (account_snapshot_trans entry final t bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X final t Final
(eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi))) LowWord))).
pose proof(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & _).
refine(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre entry hp Prior Ptr0
(eq_trans Di Dom) (eq_trans Bi Byte) _).
intros a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
refine(paid_start_bundle cacheTag bs pl rows n bo arr tx log buf msg fence first kb ws X Before After entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(reached_return_time _ _ _ _ Pro))as TimeP.
destruct(readable_paid_prologue_tables pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).

assert(Initial:Step p).
{ apply(pinned_frame cacheTag entry p bs pl rows n bo arr tx log buf msg fence first ws kb X Before After E).
pose proof(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & _).
assert(H:heap_ptr_at entry hp).
{ unfold heap_ptr_at;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(world_bundle cacheTag pre entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr0 H Al
(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte) _ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(paid_move_bundle cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial (proj1 Prior) Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine((fun result=>conj(proj2(proj1 result))(proj2 result))(paid_prologue_bundle cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first Before After input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ (conj Seed Initial) Body Flow TimeP _
(paid_dispatch_bundle cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first input ctxt s0 k p child D Visit A Fr Low Front Before After))).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
destruct(Frame site x args body ls rt Seen Here Enter v y Call Good)as(Pin & Snap).
exact(conj(conj(Move site x args body ls rt Seen Here Enter v y Call Good)Pin)Snap).
Qed.
End Prologue.
End TrackCache.
End Qz3216.

Module Qz3217.
Import Qz3177.
Import Qz3152 Qz314f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2081 Qz2252 Qz21b1 Qz242d Qzd62 Qz3 Qz1b19 Qz436 Qz1bf Qz1c5 Qz1c2 Qz2e3 Qz473 Qz113c Qz22 Qz1207 Qz17 Qz13a3 Qz2ff Qz1c3f Qz2ea9 Qz60f Qz7e Qzf17 Qz50 Qz2e71 Qz3140 Qz3214 Qz3216 Qz30f2 Qz30ef Qz3115 Qz3040 Qz3143 Qzf0b Qz5 Qz1181 Qz1d Qz1197 Qz162 Qz2f1f Qz5f.
Open Scope N_scope.
Import Qz313f Qz313e Qz9fd.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem paid_dispatch_storage input ctxt s0 k lower (x u y:S) pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=frame_call_state(before_selection(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->state_frame y=state_frame u ->runtime_tables_owning y bs tx msg fence first owns ->
receipt_journal (dec_clock x) bs pl rows n bo arr tx log builder msg fence first ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
current_chain x ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer x ev ->guest_arenas a ->
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->
readable_target bs tx msg fence first a ev ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
indexed_transfer_tables pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op End (stop & _ & _ & _ & Ptr & Al & Max & _)
(_ & _ & Before & After & AW & Core & _ & Journal & _) Store Chain N Inv Buf Arena K Target Fields Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW (proj1 Inv))as(RM & Links & W1 & W2).
pose proof(handles_from_core (dec_clock x) bs pl rows n bo arr tx log builder msg fence first
(runtime_msg_state_frame a (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Core)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & Fit & _ & _ & _ & _ & Bs & Ts & _).
pose proof(dispatch_key_gap input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as KeyGap.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl (Store ev rec tail Chain))as Entry.
destruct(receipt_cache_at_dispatch input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site (proj1 Entry) K)
as(_ & w & old & _ & Work & _ & _ & _ & Cache & _).
pose proof Seed as(_ & item & _ & _ & (_ & Pref) & _).
destruct(live_cache_unique a ws item w old (proj1 Pref)(proj1 Cache))as(-> & _).
destruct Chain as(E & Cur & Spill).
assert(Ca:current_chain a ev rec tail)by exact(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))).
assert(Ops:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by(right;destruct Op as[->| ->];[now left|right;now left]).
refine(launch_dispatch_snapshot cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb X Ma Before After Ops Fetch Call _).
intros h t r Hit Eq Run Flow Fin.
refine(paid_bundle_opening cacheTag input ctxt s0 k lower a u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Call Low Fetch Op Eq Run Flow Work KeyGap Before After Ma Ca N Inv _ Seed
(buffer_data_transfer x a ev eq_refl Buf) Arena RM Lay Links W1 W2 Target Journal Fields _).
- intros v R;exists stop;split;[|exact(conj Al Max)].
change(heap_ptr_at(state_frame t)stop);rewrite <-(Fin v R),<-End;exact Ptr.
- intros en mid Reach Cut Body Index Name Keys Opening _ Old.
destruct(evaluate_invariants _ _ _ _ Body)as(Dt & _ & Bt & _).
assert(Base:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
refine(paid_child_bundle cacheTag en bs pl rows n bo arr tx log buf kb ws X msg fence first a input ctxt s0 k lower en mid rec
D U P Site Reach Before After (proj1 Work) Work Old eq_refl eq_refl eq_refl _
(N.le_trans _ _ _ Base(proj1 Lay)) Index Name Keys Opening Dt Bt).
rewrite Body;exact Cut.
Qed.
End TrackCache.
End Qz3217.

Module Qz3218.
Import Qz3177.
Import Qz3152 Qz314f.
Import Qz457.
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
Import extra.
Import ListNotations.
Import Qz2f8b Qz1be7 BBCopy BBPc Qz21c2 Qz2094 Qzd62 Qz18f8 Qz437 Qz1b19 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qz113c Qz22 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz2c4 Qz2ff Qz60f Qz62f Qz10 Qz1911 Qz1c30 Qz7e Qz50 Qz51 Qz3186 Qz30e8 Qz2e8e Qz3001 Qz319a Qz319c Qz30c3 Qz2ea6 Qz319f Qz30f2 Qz30ef Qz31a0 Qz31a5 Qz316f Qz31c2 Qz31c3 Qz3031 Qz31c5 Qz30cc Qz1a3 Qzd6c Qzf0b Qz5 Qz1d Qzc Qz9ec Qz189c.
Import Qz31db Qz2ecd Qz2ea4 Qz20b8 Qz2081 Qz2ea9 Qz2f1f Qz1c3f Qz1ace Qz2edb Qz302c Qz242d Qz2e8d Qz3040.
Import Qz31dd Qz31ef Qz3085 Qz3115 Qz30d2 Qz3033 Qz1f52 Qz1f25.
Import Qz1b90 Qz31f9.
Import Qz2fd0 Qz320a Qz3217 Qz3005 Qz1197.

Import Qz313e Qz313d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=protected_driver start bs pl rows n bo arr tx log buf msg fence first.
Definition storage_actions (Live:state 64 F->Prop):=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->state_frame y<>state_frame x ->
cleanup_step(dec_clock x)y j ->storage_chains bs pl rows n bo arr tx log buf msg fence first y /\cache_motion x y.
Definition motion_writer_steps (Live:state 64 F->Prop):=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->state_frame y<>state_frame x ->
(cleanup_step(dec_clock x)y j ->storage_chains bs pl rows n bo arr tx log buf msg fence first y /\cache_motion x y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->reached driver head frame_dispatch_call a ->List.In(w2n op)packet_writers ->storage_chains bs pl rows n bo arr tx log buf msg fence first y /\
cache_motion x y).
End Prefix.

Theorem dispatch_launch_motion input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start driver head ->
unpaired_releases_from Qz1d.entry_call start (lower+1) ->saved_pair_words Qz1d.entry_call start (lower+1) ->
receipt_root_query head msg owns ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links x) ->
launch_storage_ready start (lower+1) ->
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower+1<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->Live y ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->List.In(w2n op)launch_bytes ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y /\cache_motion x y /\
launch_preserves_pins a u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start At U P Query Tables LaunchReady x y j Past On Run Next Low W Lx Ly Old Head pc u op a NC Pc Site Fetch Call EndClock No Writer Byte.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(End:state_frame y=state_frame u)by(rewrite EndClock;reflexivity).
assert(TimeU:lower+1<=clock u)by(rewrite EndClock in Low;exact Low).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(consumer_arenas start x frame_loop (lower+1) M (declaration_base _ _ _ D) U P eq_refl Visit ltac:(lia))as Arena.
destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first Live At
(fun z L=>ex_intro _ owns (conj(proj1(Tables z L)) Query)))as(Selected & Cr & WarmHead & Launches & Quiet & Paid & Create).
destruct(proj2(proj2(proj2 Head)) Past Lx a eq_refl)as(_ & _ & Before & _).
refine(launch_storage_witness input ctxt s0 k head (lower+1) bs pl rows n bo arr tx log buf msg fence first
(fun z=>Live z /\payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live z)
(fun z=>payment_key_stack bs tx msg fence first z /\target_stack head bs msg z)
D Launches Quiet Paid Create x y j Past On Run Next ltac:(lia) (conj Lx Head)
(conj(proj2(proj1 Head))(proj1(proj1(proj2(proj2 Head))))) (proj1(proj1 Head)) W Old
pc u op Pc Site Fetch Call NC EndClock No Writer Byte Arena ltac:(lia) _).
intros root stack ev rec tail l ws kb C N X Buf Res _ Fields Key stamp Bundle.
destruct(classic(w2n op=244 \/w2n op=250))as[IsQuiet|OtherLaunch].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
exact(proj1(quiet_dispatch_storage stamp input ctxt s0 k (lower+1) x u y pc (w2n op) ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call ltac:(lia) IsQuiet End (proj1(Tables y Ly))
(proj2(proj2(proj2 Head)) Past Lx (dec_clock x) eq_refl)
(proj2(proj2(proj2(proj2 Old)))) C N X Buf Arena Key Bundle)). }
destruct(classic(w2n op=241 \/w2n op=242))as[IsPaid|OtherPaid].
{ pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(Selected head x y j At Past On Run Next ltac:(lia) (proj1(proj1 Head)) W pc u op AS NC N1 N2
(fun B=>Skip (proj1 B)) NK Pc Site Call EndClock Fetch IsPaid ev rec (proj1 X) Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & _ & _ & _ & Carry).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail C (proj2(proj1 Head)) Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query (proj1(Tables x Lx))
(target_from_stack head bs msg x ev rec tail (proj1(proj1(proj2(proj2 Head)))) C Missing)). }
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj1(paid_dispatch_storage stamp input ctxt s0 k (lower+1) x u y pc (w2n op) ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call ltac:(lia) IsPaid End (proj1(Tables y Ly))
(proj2(proj2(proj2 Head)) Past Lx (dec_clock x) eq_refl)
(proj2(proj2(proj2(proj2 Old)))) C N X Buf Arena Key (readable_target_frame bs tx msg fence first x a ev eq_refl Target) _ Bundle)).
intros h AtH En pre Prefix Time.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry (buffer_data_transfer x a ev eq_refl Buf) Arena h pre AtH En Prefix Time))). }
assert(CreateByte:w2n op=240 \/w2n op=245)by(clear -Byte OtherLaunch OtherPaid;cbn[launch_bytes List.In]in Byte;intuition congruence).
pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(creation_handler_facts input ctxt s0 k (lower+1) D U P WarmHead Cr head x y j At Past On Run Next ltac:(lia)
(proj1(proj1 Head)) W pc u op AS NC N1 N2 (fun B=>Skip (proj1 B)) NK Pc Site Call EndClock Fetch CreateByte Arena ev rec
(proj1 X) Fr Gap (buffer_data_transfer x a ev eq_refl Buf))as Ready.
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail C (proj2(proj1 Head)) Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query (proj1(Tables x Lx))
(target_from_stack head bs msg x ev rec tail (proj1(proj1(proj2(proj2 Head)))) C Missing)). }
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj1(creation_dispatch_storage stamp input ctxt s0 k (lower+1) x u pc (w2n op) ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns
D U P Site Fetch Call ltac:(lia) CreateByte (proj1(Tables x Lx))
(proj2(proj2(proj2 Head)) Past Lx a eq_refl)
(proj2(proj2(proj2(proj2 Old)))) C N X Buf Arena Key (readable_target_frame bs tx msg fence first x a ev eq_refl Target) Res _ Bundle)).
intros d e Kind Hit Eq;exact(proj1(proj2(Ready d e Kind Hit (reached_trans _ _ _ _ _ _ Site Hit) Eq))).
Qed.

Theorem dispatch_storage_motion input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start driver head ->lower<=high ->
unpaired_releases_from Qz1d.entry_call start (lower+1) ->saved_pair_words Qz1d.entry_call start (lower+1) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->w2n sponge_frontier<=w2n bs ->
receipt_root_query head msg owns ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->high+1+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
payment_light_sites start (lower+1) ->launch_storage_ready start (lower+1) ->
packet_writer_regions head (lower+1) bs tx msg fence first Live ->
storage_actions start head (high+1) bs pl rows n bo arr tx log buf msg fence first Live ->
motion_writer_steps start head (high+1) bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Hist On ltac:(lia))as Head.
split;[exact(Rule x y j Past On Run Next Low W Lx Hist Ly Old Head Diff)|].
intros pc u op a NC Pc Site Fetch Call End No Here Writer.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
destruct(Qz2c4.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
destruct(iteration_launch_results_pc _ head(dec_clock x)y Code Inside Run)
as[Fin|(q & result & Q & LocalSite & RunCall & EndClock)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done1 & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')Code Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
change(evaluate(frame_dispatch_call,a)=(None,result))in RunCall.
rewrite Call in RunCall;injection RunCall as <-.
assert(TimeU:high+1<=clock u)by(rewrite EndClock in Low;exact Low).
destruct(Pass x Past On ltac:(lia) Lx Hist a u op eq_refl Here Fetch No Writer Call ltac:(lia))as(Move & Copy).
destruct(classic(List.In(w2n op)log_bytes))as[IsLog|NotLog].
{ pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(consumer_arenas start x frame_loop (lower+1) M (declaration_base _ _ _ D) U P eq_refl Visit ltac:(lia))as Arena.
destruct(proj2(proj2(proj2 Head)) Past Lx a eq_refl)as(_ & _ & _ & After & _).
destruct(log_storage_iteration input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op
D M Site IsLog Fetch eq_refl End ltac:(lia) (proj1(proj1 Head)) Old Arena (Copy(or_intror IsLog)) After Call Move)as(Ch & LogMotion).
exact(conj Ch LogMotion). }
destruct(classic(w2n op=85 \/ w2n op=255))as[Write|OtherWrite].
{ pose proof(proj1(proj1 Head))as Bank.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _ & Buf & _).
pose proof Old as(Full & Stack & Owned & Order & Store).
pose proof(proj1 Exec)as(E & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X) & _).
assert(Entry:state_frame a=state_frame x)by reflexivity.
pose proof(xinv_data x a root stack ev rec tail l Nest (f_equal(@memory_globals _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj1(packet_owner_reserved start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(reserved_chain_mg x a bs tx msg fence first _ (f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Entry (Store ev rec tail Chain))as Storage.
assert(Buffer:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Entry).
destruct(proj2(proj2(proj2 Head)) Past Lx a eq_refl)as(Runtime & _ & Before & After & Warm & Core & Links & J & _).
pose proof(payment_writer_short (dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[I _];contradiction).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct Write as[IsStore|Destruct].
2:{ pose proof(proj1(proj2(proj2 Light)))as DestructSite.
pose proof(DestructSite head x y j At Past On Run Next ltac:(lia) Bank W pc u op AS NC N1 N2 NCp NK Pc Site Call EndClock Fetch Destruct ev rec (proj1 Xa) Fr Gap)as Cells.
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Destruct in Fetch.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
pose proof(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a(dec_clock x)eq_refl Warm)as Ax.
destruct(companion_from_active x pc ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Ax (proj1 Xa))as(_ & Child & _).
pose proof Runtime as(hp & _ & _ & _ & Ptr & _).
assert(Ca:current_chain a ev rec tail)by exact(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Chain (proj2(proj1 Head)) Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query (proj1(Tables x Lx))
(target_from_stack head bs msg x ev rec tail (proj1(proj1(proj2(proj2 Head)))) Chain Missing)). }
pose proof(proj2(packet_owner_reserved start x bs tx msg fence first Full Stack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
destruct(destruct_storage_head input ctxt s0 k a u ev rec (lower+1) bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch Call ltac:(lia) Layout Child (readable_target_frame bs tx msg fence first x a ev Entry Target)
J Cells Before After Ca Nest Xa Ptr Buffer Res (reserved_log_transfer x a bs tx msg fence first ev Entry Log)
(receipt_order_frame x a Entry Order)(packet_stack_frame x a msg Entry Stack)
(packet_owner_frame x a bs tx msg fence first Entry Owned) Move Storage)as((Xu & _ & Obs) & Post & Motion).
exact(conj(stationary_chains start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End ltac:(lia) Nest Spill Launch Xu Obs Post)(cache_motion_frame x a u y Entry End Motion)). }
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Light))))))as Writes.
pose proof(Writes head x y j At Past On Run Next ltac:(lia) Bank W pc u op AS NC N1 N2 NCp NK Pc Site Call EndClock Fetch IsStore ev rec (proj1 Xa) Fr Gap)as Cells.
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsStore in Fetch.
destruct(store_storage_packets input ctxt s0 k (lower+1) head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Entry Front Before After Query (proj1(Tables x Lx)) Chain (proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))
Core Warm Buffer J Stack Owned Links ltac:(lia) Cells Fetch Call Move Nest Xa Res Storage)as(Xu & Obs & Keep).
destruct(store_storage_head input ctxt s0 k (lower+1) head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Entry Front Before After Query (proj1(Tables x Lx)) Chain (proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))
Warm Buffer J Stack Owned Links ltac:(lia) Cells Fetch Call Move Nest Xa Res Storage
(stationary_back a u root stack ev rec tail l Nest Xa Obs Keep))as(Post & Motion).
exact(conj(stationary_chains start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End ltac:(lia) Nest Spill Launch Xu Obs Post)(cache_motion_frame x a u y Entry End Motion)). }
destruct(classic(steady_byte(w2n op)))as[Byte|OtherByte].
2:{ assert(NotStationary:~stationary_writer(w2n op)).
{ unfold steady_byte,account_packet_byte in OtherByte;unfold stationary_writer;cbn [List.In];intuition congruence. }
pose proof(packet_switch_byte _ Writer NotStationary NotLog (fun H=>OtherWrite(or_intror H)))as Byte.
destruct(dispatch_launch_motion input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns Live
D At U P Query Tables LaunchReady x y j Past On Run Next ltac:(lia) W Lx Ly Old Head pc u op NC Pc Site Fetch Call EndClock No Writer Byte)
as(Post & Motion & _);exact(conj Post Motion). }
pose proof(steady_packet input ctxt s0 k head (lower+1) bs pl rows n bo arr tx log buf msg fence first floor owns Live
D U P Bound Geo Front Query Journal Tables)as Step.
refine(stationary_storage start head x y a u (lower+1) bs pl rows n bo arr tx log buf msg fence first
(steady_live start head bs pl rows n bo arr tx log buf msg fence first Live) steady_byte op Step
Past On ltac:(lia) _ eq_refl End ltac:(lia) Site Fetch Call ltac:(lia) Move Copy Byte (proj1(proj1 Head)) Old _).
- exact(conj(conj Lx(conj Head (proj2(proj2(proj2(proj2 Old))))))(conj(proj2(proj1 Head))(proj1(proj1(proj2(proj2 Head)))))).
- intros root stack ev rec tail l Nest Chain X Buffer Res Storage Back.
destruct(classic(w2n op=71))as[Self|NotSelf].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Self in Fetch.
destruct(proj2(proj2(proj2 Head)) Past Lx a eq_refl)as(Runtime & _ & Before & After & _ & _ & Links & _).
exact(self_storage_head input ctxt s0 k (lower+1) head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site eq_refl Front Before After Query (proj1(Tables x Lx)) Chain (proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))
Runtime Links ltac:(lia) Fetch Call Move Nest X Res Storage Back). }
destruct(classic(w2n op=93))as[Is|Not].
2:{ destruct Byte as[[B93|B71]|[Acc|Load84]].
- contradiction.
- contradiction.
- destruct(proj2(proj2(proj2 Head)) Past Lx a eq_refl)as(_ & _ & _ & After & Warm & Core & _ & J & _).
unfold w2w in Fetch.
exact(account_storage_head input ctxt s0 k (lower+1) (w2n op) a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l
D U P Site Acc (fun E=>Copy(or_introl E)) Buffer Front Warm Core J After ltac:(lia) Fetch Call Move Nest X Res Storage Back).
- change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Load84 in Fetch.
destruct(proj2(proj2(proj2 Head)) Past Lx a eq_refl)as(_ & _ & Before & After & Warm & _ & Links & J & _).
exact(load_storage_head input ctxt s0 k (lower+1) head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site eq_refl Front Before After Query (proj1(Tables x Lx)) Chain (proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))
Warm Buffer J (proj1(proj2 Old)) (proj1(proj2(proj2 Old))) Links ltac:(lia) Fetch Call Move Nest X Res Storage Back). }
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Is in Fetch.
destruct(proj2(proj2(proj2 Head)) Past Lx a eq_refl)as(Runtime & _ & Before & After & _ & _ & Links & J & Cap).
refine(receipt_tstore_storage input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l
D M Site After Links Fetch Call Move Nest X Res Storage Back _).
intros z (regions0 & basecache & lencache & Rtcache & Ocache & Highcache & Apartcache & Cellcache).
destruct(nested_frame_geometry _ _ _ Nest)as((Frcache & Gapcache & _) & _).
refine(transient_packet_observe input ctxt s0 k a u ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
msg fence first z D Site Fetch Call (proj1 X) Frcache Gapcache Runtime Before After J Cap _).
exists regions0,basecache,lencache;exact(conj Rtcache(conj Ocache(conj (or_intror(conj Highcache Apartcache)) Cellcache))).
Qed.

Theorem dispatch_storage input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start driver head ->lower<=high ->
unpaired_releases_from Qz1d.entry_call start (lower+1) ->saved_pair_words Qz1d.entry_call start (lower+1) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->w2n sponge_frontier<=w2n bs ->
receipt_root_query head msg owns ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->high+1+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
payment_light_sites start (lower+1) ->launch_storage_ready start (lower+1) ->
packet_writer_regions head (lower+1) bs tx msg fence first Live ->
storage_actions start head (high+1) bs pl rows n bo arr tx log buf msg fence first Live ->
storage_writer_steps start head (high+1) bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff.
destruct(dispatch_storage_motion input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns Live D At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff)as(End & Other).
split;[exact(fun C=>proj1(End C))|]. intros pc u op a NC Pc Site Fetch Call EndFrame No Here Writer.
exact(proj1(Other pc u op NC Pc Site Fetch Call EndFrame No Here Writer)).
Qed.
End Qz3218.

Module Qz3219.
Import Qz1a81 Qz2ffd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz206f Qz1c53 Qz2061 Qz1f55 Qz13d2 Qz13cd Qz1f52 Qz46 Qz250 Qz1c5 Qz1c6 Qze5 Qz1b09 Qz2e3 Qzd8a Qzf43 Qzf Qz2a3 Qz13a3 Qz1c41 Qz60f Qzef9 Qz7e Qz30f2 Qz30f1 Qz3115 Qz5 Qz1d Qz2cd Qz2db Qz1b08.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

(* A successful merge can replace the parent's data arrays. Earlier
   suspended frames still use their original allocations. *)
Definition resumed_storage (s t:T) child top ev rec tail bs pl rows n bo arr tx log buf msg fence first :=
exists ws kb Y,
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y /\
(forall b len,chain_regions s ((child,top)::(ev,rec)::tail) b len ->Y b len) /\
(forall b len,packet_allocations t ev b len ->Y b len).

Lemma pop_storage_finish (start s t:T) child top ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first:
current_chain s child top ((ev,rec)::tail) ->
nested_frames root stack ((child,top)::(ev,rec)::tail) ->
packet_full_head start s ->startup_stack t ev rec ->observed_equal s t ev rec ->
resumed_storage s t child top ev rec tail bs pl rows n bo arr tx log buf msg fence first ->
storage_chains bs pl rows n bo arr tx log buf msg fence first t.
Proof.
intros Current Nested Head (Et & Ct & _) Obs (ws & kb & Y & Bundle & Old & Parent).
destruct(proj2 Head _ _ _ Current)as((_ & _ & (_ & All & _) & _) & _).
pose proof(proj2(proj2 Current))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(C:spill_chain s ev rec ((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(rest & Eq);injection Eq as <- <- <-;exact Rest. }
assert(Full:tail_full s tail)by exact(fun p r I=>All p r(or_intror I)).
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ C
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

assert(Only:forall e q rest,current_chain t e q rest ->e=ev /\q=rec /\rest=tail).
{ intros e q rest(E & R & Chain).
unfold active_child in Et,E;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-;auto. }
assert(Back:forall p r,List.In(p,r)tail ->forall b len,packet_allocations t p b len ->packet_allocations s p b len).
{ intros p r I;destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(parked_allocations_high s t ev p r High Fr Above (Full p r I)). }
intros e q rest Next.
destruct(Only _ _ _ Next)as(-> & -> & ->).
apply(store_bundle_exit t bs pl rows n bo arr tx log buf msg fence first _ ws kb Y (proj1(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb Y cacheTag t Bundle))).
intros p r [Pair|I] b len Item.
- injection Pair as <- <-;exact(Parent b len Item).
- apply Old;exists p,r;split;[right;now right|exact(Back p r I b len Item)].
Qed.

End TrackCache.
Import Parameters SourceSemantics.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma pop_storage_resume input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first (x y:T) j (Extra:Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1d.entry_call start(cut+1) ->
saved_pair_words Qz1d.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1d.entry_call start driver head ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->
packet_full_head start x ->
(forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
frame_record parent ->w2n child+280<=w2n parent ->
startup_stack y parent prev ->observed_equal x y parent prev ->
Extra /\ exists cacheTag ws0,live_cache x ws0 (fst cacheTag) /\ resumed_storage cacheTag x y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first) ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y /\cache_motion x y /\ Extra.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step Full Effect.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(timed_clean_bank_watch input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:observed_equal x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:current_chain x child rec ((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(nested_records_above _ _ _ _ _ N parent prev (or_introl eq_refl))as(Above & Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(nested_frame_geometry _ _ _ Sub)as((_ & Gap & _) & _).
assert(St:startup_stack y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia) St Obs)as(More & tag & w & AtX & Post).
split;[exact(pop_storage_finish tag start x y child rec parent prev rest _ _ bs pl rows n bo arr tx log buf msg fence first C N Full St Obs Post)|].
split;[|exact More].
destruct Post as(ws1 & kb & Y & Bundle & _).
pose proof(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws1 kb Y tag y Bundle))as AtY.
intros hp ws item next Top0 Initial0 Final0.
destruct(live_cache_unique x w (fst tag) ws item AtX Initial0)as(_ & Eq).
destruct(live_cache_unique y ws1 (fst tag) ws next AtY Final0)as(_ & Eq2).
subst item next;intros base len Min Size Bound Clear;exact Clear.
Qed.
End Qz3219.

Module Qz321a.
Import Qzdb.
Import Qz46.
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
Import Qz1a59 Qz1bf6 Qz170d Qz170a Qz1ea2 Qzf0a Qz47e Qz3 Qz1 Qzf16 Qze5 Qz1b09 Qz17 Qz47f Qz1c2f Qz10 Qz1c51 Qz3052 Qz304b Qz1b0a Qz1a51 Qzf0b Qz5 Qz67b Qzc Qz162 Qz1709.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Import ListNotations.


Import Qzefc Qz46 Qz314f Qz3150 Qz11fa Qz170c Qzd6c Qz6b0.

Lemma cold_block_snapshot {F}(s t:state 64 F)bs tx msg fence first hp old fresh warm owns:
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(_ & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & _ & _ & Group & _) D B Keep.
refine(kept_account_snapshot s t bs tx hp old D B Bl _ _).
- intros i J;unfold gas_cell;apply Keep;left;unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r(old++fresh))by(apply in_or_app;auto).
split;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|].
intros b len a Seg Cell;apply Keep;do 3 right;exists r,b,len;auto.
Qed.

Lemma changed_pop_snapshot {F}(s t:state 64 F) child bs tx msg fence first bound account storage (owns:word 64->N->Prop):
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
runtime_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
evaluate(rollback_child_call,s)=(None,t) ->account_snapshot s t bs tx.
Proof.
intros M Ch Fr Access Links Rt Bs Tx Msg Call.
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Byte & _).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)en)as(k & Debit).

destruct(owned_access_rollback en last bs tx msg fence first owns child bound account storage ret k M Name Fr
(child_access_rows_frame s en bound child account storage eq_refl Access) Links
(runtime_tables_heap_frame s en bs tx msg fence first owns Rt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))
Bs Tx Msg Body Debit)as(_ & _ & _ & _ & hp & o & f & Layout & Cold).
refine(account_snapshot_trans s en (set_locals(locals s)last) bs tx (account_snapshot_frame s s en bs tx eq_refl(account_snapshot_start s bs tx)) _).
exact(cold_block_snapshot en (set_locals(locals s)last) bs tx msg fence first hp o f [account;storage] owns Layout D Byte Cold).
Qed.
End Qz321a.

Module Qz321b.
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
Import Qz11fa Qz30f3 Qz15ba Qzf0b Qz5 Qz162.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

(* Protect fresh allocations even before we identify which packet grew. *)
Definition growth_regions (owns:word 64->N->Prop) (h top b:word 64) len :=
owns b len \/ (w2n h<=w2n b /\24<=len /\w2n b+len<=w2n top).

Lemma larger_heap_fresh_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h top os fs ws owns:
w2n h<=w2n top ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first top os fs ws ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first (growth_regions owns h top).
Proof.
intros Grow (H & _ & _ & _ & _ & _ & _ & Room & _ & _ & O & R & W & Group & _)
(Pt & Al & Max & Bl & Tx & Fence & Msg & Top & Bs & Ts & Ot & Rt & Wt & Gt & Unique & _)
(h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds').
unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
assert(Os:os=os').
{ apply(bound_reusable_rows_unique s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(bound_reusable_rows_unique s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(bound_reusable_rows_unique s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_intror I)))). }
subst os' fs' ws';exists top,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique _))))))))))))))).
2:{ intros b len [I|(Low & Size & End)].
- specialize(Bounds' b len I);lia.
- split;[lia|auto]. }
split;[|exact(proj2 Gt)];intros item I;split;[exact(proj1(proj1 Gt item I))|].
intros b len c k [Old|(Floor & _)] Seg.
- exact(proj2(proj1 Group' item I)b len c k Old Seg).
- right;pose proof(proj2(proj2(inner_segment_span s h item c k (proj1(proj1 Group item I))Seg)));lia.
Qed.
End Qz321b.

Module Qz321c.
Import Qzd6b Qz321a Qz314f.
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
Import Qz20fd Qz289b Qz22ff Qz1f4e Qz22fe Qzd62 Qzdb Qz2a5 Qz1 Qz2bc Qz1715 Qz16f4 Qz1f52 Qze5 Qz1b09 Qz11f8 Qzd57 Qz260 Qz11fa Qz17 Qz1af8 Qz2ea4 Qz321b Qz30f3 Qz3115 Qz1b90 Qzdea Qz5 Qz67b Qz1ad8 Qz162.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table evaluate.
Import ListNotations.

Theorem success_growth_bundle {F}(s t:state 64 F) child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first [(parent,previous)] ->full_packet s parent previous ->
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first ->log_above s parent fence ->
w2n log+journal_bytes<=w2n tx ->
(forall b len,packet_allocations s parent b len ->X b len) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
evaluate(incorporate_success_call,s)=(None,t) ->
account_snapshot s t bs tx /\exists hp top,heap_ptr_at s hp /\heap_ptr_at t top /\
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb (growth_regions X hp top).
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Parent
(RT & item & address & L & (Placed & Prefix) & Gaps & Loc & High & Rows & Saved & Pin) E.
assert(ItemAway:apart_from(packet_allocations s parent)item).
{ intros b len c k A Seg;exact(High b len(Parent b len A)c k Seg). }
assert(RowAway:forall q,List.In q L ->apart_from(packet_allocations s parent)q).
{ intros q I b len c k A Seg;exact(Saved q I b len c k(or_introl(Parent b len A))Seg). }
pose proof Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
pose proof(protected_success_word s t child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Chain (or_introl eq_refl) Pk M Fr Above Ch Ix Logs Floor hp old fresh warm (conj Lay(proj2 Ix)) E)as Keep.
destruct(success_heap_growth s t hp M H A Max E)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Keys:forall k,List.In k [strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(full_globals_sound k _ (preserves_key_sound k 12) _ _ s t _ (proj1 M) E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a)
by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,apart_from(packet_allocations s parent)r ->
forall b len a,instance_segments r b len ->contained_word b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold contained_word in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold segment_apart in Clear;lia. }
pose proof(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte LK)as Post.
split.
{ refine(cold_block_snapshot s t bs tx msg fence first hp old fresh warm
(message_table_regions bs pl rows n bo arr tx log builder fence first) Lay Dom Byte _).
intros a Case;apply LK;destruct Case as[C|[C|[C|(q & b & len & I & Seg & Cell)]]].
- now left.
- right;now left.
- right;right;now left.
- do 3 right;exists q,b,len;split;[apply in_or_app;auto|auto]. }
exists hp,top;refine(conj H(conj Pt(conj _ _))).
{ exact(larger_heap_fresh_rows s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm X (proj1 Span) Lay Post RT). }
exists item,address,L;refine(conj (conj _ _)(conj Gaps(conj Loc(conj _ (conj _ _))))).
3:{ intros b len [I|(Low & _)] c k Seg;[exact(High b len I c k Seg)|].
destruct Cache as(h & H0 & _ & _ & Base & C0).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
right;exact(N.le_trans _ _ _ (proj2(proj2(cache_regions_fit s hp ws item Base C0 c k(or_intror Seg))))Low). }
4:{ split;[|exact Pin]. intros q I b len c k [[Old|(Low & _)]|Region] Seg.
- exact(Saved q I b len c k (or_introl Old) Seg).
- pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first L q Ext I hp old fresh warm Lay))as R.
right;exact(N.le_trans _ _ _ (proj2(proj2(inner_segment_span s hp q c k R Seg))) Low).
- exact(Saved q I b len c k (or_intror Region) Seg). }
{ apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros;apply Early;lia. }
2:{ refine(success_rows_post s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) hp top old fresh warm L
Rows Lay After Dom Byte _ (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) _ Pt Al Span).
- intros k I;apply Keys;cbn in I|-*;tauto.
- intros a [[B|[T|[Msg|(r & b & len & I & S & W)]]]|J].
+ apply Early;unfold contained_word in B;lia.
+ apply Early;unfold contained_word in T;lia.
+ apply LK;right;right;now left.
+ apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base & Width & Wide & Rep) & _).
exact(Protected r (RowAway r Inner)b len a S W(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len S)))).
+ apply Early;unfold contained_word in J;lia. }
split.
+ destruct Cache as(h & H0 & _ & _ & Low & C0).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(cache_regions_frame s t hp top ws item C0 (proj1 Span) (Keys _ (or_introl eq_refl)) Dom Byte _).
intros b len a [(-> & ->)|Seg] Cell.
* pose proof Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
pose proof C0 as(_ & (_ & Slot) & _ & Earlier & _).
unfold gas_cell in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold contained_word in Cell;lia.
* exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(cache_regions_fit s hp ws item Low C0 b len(or_intror Seg))))).
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact Post.
Qed.

Theorem success_packet_bundle (s t:state 64 HostMemory.HostMemory) child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first [(parent,previous)] ->full_packet s parent previous ->
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first ->log_above s parent fence ->
w2n log+journal_bytes<=w2n tx ->
ample_log s parent ->
(forall b len,packet_allocations s parent b len ->X b len) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
evaluate(incorporate_success_call,s)=(None,t) ->
account_snapshot s t bs tx /\exists Y,pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y /\
(forall b len,X b len ->Y b len) /\
(forall b len,packet_allocations t parent b len ->Y b len).
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Big Parent Start Run.
destruct(success_growth_bundle s t child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X
M Fr Above Ch Ix Chain Pk Logs Floor After Parent Start Run)as(Snap & hp & top & Ptr & Stop & Next).
split;[exact Snap|].
exists (growth_regions X hp top);split;[exact Next|split;[intros;now left|]].
pose proof(proj1 Start)as(h & _ & _ & _ & H & Al & Max & _).
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
destruct(return_collection_extent s t parent previous hp child M Fr Above (proj1(proj1 Ix)) Ch Ptr Max Al Pk Run)
as(Extent & Del & l & Pre & Post & Vec).
intros b len [I|(v & cap & Slot & Data & Size & Small & Low & ->)].
- destruct(Del b len I)as[Old|New].
+ left;apply Parent;now left.
+ right;exact(conj New(Extent top Stop b len I)).
- rewrite Post in Slot;injection Slot as <-.
destruct(Vec top Stop b cap Data Size Small)as[(D & C)|(AboveHp & End & _ & [Min|One])].
+ left;apply Parent;right;exists l,cap;auto 8.
+ right;split;[exact AboveHp|split;[lia|exact End]].
+ destruct Pk as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (q & d0 & count & cap0 & Slot0 & (Data0 & _) & _) & _).
rewrite Pre in Slot0;injection Slot0 as <-;exfalso;exact(Big l d0 Pre Data0 One).
Qed.
End TrackCache.
End Qz321c.

Module Qz321d.
Import Qz314f.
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
Import Qz1f4f Qzd62 Qz1 Qz2bc Qz1f52 Qze5 Qz1b09 Qz2e3 Qz11f8 Qzd57 Qz11fc Qz17 Qz2ea4 Qz3219 Qz321c Qz3046 Qz2ea3 Qz30f1 Qz3115 Qz1b90 Qz5.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem pop_merge_storage (s u z:T) child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ws kb:
let builder:=BuilderKeyBuffer buf in
let X:=chain_regions s ((child,top)::(parent,prev)::rest) in
current_chain s child top ((parent,prev)::rest) ->
receipt_packet_stack s msg ->receipt_order s ->
frame_record parent ->w2n child+280<=w2n parent ->
full_packet u parent prev ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(incorporate_success_call,u)=(None,z) ->
pop_headers s u parent ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X ->
account_snapshot u z bs tx /\resumed_storage cacheTag s z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros builder X C Floor Order Fr Gap Full M Ch I Run Prefix After Seed.
pose proof(proj1 Seed)as Ru.
destruct(pop_headers_back s u parent Prefix)as(Back & Headers).
assert(Big:ample_log u parent).
{ intros l data Slot Data One.
destruct(Headers l data 1 Slot Data One)as(Old & Base & Cap).
exact(proj1(proj1(proj2(Order child top _ C))) l data Old Base Cap). }
assert(Both:forall b len,packet_allocations u parent b len ->X b len /\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[exists parent,prev;split;[right;now left|exact Old]|
exact(Floor child top _ C parent prev (or_intror(or_introl eq_refl)) b len Old)]. }
assert(Chain:reserved_chain u bs tx msg fence first [(parent,prev)]).
{ exists X;split;[exact Ru|].
intros p r [Eq|[]] b len Part;injection Eq as <- <-;exact(Both b len (or_introl Part)). }
assert(LogSpace:reserved_log u bs tx msg fence first parent).
{ intros l data cap Slot Data Size Small Low.
assert(A:packet_allocations u parent data (8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item & High);split;[exact High|exists X;auto]. }
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
change(w2n h<=scratchStart)in Limit.
destruct(reserved_log_facts u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia) LogSpace)
as(Logs & Base).
destruct(success_packet_bundle cacheTag u z child parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X
M Fr Gap Ch I Chain Full Logs Base After Big (fun b len A=>proj1(Both b len A)) Seed Run)as(Snap & Post).
split;[exact Snap|exists ws,kb;exact Post].
Qed.

Lemma pop_storage_suffix (s z t:T) child top parent prev rest bs pl rows n bo arr tx log buf msg fence first:
resumed_storage cacheTag s z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
pop_headers z t parent ->
(forall ws kb Y,pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb Y ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y) ->
resumed_storage cacheTag s t child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(ws & kb & Y & Bundle & Old & New) Headers Pass.
exists ws,kb,Y;split;[now apply Pass|split;[exact Old|]].
intros b len A;exact(New b len (proj1(pop_headers_back z t parent Headers)b len A)).
Qed.
End TrackCache.
End Qz321d.

Module Qz321e.
Import Qz314f Qz3152.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1ef1 Qz20fd Qz1ef3 Qzd62 Qz1bf6 Qz454 Qz2f5 Qze5 Qz1b09 Qzd57 Qz17 Qzef9 Qz50 Qz3140 Qz304d Qz321d Qz3219 Qz304e Qz3046 Qz3115 Qz1957 Qz1a51 Qz5 Qze5f.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition storage_keys:=registered_handler_keys++[strlit "ws";strlit "journal_n";strlit "journal";strlit "journal_cap"].

Lemma storage_low_step (s t:S) stmt r bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
evaluate(stmt,s)=(r,t) ->
(forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Run Keys Low (RT & item & address & L & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Tables:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k I;apply Keys;apply in_or_app;left;cbn in I|-*;tauto).
split.
{ refine(runtime_tables_heap_frame s t _ _ _ _ _ _ RT D B _ Low).
intros k I;apply Keys;apply in_or_app;now left. }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix Placed).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply Low;lia.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s t Tables _ D B Low Prefix).
apply Keys;apply in_or_app;right;now left.
- refine(rows_dispatch_words bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (pin_floor tx cacheTag) L Before After s t stmt r Rows Run Tables _ Low).
intros k I;apply Keys;apply in_or_app;right;now right.
Qed.

Lemma pop_suffix_bundle (z y:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped z ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack y ev rec ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L M Fr Lo Room St Exit Seed.
pose proof(pop_suffix_effect z y ev rec M Fr Lo Room St Exit)as(_ & _ & Kept & _).
destruct Exit as[Eq|(h & u & H & Run & Y)].
- exact(pinned_frame cacheTag z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Eq Seed).
- assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
apply(pinned_frame cacheTag u y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Y).
refine(storage_low_step h u child_catch None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Run _ _
(pinned_frame cacheTag z h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L H Seed)).
+ intros k I;set(allow:=fun f=>bool_decide(f=strlit "frame_exception") || bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (child_catch,h)(proj1 Mh) _ _ _ Run);
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]];vm_compute;reflexivity.
+ intros a End;rewrite <-(f_equal memory Y:memory y=memory u),(f_equal memory H:memory h=memory z).
apply Kept;lia.
Qed.

Lemma pop_suffix_snapshot (z y:S) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped z ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack y ev rec ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Qz314f.account_snapshot z y bs tx.
Proof.
intros B L M Fr Lo Room St Exit Seed.
pose proof(pop_suffix_effect z y ev rec M Fr Lo Room St Exit)as(_ & _ & Kept & _).
destruct Exit as[Eq|(h & u & H & Run & Y)].
- exact(account_snapshot_frame z z y bs tx Eq(account_snapshot_start z bs tx)).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(account_snapshot_frame z u y bs tx Y
(account_snapshot_trans z h u bs tx (account_snapshot_frame z z h bs tx H(account_snapshot_start z bs tx))
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X h u
(pinned_frame cacheTag z h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L H Seed) D Byte _))).
intros a End;rewrite <-(f_equal memory Y:memory y=memory u),(f_equal memory H:memory h=memory z).
apply Kept;lia.
Qed.

Lemma resumed_suffix (x z y:S) child top ev rec rest bs pl rows n bo arr tx log buf msg fence first:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped z ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack y ev rec ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->
full_packet z ev rec ->
resumed_storage cacheTag x z child top ev rec rest bs pl rows n bo arr tx log buf msg fence first ->
resumed_storage cacheTag x y child top ev rec rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros B L M Fr Lo Room St Exit Full Resume.
refine(pop_storage_suffix cacheTag x z y child top ev rec rest bs pl rows n bo arr tx log buf msg fence first Resume _ _).
- destruct Resume as(ws & kb & Y & (Rt & _) & _).
destruct Rt as(hp & _ & _ & _ & Ptr & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
pose proof(catch_tail z y ev rec Fr Lo Room (pop_suffix_effect z y ev rec M Fr Lo Room St Exit))as(_ & _ & Keep & _).
apply(owned_pop_headers z y ev rec Full).
intros a A;apply Keep.
destruct(active_cell_shape_hp z ev rec hp a (full_pair z ev rec Full) Fr Ptr A)as[H|H];[left;lia|now right].
- intros ws kb Y;exact(pop_suffix_bundle z y ev rec _ _ _ _ _ _ _ _ _ _ _ _ ws kb Y B L M Fr Lo Room St Exit).
Qed.
End TrackCache.
End Qz321e.

Module Qz321f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz9fd Qz67b Qz162 Qzdb Qz3.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qzd6c Qzefa.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz260 Qzd57 Qzdd7.
Import Qz1924 Qz191e Qzf0b Qzd66 Qz1a56.
Import Qz1a7d Qz15e6 Qz170c Qz1654 Qz11fa Qzc30 Qz6b5 Qz9f7 Qzdea Qzd6b.

(* A journal entry names a transaction row or one of its inner
   storage tables. Drop the block rows before applying group_pass. *)
Theorem rollback_keeps_block_tables {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior:
rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
group_pass x y log ->
w2n bs+80<dimword 64 /\
exists hp old,List.Forall2(represents_block_row x bs)(block_rows++[account_index_table])old /\
owns_kept (fun b len=>b=bs /\len=80) x y /\
forall q,List.In q old ->reusable_instance_ready x hp q /\owns_kept(instance_segments q)x y.
Proof.
intros(count & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv) Pass.
pose proof Lay as(H & Al & Lim & BsTx & _ & _ & _ & _ & _ & _ & Bl & Bind & _ & _ & ND & Bounds).
destruct(Ext hp old fresh warm Lay)as(Group & Diff).
set(allrows:=inners++fresh).
destruct(select_journal_rows (fun _=>True) allrows)as(items & Unique & Sub & Cover).
assert(Journal:forall i tab,w2n i<w2n count ->gas_cell x(journal_slot log i)0=Word tab ->
List.In tab(map table_address items)).
{ intros i tab Lt T;apply Cover;[exact I|].
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off [16;32;48;64] ->gas_cell x tx off=Word tab ->
exists r,table_address r=tab /\List.In r allrows).
{ intros off Io S;destruct(journal_mutable_spec off Io)as(spec & Tin & _ & Eq);subst off.
destruct(row_binding_member x tx _ _ spec Bind Tin)as(pre & q & post & E & ((_ & Sq) & _)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
+ apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+ apply(SlotMember 32);[cbn;auto|congruence].
+ destruct(Cv tab Reg)as(q & I & E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left]. }
assert(Inside:forall r,List.In r items ->List.In r(inners++(old++fresh)++warm)).
{ intros r Ir;destruct(Sub r Ir)as(J & _);apply in_app_or in J as[J|J];apply in_or_app;[now left|right].
apply in_or_app;left;apply in_or_app;now right. }
assert(Protect:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall r,List.In r items ->forall c k,instance_segments r c k ->segment_apart b len c k) ->
forall a,contained_word b len a ->memory y a=memory x a).
{ intros b len Low Size End Away.
assert(Fit:forall h,heap_ptr_at x h ->w2n b+len<=w2n h).
{ intros h P;unfold heap_ptr_at in H,P;rewrite H in P;now injection P as <-. }
refine(proj2(Pass b len (fun _=>False) Low Size Fit _)).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _ (conj Unique(conj Journal _))))))).
- split.
+ intros r Ir;destruct(proj1 Group r(Inside r Ir))as(R & Apart);split;[exact R|].
intros d l c k [[-> ->]|[-> ->]] Seg.
* exact(Away r Ir c k Seg).
* apply(Apart log journal_bytes c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+ intros r q Ir Iq;exact(proj2 Group r q(Inside r Ir)(Inside q Iq)).
- intros t Bad;contradiction. }
assert(Bs:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80)
by(left;left;left;split;reflexivity).
split;[pose proof(w2n_lt tx);lia|].
exists hp,old;split;[exact Bl|split].
- intros b len a (-> & ->) C;destruct(Bounds bs 80 Bs)as(L & K & E).
exact(Protect bs 80 L K E (fun r Ir c k S=>proj2(proj1 Group r(Inside r Ir))bs 80 c k Bs S)a C).
- intros q Iq.
assert(J:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(Q:List.In q(inners++(old++fresh)++warm))by(apply in_or_app;now right).
pose proof(proj1(proj1 Group q Q))as Ready;split;[exact Ready|].
intros b len a Seg C;destruct Ready as(L & _ & Wide & Live).
destruct(reusable_table_contents_segments x hp _ _ _ _ Live L Wide b len Seg)as(B & K & E).
refine(Protect b len B K E _ a C).
intros r Ir c k S;refine(proj2 Group r q(Inside r Ir)Q _ b len c k Seg S).
destruct(Sub r Ir)as(Ir0 & _);apply in_app_or in Ir0 as[I0|I0];[exact(Diff r q I0 J)|].
rewrite <-List.app_assoc in ND;intros Eq.
apply(distinct_parts old _ q r ND Iq (in_or_app _ _ _(or_introl I0)));now symmetry.
Qed.

Import Qz3150 Qz314f Qz30ef Qz25f Qz2c3 Qz50 Qz46 Qzd62 Qz5.

Lemma root_account_snapshot {F}(x ep fin t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(epilogue_call,x)=(None,ep) ->group_pass x ep log ->
evaluate(root_finish,ep)=(None,fin) ->state_frame t=state_frame fin ->
account_snapshot x t bs tx.
Proof.
intros(_ & _ & _ & address & lo & prior & _ & R & _) Epi Pass Root End.
destruct(rollback_keeps_block_tables x ep bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior R Pass)
as(Fit & hp & old & Rows & Block & Keep).
destruct(evaluate_invariants _ _ _ _ Epi)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Root)as(D1 & _ & B1 & _).
refine(account_snapshot_frame x fin t bs tx End _).
refine(kept_account_snapshot x fin bs tx hp old (eq_trans D1 D)(eq_trans B1 B) Rows _ _).
- intros i Bound;unfold gas_cell;rewrite(root_restore_memory ep fin Root).
apply(Block bs 80 _ (conj eq_refl eq_refl)).
unfold contained_word;rewrite frame_slot_offset by lia;lia.
- intros q I;destruct(Keep q I)as(Q & Same);split;[exact Q|].
intros b len a Seg C;rewrite(root_restore_memory ep fin Root);exact(Same b len a Seg C).
Qed.
End Qz321f.

Module Qz3220.
Import Qz46 Qz321f Qz3150 Qz314f.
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
Import alignment.

Import Qzd6b Qz18a0 Qz1eef Qz20fd Qz22f7 Qzd62 Qzdb Qz455 Qz2f5 Qz18f8 Qz1735 Qz191e Qz1920 Qz15e6 Qzd57 Qz260 Qz17 Qz50 Qzefa Qz3140 Qz1a7e Qz3115 Qz1684 Qzd6c Qz5 Qz67b Qz9ae Qz6b0 Qz162 Qz189c.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table.

Lemma restore_cache_globals {F}(x y:state 64 F):
mapped x ->witer journal_guard journal_body x y ->
be y=be x /\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws").
Proof.
intros M Run;enough(mapped y /\be y=be x /\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws"))by tauto.
induction Run as[|w wv r u Wi (Mw & Byte & Name) Guard Nz Tick B Rr];[auto|].
split;[exact(mapped_preserved _ _ _ _ B Mw)|split].
- destruct(evaluate_invariants _ _ _ _ B)as(_ & _ & E & _);exact(eq_trans E Byte).
- refine(eq_trans _ Name).
exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (journal_body,dec_clock w)(proj1 Mw) ltac:(vm_compute;reflexivity) _ _ B).
Qed.

Theorem restore_bundle {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
witer journal_guard journal_body x y ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X /\Qz314f.account_snapshot x y bs tx.
Proof.
intros M Links Bounds Run (Rx0 & item & address & L & (Placed & C) & Gaps & Loc & High & (prior & (rn & State) & Floor) & Saved & Pin).
pose (builder:=BuilderKeyBuffer buf).
pose (lo:=pin_floor tx cacheTag).
pose proof Bounds as(Before & Aft & Bo & Arr & _).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
pose proof State as(N & Cap & Dir & Hist & Rm & O & Ext0 & Cv0).
pose proof Rm as(h0 & os0 & fs0 & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds0).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id0 & (_ & (_ & SlotO) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id0;exact SlotO. }
destruct(payment_restore_iterations x y bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds (ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))) Run)
as(_ & _ & (_ & _ & Dom & Mono) & Preserve & Pass).
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof(cache_owns x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)
by(exists rn,L;exact State).
split.
2:{ destruct(rollback_keeps_block_tables x y bs pl rows n bo arr tx log address builder msg fence first prior Rx Pass)
as(Fit & heap & tabrows & Bl & Block & Keep).
refine(kept_account_snapshot x y bs tx heap tabrows Dom (proj1(restore_cache_globals x y M Run)) Bl _ Keep).
intros i Bound;unfold gas_cell;apply(Block bs 80 _ (conj eq_refl eq_refl)).
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj1(Bounds0 _ _ Reg))as Low.
pose proof(restore_head_live_p x y tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia) Ord Low Cap N Dir Hist Reg Before After Rm O Ext0 Cv0 Run)as Ry.
destruct(registered_replay_rows y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' & Rows & Only).
pose proof State as(_ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each & _).
pose proof(proj1 C)as(hp & H & Al & Lim & Base & Cache).
pose proof Cache as(_ & (_ & Slot) & _ & Earlier & _).
pose proof Placed as(l & u & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early /\len=span) \/cache_regions ws item b len ->
(forall a,contained_word b len a ->memory y a=memory x a) /\
(forall top r,heap_ptr_at y top ->reusable_instance_ready y top r ->registered_storage_table prior(table_address r) ->
forall c k,instance_segments r c k ->segment_apart b len c k)).
{ intros b len Choice.
refine(replay_protected_region x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct Choice as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q & I & A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q & Away).
assert(q=r)by exact(reusable_address_unique x h top q r Q Ready A);subst q.
destruct Choice as[(-> & ->)|[(-> & ->)|S]].
+ exact(Away _ _ _ _ E Seg).
+ pose proof(Away _ _ _ _ E Seg)as Clear.
unfold segment_apart,early,span in *;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+ exact(Saved r I b len c k (or_intror(or_intror S))Seg). }
assert(New:live_cache y ws item).
{ pose proof Ry as(_ & _ & _ & _ & _ & _ & (stop & os & fs & wm & Ptr & Align & Bound & _) & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p & P & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(restore_cache_globals x y M Run)as(Byte & Name).
refine(cache_regions_frame x y hp stop ws item Cache Grow _ Dom Byte _).
+ exact Name.
+ intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split;[exact(Preserve X Rx0)|].
exists item,address,L';refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj Rows _))))).
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold contained_word,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(cache_owned_return y ws item kb bs pl rows n bo arr tx log builder msg fence first New
(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- split;[|exact Pin]. intros r I b len c k Region Seg.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & os & fs & wm & Layout) & _ & ExtY & _) & _).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
destruct Region as[Old|S].
+ refine(proj2(replay_protected_region x y bs pl rows n bo arr tx log address builder msg fence first prior X b len Rx Rx0 Old Pass _)
top r(proj1 Layout)Ready(Only r I)c k Seg).
intros h1 q Ptr Rq Registered d size Cell.
destruct(Cv _ Registered)as(other & J & Eq).
pose proof(proj1(Each other(in_or_app _ _ _(or_introl J))))as Qo.
assert(other=q)by exact(reusable_address_unique x h h1 other q Qo Rq Eq);subst other.
exact(Saved q J b len d size (or_introl Old)Cell).
+ exact(proj2(Replay b len(or_intror S))top r(proj1 Layout)Ready(Only r I)c k Seg).
Qed.

Theorem replay_path_snapshot (x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
(exists e w,state_frame e=state_frame x /\witer journal_guard journal_body e w /\state_frame y=state_frame w) ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X /\Qz314f.account_snapshot x y bs tx.
Proof.
intros M Links Bounds (e & w & Fe & W & Fw) Seed.
pose proof Bounds as(B & L & A & T & _).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
destruct(restore_bundle e w bs pl rows n bo arr tx log buf msg fence first floor ws kb X
Me (caller_table_links_frame x e Fe Links) Bounds W
(pinned_frame cacheTag x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fe Seed))as(Pin & Snap).
exact(conj(pinned_frame cacheTag w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fw Pin)
(account_snapshot_frame x w y bs tx Fw(account_snapshot_trans x e w bs tx
(account_snapshot_frame x x e bs tx Fe(account_snapshot_start x bs tx)) Snap))).
Qed.

Theorem replay_path_bundle (x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
(exists e w,state_frame e=state_frame x /\witer journal_guard journal_body e w /\state_frame y=state_frame w) ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros M Links Bounds Route Seed.
exact(proj1(replay_path_snapshot x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Route Seed)).
Qed.

Theorem epilogue_snapshot (x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,y) ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X /\Qz314f.account_snapshot x y bs tx.
Proof.
intros M Links Bounds Run Seed.
pose proof Bounds as(B & L & A & T & _).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
destruct(epilogue_exit x y(proj1 M)Run)as[Fr|(e & w & sw & Fe & _ & _ & W & _ & Fw)].
- split;[|exact(account_snapshot_frame x x y bs tx Fr(account_snapshot_start x bs tx))]. exact(pinned_frame cacheTag x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fr Seed).
- exact(replay_path_snapshot x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X
M Links Bounds (ex_intro _ e(ex_intro _ w(conj Fe(conj W Fw)))) Seed).
Qed.
Theorem epilogue_bundle (x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,y) ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros M Links Bounds Run Seed.
exact(proj1(epilogue_snapshot x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Run Seed)).
Qed.
End TrackCache.
End Qz3220.

Module Qz3221.
Import Qz1a81.
Import Qz314f.
Import Qz3115.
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
Import Qz18a0 Qz206f Qz2891 Qz1f55 Qz454 Qz2049 Qz455 Qz18f8 Qz160b Qz13d2 Qz34d Qzf47 Qz1c1 Qz2c1 Qz250 Qz1c5 Qz1c6 Qze5 Qz1b09 Qz2e3 Qzd8a Qz22 Qz13c1 Qzd57 Qz4be Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz2c4 Qz2ff Qz60f Qz10 Qzef9 Qz7e Qz12f9 Qz50 Qz3140 Qz30e8 Qz2e8e Qz321e Qz3220 Qz3219 Qz3116 Qz3218 Qz30f2 Qz30f1 Qz3115 Qz1a3 Qz5 Qz1d Qzc Qz2cd Qz1b08 Qz189c.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition finish_storage_site (start x y:T) bs pl rows n bo arr tx log buf msg fence first:=
forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
frame_record parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
startup_stack y parent prev ->observed_equal x y parent prev ->
forall mid ep en result z,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->
evaluate(Qz455.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
reached frame_iteration(dec_clock x)Qz34d.finish_body en ->state_frame en=state_frame ep ->
mapped en ->evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
clock y<=clock z ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
forall ws kb,witness_cache_after_workspaces start ws ->FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions x ((child,rec)::(parent,prev)::rest)) ->
account_snapshot en z bs tx /\full_packet z parent prev /\resumed_storage cacheTag x z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first.

End TrackCache.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
(* The parent can grow its log on a successful return. Preserve the
   pin while allowing the packet ownership predicate to change. *)
Definition pop_preserves_pins (x y:T) bs pl rows n bo arr tx log buf msg fence first:=
account_snapshot x y bs tx /\exists ws kb X,store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X /\
forall tag,pinned_bundle tag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists w k Y,pinned_bundle tag y bs pl rows n bo arr tx log buf msg fence first w k Y.

Theorem pop_storage_body input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first floor (x y:T) j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1d.entry_call start(cut+1) ->
saved_pair_words Qz1d.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1d.entry_call start driver head ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
(forall cacheTag,finish_storage_site cacheTag start x y bs pl rows n bo arr tx log buf msg fence first) ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y /\cache_motion x y /\
pop_preserves_pins x y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Layout Release P Res HeadSite Pre On Run Next Low Bank Step Inv Links Geo Body.
refine(pop_storage_resume input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first x y j _
D Layout Release P Res HeadSite Pre On Run Next Low Bank Step (proj1 Inv) _).
intros child rec parent prev rest Chain Fr Gap St Obs.
pose proof(reached_trans _ _ _ _ _ _ HeadSite(buffer_prefix_reached head x Pre))as Site.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Geo as(B & L & Bo & Arr & _).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
destruct(pop_storage_seed input ctxt s0 k x child rec _ bs pl rows n bo arr tx log buf msg fence first
D Site Chain ltac:(lia) Inv)as(ws & kb & Work & Key & OldSeed).
enough(Keep:forall tag,pinned_bundle tag x bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions x ((child,rec)::(parent,prev)::rest)) ->
account_snapshot x y bs tx /\resumed_storage tag x y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ split.
- destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions x ((child,rec)::(parent,prev)::rest)) x OldSeed)as(tag0 & Pin0).
split;[exact(proj1(Keep tag0 Pin0))|].
exists ws,kb,(chain_regions x ((child,rec)::(parent,prev)::rest));split;[exact OldSeed|].
intros tag Pin;destruct(Keep tag Pin)as(_ & w & k0 & Y & New & _);exists w,k0,Y;exact New.
- destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions x ((child,rec)::(parent,prev)::rest)) x OldSeed)as(tag & Pin).
exists tag,ws;exact(conj(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb _ tag x Pin))(proj2(Keep tag Pin))). }
intros cacheTag Seed.
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & RecX & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite RecX in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
assert(Act:driver_active y)by(destruct(frame_loop_enter y Next)as(w & G & Pos & _);exists w;split;assumption).
destruct(continuing_epilogue_trace_timed(dec_clock x)y j(proj1 M)Run Act Step)
as(mid & ep & en & At & Mid & Sel & Call & Route & Edge & Visit & End & Raw).
assert(Actual:exists result z,evaluate(Qz34d.finish_body,en)=(Some result,z) /\
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\clock y<=clock z /\
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u)).
{ destruct Raw as[(rv & z & E0 & Eq & Time)|(exn & z & E0 & (h & u & _ & H & _ & Catch & U) & Time)].
- exists (panSem.Return rv),z;split;[exact E0|];split;[left;now exists rv|];split;[lia|now left].
- exists (Exception(strlit "EvmErr")exn),z;split;[exact E0|];split;[right;now exists exn|];split;[exact Time|right;exists h,u;auto]. }
destruct Actual as(result & z & BodyRun & Flow & Time & Exit).
pose proof(proj1(nested_records_above _ _ _ _ _ N parent prev (or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(nested_frame_geometry _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(nested_frame_geometry _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _ (dec_clock x) _ _ M Visit).
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ BodyRun Me).
assert(Out:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ destruct Exit as[Eq|(h & u & H & Catch & U)].
- rewrite <-(f_equal globals Eq:globals y=globals z);exact(proj1(proj2 St)).
- assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(Su:startup_stack u parent prev)by(change(startup_stack(state_frame u)parent prev);now rewrite <-U).
rewrite <-(f_equal globals H:globals h=globals z).
exact(proj1(proj2(catch_observed h u parent prev Mh Fr Room Su Catch))). }
assert(Mm:mapped mid)by(change(mapped(state_frame mid));now rewrite Mid).
pose proof(pinned_frame cacheTag x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Mid Seed)as S1.
destruct(epilogue_snapshot cacheTag mid ep bs pl rows n bo arr tx log buf msg fence first floor ws kb _
Mm (caller_table_links_frame x mid Mid Links) Geo Call S1)as(S2 & PreSnap).
pose proof(pinned_frame cacheTag ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After End S2)as S3.
destruct(Body cacheTag child rec parent prev rest Chain Fr Gap ltac:(lia) Room St Obs mid ep en result z
At Mid Sel Call Route Edge Visit End Me BodyRun Flow Time Out ws kb Work Key S3)as(Snap & Packet & Resume).
split.
{ destruct Resume as(w & k0 & Y & Post & _).
refine(account_snapshot_trans x mid y bs tx (account_snapshot_frame x x mid bs tx Mid(account_snapshot_start x bs tx)) _).
refine(account_snapshot_trans mid en y bs tx (account_snapshot_frame mid ep en bs tx End PreSnap) _).
exact(account_snapshot_trans en z y bs tx Snap
(pop_suffix_snapshot cacheTag z y parent prev bs pl rows n bo arr tx log buf msg fence first w k0 Y
B After Mz Fr ltac:(lia) Room St Exit Post)). }
exact(resumed_suffix cacheTag x z y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first
B After Mz Fr ltac:(lia) Room St Exit Packet Resume).
Qed.
End Qz3221.

Module Qz3222.
Import Qz314f Qz3152.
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
Import Qz18a0 Qz2464 Qz2463 Qz1a6b Qz3 Qz1 Qz1a6f Qz18f8 Qz2462 Qz48c Qz486 Qz1733 Qze5 Qzd8a Qz324 Qzd57 Qz260 Qz17 Qz50 Qz1a7e Qz3220 Qz3079 Qz3115 Qz313b Qz1684 Qz5 Qz189c.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma replay_storage_high (h u:T) bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped h ->caller_table_links h ->creation_journal_bounds bs tx log bo arr floor ->
(exists e w,state_frame e=state_frame h /\witer journal_guard journal_body e w /\state_frame u=state_frame w) ->
pinned_bundle cacheTag h bs pl rows n bo arr tx log buf msg fence first ws kb X ->
epilogue_protected h u.
Proof.
intros M Links Bounds (e & w & E & Run & W) (_ & item & address & L & _ & _ & _ & _ & (prior & (rn & State) & _) & _).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite E).
destruct(payment_restore_iterations e w bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame h e E Links) Bounds
(rollback_live_frame h e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E (ex_intro _ rn(ex_intro _ prior(ex_intro _ L State)))) Run)
as(_ & _ & Prot & _).
exact(epilogue_trans h e u(epilogue_frame h e E)(epilogue_trans e w u Prot(epilogue_frame w u W))).
Qed.

Theorem caught_deposit_snapshot (s en z h last t:T) child err empty bs pl rows n bo arr tx log buf msg fence first floor ws kb X:
mapped s ->frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X /\Qz314f.account_snapshot s t bs tx.
Proof.
intros M Fr Act Empty Links Bounds Pre Run Caught Err Handler End Seed.
pose proof Bounds as(BL & Lo & Bo & Arr & _).
assert(LT:w2n log+journal_bytes<=w2n tx)by lia.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof Fee as(G & D0 & Byte & _).
pose proof(pinned_operand cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT
(conj G(conj D0(conj Byte(recovery_low _ _ _ Fr Fee)))) Seed)as Sh.
destruct(recovery_held s h child bs tx msg fence first X Fr Fee (proj1 Seed))as(_ & _ & Lh & _).
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).

pose proof(handler_replay_path h u Mh Restore)as Path.
pose proof(replay_storage_high h u bs pl rows n bo arr tx log buf msg fence first floor ws kb X Mh (Lh Links) Bounds Path Sh)as High.
destruct(replay_path_snapshot cacheTag h u bs pl rows n bo arr tx log buf msg fence first floor ws kb X Mh (Lh Links) Bounds Path Sh)as(Su & Snap).
pose proof(mapped_preserved _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:active_child u child)by(unfold active_child;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:has_word u(strlit "err")err)by(unfold has_word;rewrite(frame_slot_sound _ failed_create_restore eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }

destruct Change as(Gl & Dom & Order & Words).
split.
2:{ exact(account_snapshot_trans s h t bs tx
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X s h Seed D0 Byte (recovery_low _ _ _ Fr Fee))
(account_snapshot_trans h u t bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X u t Su Dom Order
(recovery_low _ _ _ Fr (conj Gl(conj Dom(conj Order Words))))))). }
refine(pinned_operand cacheTag u t bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT _ Su).
exact(conj Gl(conj Dom(conj Order(recovery_low _ _ _ Fr (conj Gl(conj Dom(conj Order Words))))))).
Qed.


End TrackCache.
End Qz3222.

Module Qz3223.
Import Qz314f Qz3152.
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
Import SourceSemantics.
Import lemmas.
Import Qz1eef Qz20fd Qz1a59 Qz292c Qz1d6e Qzd62 Qzdb Qz2f5 Qz2be Qze5 Qz1b09 Qzd57 Qz17 Qz942 Qz47f Qzef9 Qz306f Qz3051 Qz304b Qz3046 Qz3115 Qz96b Qz1950 Qz5 Qz67b Qz2328 Qz162.
Import Qz4b.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Local Definition result_names:=Eval vm_compute in call_closure 5000 [] (map strlit["set_retdata";"stack_push";"address_to_u256"]).
Local Definition result_allow f:=existsb(fun g=>bool_decide(g=f))result_names.

Lemma result_storage_keys (s t:T) p r:
(p=failed_message_result \/p=cleanup_result \/p=create_success_tail) ->mapped s ->evaluate(p,s)=(r,t) ->
forall k,List.In k (strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Which M Run k I;refine(run_keeps_key k result_allow _ (p,s)(proj1 M) _ _ _ Run).
- destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
- destruct Which as[->|[->| ->]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
Qed.

Lemma bundle_pop_frame (s t:T) ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
full_packet s ev rec ->be t=be s ->
(forall k,List.In k (strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall hp,heap_ptr_at s hp ->w2n hp<=scratchStart ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
pop_span s s t ev [] /\forall bs tx msg fence first,preserves_reservations s t bs tx msg fence first) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
full_packet t ev rec /\pop_headers s t ev /\
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot s t bs tx.
Proof.
intros BL LT Full Byte Keys Effects Seed.
pose proof Seed as(Rt & item & address & L & (Placed & C) & Gaps & Loc & High & Rows & Saved).
pose proof(proj1 C)as(hp & H & Al & Lim & Base & Cache).
destruct(Effects hp H Lim)as(Keep & (Dom & Mono & Words & _) & Pass).
split;[exact(full_packet_frame s t ev rec Full Dom Mono Words)|].
split;[exact(owned_pop_headers s t ev rec Full Words)|].
split;[|exact(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X s t hp Seed H Dom Byte (fun a _=>Keep a))].
split;[exact(Pass bs tx msg fence first X Rt)|].
pose proof(Pass bs tx msg fence first X Rt)as(stop & _ & _ & _ & Ptr & Align & Bound & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(h & P & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
pose (builder:=BuilderKeyBuffer buf).
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Saved))))).
- refine(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed _).
pose proof Rt as(h0 & _ & _ & _ & H0 & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-;intros;apply Keep;lia.
- refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _
(proj1(proj2 C))(proj1(proj2(proj2 C)))
(Pass bs tx msg fence first _ (cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first C))).
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(cache_regions_frame s t hp stop ws item Cache Grow (Keys _ (or_introl eq_refl)) Dom Byte _).
intros b len a Part W;apply Keep.
pose proof(cache_regions_fit s hp ws item Base Cache b len Part);unfold contained_word in W;lia.
- refine(rows_heap_step s t hp stop bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) L Rows _ _ BL LT).
+ constructor;[exact H|exact Ptr|exact Align|exact(conj Grow Bound)|apply Keys;right;now left|apply Keys;do 2 right;now left|exact Dom|exact Byte|exact Keep].
+ intros k I;apply Keys;do 3 right;exact I.
Qed.

Lemma pop_result_bundle (s t:T) p ev rec r bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(p=failed_message_result \/p=cleanup_result \/p=create_success_tail) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
gas_cell s ev 216=panSem.Word(n2w 0) ->
parent_push_fits s ev ->return_log s ev rec ->full_packet s ev rec ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
full_packet t ev rec /\pop_headers s t ev /\
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot s t bs tx.
Proof.
intros BL LT Which M Fr Lo Room St Zero Fit Log Full Run Flow.
apply(bundle_pop_frame s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT Full
(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) (result_storage_keys s t p r Which M Run)).
intros hp H Lim.
{ destruct Which as[->|[->| ->]].
- exact(pop_message_result s s t failed_message_result ev rec [] r hp (or_introl eq_refl) M Fr Lo Room St H Lim Zero Fit Log Full
ltac:(intros a b I;inversion I) ltac:(intros a b I;inversion I) Run Flow).
- exact(pop_message_result s s t cleanup_result ev rec [] r hp (or_intror eq_refl) M Fr Lo Room St H Lim Zero Fit Log Full
ltac:(intros a b I;inversion I) ltac:(intros a b I;inversion I) Run Flow).
- exact(pop_create_result s s t ev rec [] r hp M Fr St H Lim Fit Log Full
ltac:(intros a b I;inversion I) ltac:(intros a b I;inversion I) Run Flow). }

Qed.
End TrackCache.
End Qz3223.

Module Qz3224.
Import Qz321a Qz314f Qz3152.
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
Import Qz1eef Qz20fd Qz1a59 Qz28a4 Qz2640 Qzd62 Qz1ea2 Qzf0a Qz1 Qze5 Qzd57 Qz17 Qz47f Qz10 Qz321e Qz3053 Qz3115 Qz5 Qz67b Qzc Qz1709.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem rollback_bundle (x y:T) child bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped x ->has_word x(strlit "child")child ->frame_record child ->
rollback_ready x child ->child_message_links x child msg ->
evaluate(rollback_child_call,x)=(None,y) ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot x y bs tx.
Proof.
intros BL LT M Ch Fr Ready Links Call Seed.
destruct Ready as[(A & B)|(bound & account & storage & Access & Le)].
{ destruct(source_work_total statement_steps rollback_child_call x)as(k & Debit).
destruct(unchanged_child_rollback_call x y child k M Ch A B Call Debit)as(_ & Mem & Keys).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Byte & _).
split;[|exact(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y Seed D Byte (fun a _=>Mem a))].
exact(storage_low_step cacheTag x y rollback_child_call None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT Call
(fun q _=>Keys q)(fun a _=>Mem a) Seed). }
destruct Seed as(Rx & item & address & L & (Placed & C) & Gaps & Loc & High & Rows & Saved).
pose (builder:=BuilderKeyBuffer buf).
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof(cache_owns x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
pose proof(join_reservations x bs tx msg fence first owns X Rt Rx)as Both.
assert(R:rollback_ready x child)by(right;exists bound,account,storage;auto).
split.
2:{ exact(changed_pop_snapshot x y child bs tx msg fence first bound account storage _ M Ch Fr Access Links Both
(or_introl(or_introl(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))))
ltac:(left;left;left;right;auto) ltac:(left;left;right;auto) Call). }
destruct(pop_rollback_words x y child bs tx msg fence first _ M Ch Fr R Links Both
(or_introl(or_introl(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))))
ltac:(left;left;left;right;auto) ltac:(left;left;right;auto) Call)as(Post & Keep & _).
destruct(rollback_cache_rows bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) kb BL LT
x y child bound account storage ws item L M Ch Fr Access Links Call C Rows)as(New & Final).
split;[exact(runtime_subset y bs tx msg fence first X _ Post (fun b len A=>or_intror A))|].
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj Final Saved))))).
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(Keep (n2w 88)(w2n bs+80-88)a).
+ left;left;left;left;right;right;right;right;right;split;reflexivity.
+ pose proof(proj1 C)as(_ & _ & _ & _ & Base & _).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Base;lia.
- exact(cache_owned_return y ws item kb bs pl rows n bo arr tx log builder msg fence first New
(proj1(proj2 C))(proj1(proj2(proj2 C)))
(runtime_subset y bs tx msg fence first owns _ Post (fun b len A=>or_introl A))).
Qed.
End TrackCache.
End Qz3224.

Module Qz3225.
Import Qz314f Qz3152.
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
Import SourceSemantics.
Import Qz1eef Qz1a59 Qzd62 Qz1bf6 Qz1ea2 Qzf0a Qzdb Qz485 Qz1 Qz120d Qz1f52 Qze5 Qz1b09 Qzd57 Qz17 Qz47f Qz1b00 Qz1c51 Qz321e Qz304f Qz3052 Qz3223 Qz3053 Qz3224 Qz3046 Qz3115 Qz1b0a Qz5 Qz1ad9 Qz162.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem failed_message_bundle (s t:S) child ev rec r bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
pop_ready s ev rec ->full_packet s ev rec ->
has_word s(strlit "child")child ->frame_record child ->
rollback_ready s child ->child_message_links s child msg ->
evaluate(failed_message_arm,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall b len,packet_allocations s ev b len ->X b len) ->
account_snapshot s t bs tx /\full_packet t ev rec /\pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall b len,packet_allocations t ev b len ->X b len).
Proof.
intros BL LT M Fr Low Gap Ready Full Ch Child Rdy Links Run Flow Seed Cover.
pose proof Seed as(Rt & item & address & L & (_ & C) & _).
pose proof Rt as(hp & _ & _ & _ & Ptr & _ & Hi & _).
change(w2n hp<=scratchStart)in Hi.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first C)as Cache.
pose proof(join_reservations s bs tx msg fence first _ X Cache Rt)as Both.
destruct(pop_rollback_words s a child bs tx msg fence first _ M Ch Child Rdy Links Both
ltac:(left;left;left;left;left;auto) ltac:(left;left;left;right;auto) ltac:(left;left;right;auto) Roll)
as(_ & Keep & High).
assert(H:forall i,i<=232 ->gas_cell a ev i=gas_cell s ev i).
{ intros i I;apply High;rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Ra:pop_ready a ev rec).
{ refine(pop_ready_frame s a ev rec Ready (pre_keys _ _ _ _ (proj1 M) (or_introl eq_refl) Roll) _ (H 88 ltac:(lia))).
intros i I;apply H;unfold success_parent_fields in I;cbn in I;lia. }
pose proof(proj1(proj1 Ra))as Ev.
assert(Rc:pop_ready c ev rec).
{ refine(pop_ready_frame a c ev rec Ra (fun k _=>failed_accounting_key a c None k(proj1 Ma) Account)
(accounting_parent_fields a c ev None (proj1 Ma) Ev Fr Account) _).
apply(failed_accounting_frame a c ev None(proj1 Ma) Ev Account).
intros j J;apply field_apart;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Pa:heap_ptr_at a hp)by(unfold heap_ptr_at;rewrite(fail_heap rollback_child_call s a None (proj1 M)(or_introl eq_refl)Roll);exact Ptr).
assert(Pc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(failed_accounting_key a c None _ (proj1 Ma)Account);exact Pa).
assert(W:forall w,owned_packet_cell s ev w ->memory a w=memory s w).
{ intros w Q;pose proof(full_pair s ev rec Full)as Pair.
destruct(active_cell_shape_hp s ev rec hp w Pair Fr Ptr Q)as[Prev|[Band|[->| ->]]].
- destruct(packet_heap_reserved s ev rec hp w Pair Fr Ptr Q Prev)as(base & len & Seg & Cell).
exact(Keep base len w (or_intror(Cover base len(or_introl Seg)))Cell).
- apply High;lia.
- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia. }
assert(Fa:full_packet a ev rec).
{ refine(full_packet_frame s a ev rec Full (proj1(evaluate_invariants _ _ _ _ Roll)) _ W).
intros l(h & H0 & V);exists h;rewrite(fail_heap rollback_child_call s a None (proj1 M)(or_introl eq_refl)Roll);auto. }
pose proof(pop_failed_accounting a c ev rec None(proj1 Ma)Ev Fr Account)as Tail.
pose proof(pop_alloc_span s a c ev rec [] hp Fr Fa Pa Hi ltac:(intros p q I;inversion I)
(fixed_pop_alloc a c ev rec Tail))as(Dc & Gc & Wc & _).
pose proof(full_packet_frame a c ev rec Fa Dc Gc Wc)as Fc.
destruct(rollback_bundle cacheTag s a child bs pl rows n bo arr tx log buf msg fence first ws kb X
BL LT M Ch Child Rdy Links Roll Seed)as(Sa & Snap).
pose proof(storage_low_step cacheTag a c failed_accounting None bs pl rows n bo arr tx log buf msg fence first ws kb X
BL LT Account (fun k _=>failed_accounting_key a c None k(proj1 Ma) Account)
(fun w A=>proj1(proj2(proj2 Tail))w(or_introl A)) Sa)as Sc.
destruct Rc as(St & Fit & Log & Zero).
destruct(pop_result_bundle cacheTag c t failed_message_result ev rec r bs pl rows n bo arr tx log buf msg fence first ws kb X
BL LT (or_introl eq_refl) (mapped_preserved _ _ _ _ Account Ma) Fr Low Gap St Zero Fit Log Fc End Flow Sc)
as(Ft & Headers & Bundle & EndSnap).
split.
{ destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
exact(account_snapshot_trans s a t bs tx Snap
(account_snapshot_trans a c t bs tx
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X a c Sa D B
(fun w A=>proj1(proj2(proj2 Tail))w(or_introl A))) EndSnap)). }
refine(conj Ft(conj Bundle _)).
intros base len Q;apply Cover.
apply(proj1(pop_headers_back s a ev(owned_pop_headers s a ev rec Full W))).
apply(proj1(pop_headers_back a c ev(owned_pop_headers a c ev rec Fa Wc))).
exact(proj1(pop_headers_back c t ev Headers)base len Q).
Qed.
End TrackCache.
End Qz3225.

Module Qz3226.
Import Qz314f.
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
Import Qz1f4f Qzd62 Qz1ea2 Qzf0a Qz485 Qz1 Qz120d Qz488 Qz2be Qz2bc Qz1f52 Qze5 Qz1b09 Qz2e3 Qz11f8 Qzd57 Qz17 Qz487 Qz47f Qz2ea4 Qz3052 Qz3225 Qz3223 Qz3070 Qz321d Qz3219 Qz3046 Qz2ea3 Qz30f1 Qz3115 Qz1b90 Qz5 Qz2328.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem storage_arm (s u t:T) p child top parent prev rest r bs pl rows n bo arr tx log buf msg fence first ws kb:
let builder:=BuilderKeyBuffer buf in
let X:=chain_regions s ((child,top)::(parent,prev)::rest) in
current_chain s child top ((parent,prev)::rest) ->
receipt_packet_stack s msg ->receipt_order s ->
frame_record parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
pop_ready u parent prev ->full_packet u parent prev ->
mapped u ->has_word u(strlit "child")child ->
((p=failed_message_arm /\frame_record child /\rollback_ready u child /\child_message_links u child msg) \/
((p=returned_message_arm \/p=successful_create_result) /\
indexed_stack_state u parent prev bs pl rows n bo arr tx log builder msg fence first)) ->
evaluate(p,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
pop_headers s u parent ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X ->
account_snapshot u t bs tx /\full_packet t parent prev /\resumed_storage cacheTag s t child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros builder X C Floor Order Fr Gap Low Room Ready Full M Ch Cases Run Flow Prefix BL After Seed.
pose proof(proj1 Seed)as Ru.
destruct(pop_headers_back s u parent Prefix)as(Back & Headers).
assert(Both:forall b len,packet_allocations u parent b len ->X b len /\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[exists parent,prev;split;[right;now left|exact Old]|
exact(Floor child top _ C parent prev (or_intror(or_introl eq_refl)) b len Old)]. }
assert(Chain:reserved_chain u bs tx msg fence first [(parent,prev)]).
{ exists X;split;[exact Ru|].
intros ev reg [Eq|[]] b len Part;injection Eq as <- <-;exact(Both b len (or_introl Part)). }
assert(LogSpace:reserved_log u bs tx msg fence first parent).
{ intros l data cap Slot Data Size Small Under.
assert(A:packet_allocations u parent data (8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item & High);split;[exact High|exists X;auto]. }
destruct Cases as[(-> & Fc & Rdy & Links)|(Which & I)].
{ destruct(failed_message_bundle cacheTag u t child parent prev r bs pl rows n bo arr tx log buf msg fence first ws kb X
BL After M Fr Low Room Ready Full Ch Fc Rdy Links Run Flow Seed (fun b len A=>proj1(Both b len A)))
as(Snap & Ft & Post & Cover).
split;[exact Snap|].
split;[exact Ft|exists ws,kb,X;auto]. }
assert(Arms:exists tail,p=Seq incorporate_success_call tail /\(tail=cleanup_result \/tail=create_success_tail)).
{ destruct Which as[->| ->];[exists cleanup_result|exists create_success_tail];split;auto;reflexivity. }
destruct Arms as(tail & -> & Options).
destruct(cleanup_step_then incorporate_success_call tail _ _ _
ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto)
(proj1 M) Run Flow)as(z & Merge & Tail).
destruct(pop_success_ready u z child parent prev bs pl rows n bo arr tx log builder msg fence first
M Fr Gap Ch I Ready Full Chain LogSpace Merge)as(_ & (St & Fit & Log & Zero) & Fz & _).
destruct(pop_merge_storage cacheTag s u z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ws kb
C Floor Order Fr Gap Full M Ch I Merge Prefix After Seed)as(Snap & ws1 & kb1 & Y & Post & Old & New).
destruct(pop_result_bundle cacheTag z t tail parent prev r bs pl rows n bo arr tx log buf msg fence first ws1 kb1 Y
BL After (or_intror Options) (mapped_preserved _ _ _ _ Merge M) Fr Low Room St Zero Fit Log Fz Tail Flow Post)
as(Ft & Keep & Final & EndSnap).
split;[exact(account_snapshot_trans u z t bs tx Snap EndSnap)|].
split;[exact Ft|exists ws1,kb1,Y;split;[exact Final|split;[exact Old|]]].
intros b len A;exact(New b len (proj1(pop_headers_back z t parent Keep)b len A)).
Qed.
End TrackCache.
End Qz3226.

Module Qz3227.
Import Qz314f.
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
Import Qz1a59 Qz1bf6 Qz2f5 Qz488 Qz151 Qze5 Qz1b09 Qzd57 Qz17 Qz487 Qz942 Qz47f Qz50 Qz3223 Qz304b Qz3219 Qz304e Qz3046 Qz1950 Qz5 Qz162.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Local Definition dispatch_names:=Eval vm_compute in call_closure 5000 [] (Qz942.callees finish_dispatch).
Local Definition dispatch_allow f:=existsb(fun g=>bool_decide(g=f))dispatch_names.

Lemma dispatch_storage_keys (s t:T) p r:
(p=finish_dispatch \/p=failed_message_arm \/p=returned_message_arm \/p=successful_create_result) ->
mapped s ->evaluate(p,s)=(r,t) ->
forall k,List.In k (strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Which M Run k I;refine(run_keeps_key k dispatch_allow _ (p,s)(proj1 M) _ _ _ Run).
- destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
- destruct Which as[->|[->|[->| ->]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
Qed.

Theorem dispatch_storage_tail (x s u v t:T) p r o child top parent prev rest bs pl rows n bo arr tx log buf msg fence first:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->state_frame u=state_frame s ->frame_record parent ->
evaluate(finish_dispatch,s)=(r,t) ->
(p=failed_message_arm \/p=returned_message_arm \/p=successful_create_result) ->
evaluate(p,u)=(o,v) ->pop_tail v t parent prev ->
full_packet v parent prev ->
resumed_storage cacheTag x v child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
account_snapshot v t bs tx /\full_packet t parent prev /\
resumed_storage cacheTag x t child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros BL LT M Eq Fr Run Which Arm Tail Full (ws & kb & Y & Bundle & Old & New).
assert(Mu:mapped u)by(change(mapped(state_frame u));now rewrite Eq).
assert(Byte:be t=be v).
{ destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Arm)as(_ & _ & Bv & _).
rewrite Bt,Bv;exact(f_equal be(eq_sym Eq)). }
assert(Keys:forall k,List.In k (strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->
FLOOKUP(globals t)k=FLOOKUP(globals v)k).
{ intros k I;rewrite(dispatch_storage_keys s t _ _ (or_introl eq_refl) M Run k I),
(dispatch_storage_keys u v _ _ (or_intror Which) Mu Arm k I).
now rewrite(f_equal globals Eq:globals u=globals s). }
assert(Effects:forall hp,heap_ptr_at v hp ->w2n hp<=scratchStart ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory v a) /\
pop_span v v t parent [] /\forall bs tx msg fence first,preserves_reservations v t bs tx msg fence first).
{ intros hp Ptr Hi;destruct Tail as(D & G & W & Pass).
split;[intros a A;apply W;left;lia|].
split;[refine(conj D(conj G(conj _ _)))|exact Pass].
- intros a Q;apply W;destruct(active_cell_shape_hp v parent prev hp a(full_pair v parent prev Full)Fr Ptr Q)as[A|A];[left;lia|now right].
- intros p0 q I;inversion I. }
destruct(bundle_pop_frame cacheTag v t parent prev bs pl rows n bo arr tx log buf msg fence first ws kb Y BL LT Full Byte Keys Effects Bundle)
as(Ft & Headers & Next & Snap).
split;[exact Snap|].
split;[exact Ft|exists ws,kb,Y;split;[exact Next|split;[exact Old|]]].
intros b len A;exact(New b len (proj1(pop_headers_back v t parent Headers)b len A)).
Qed.
End TrackCache.
End Qz3227.

Module Qz3228.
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
Import Qzd6b Qz18a0 Qz1eef Qz1a59 Qz2640 Qz245b Qzd62 Qz1b09 Qzd57 Qz47a Qz11d3 Qz2ea9 Qz50 Qz3060 Qz3223 Qz3115 Qzd6c Qz5 Qz9ec Qz6b0 Qz162 Qze1d Qz189c.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma switched_storage (en x:S) parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
full_packet en parent prev ->
state_frame x=state_frame(switch_parent en parent prev) ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros BL LT Full Eq Seed.
set(u:=switch_parent en parent prev)in *.
refine(proj1(proj2(proj2(bundle_pop_frame cacheTag en x parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X
BL LT Full (f_equal be Eq) _ _ Seed)))).
- intros k I;rewrite(f_equal globals Eq:globals x=globals u).
unfold u,switch_parent;cbn[set_global set_globals globals].
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros h H Lim.
assert(Same:memory x=memory en)by exact(f_equal memory Eq).
split;[intros;now rewrite Same|split].
+ refine(conj(f_equal memaddrs Eq)(conj _(conj _ _))).
* intros low(hp & P & Bound);exists hp;rewrite(f_equal globals Eq:globals x=globals u).
unfold u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
* intros;now rewrite Same.
* intros;now rewrite Same.
+ intros b t m f g;exact(preserve_reservations_trans en u x b t m f g
(proj1(switch_keeps_reservations en parent prev b t m f g))
(preserve_reservations_frame u x b t m f g Eq)).
Qed.

Lemma switched_storage_handles (en x:S) parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X:
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
caller_table_links en ->w2n(block_key_address bs)+59<=w2n tx ->
state_frame x=state_frame(switch_parent en parent prev) ->
lookup_handles x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first.
Proof.
intros (_ & item & addr & rows0 & (_ & C) & _) Links Gap Eq.
pose (builder:=BuilderKeyBuffer buf).
pose proof(cache_owns en ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(R:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)
by(exact(runtime_subset en bs tx msg fence first _ _ Rt (fun b len A=>or_introl A))).
set(u:=switch_parent en parent prev).
assert(U:caller_table_links u).
{ intros b t B T;unfold u,switch_parent in B,T;cbn[set_global set_globals globals]in B,T;
rewrite !FLOOKUP_UPDATE in B,T.
destruct(Links b t B T)as(Order & Fields & Block).
assert(Keep:forall h,heap_ptr_at en h ->heap_ptr_at u h).
{ intros h H;unfold heap_ptr_at,u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
split;[exact Order|split].
- intros spec I;destruct(Fields spec I)as(h & r & H & Slot & Tr).
exists h,r;exact(conj(Keep h H)(conj Slot(truncate_row_data en u h r eq_refl eq_refl eq_refl Tr))).
- destruct Block as(h & r & H & Slot & Tr & W).
exists h,r;exact(conj(Keep h H)(conj Slot(conj(truncate_row_data en u h r eq_refl eq_refl eq_refl Tr)W))). }
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
exact(preserve_reservations_frame u x bs tx msg fence first Eq O
(proj1(switch_keeps_reservations en parent prev bs tx msg fence first)O R)). }
split.
- exact(receipt_lookup_indexes x _ _ _ _ _ _ _ _ _ _ _ _ Rx (caller_table_links_frame u x Eq U) Gap).
- split.
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 152 20 24 4)(or_introl eq_refl)).
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End TrackCache.
End Qz3228.

Module Qz3229.
Import Qz314f Qz3152.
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
Import Qz292c Qz1ea2 Qzf0a Qz1 Qz488 Qz151 Qze5 Qz1b09 Qz2e3 Qzd8a Qzd57 Qz17 Qz47a Qz487 Qz47f Qz1b00 Qz50 Qz2ea4 Qz306d Qz3052 Qz306c Qz3054 Qz3226 Qz3219 Qz3227 Qz3228 Qz304e Qz3046 Qz2ea3 Qz30f1 Qz3115 Qz96b Qz5 Qz9ec Qz189c.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma headers_join (x en mid u:S) parent prev:
pop_headers x en parent ->full_packet en parent prev ->
(forall a,owned_packet_cell en parent a ->memory mid a=memory en a) ->
state_frame u=state_frame(switch_parent mid parent prev) ->
pop_headers x u parent.
Proof.
intros (D & L & Tab & Vec) Full W Eq.
assert(Same:memory u=memory mid)by exact(f_equal memory Eq).
destruct(owned_pop_headers en u parent prev Full ltac:(intros;rewrite Same;auto))as(D1 & L1 & Tab1 & Vec1).
split;[now rewrite D1|split;[now rewrite L1|split]].
- intros t Slot i Bound;rewrite(Tab1 t Slot i Bound);apply Tab;[now rewrite <-D1|exact Bound].
- intros t Slot i Bound;rewrite(Vec1 t Slot i Bound);apply Vec;[now rewrite <-L1|exact Bound].
Qed.

Theorem dispatch_storage_ready (x en mid s u v last:S) child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ws kb empty p o r:
let X:=chain_regions x ((child,top)::(parent,prev)::rest) in
current_chain x child top ((parent,prev)::rest) ->receipt_packet_stack x msg ->receipt_order x ->
mapped s ->frame_record child ->frame_record parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame u=state_frame s ->has_word u(strlit "child")child ->
parent_output_state en parent ->parent_push_fits en parent ->return_log en parent prev ->
pop_resources en parent prev rest bs tx msg fence first ->pop_roots en bs tx msg fence first ->
pop_headers x en parent ->deposit_effect en mid child parent prev rest bs tx msg fence first ->
state_frame u=state_frame(switch_parent mid parent prev) ->
((p=failed_message_arm /\rollback_ready mid child /\child_message_links mid child msg) \/
((p=returned_message_arm \/p=successful_create_result) /\caller_table_links mid)) ->
evaluate(finish_dispatch,s)=(r,last) ->
evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
pop_tail v last parent prev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+59<=w2n tx ->
pinned_bundle cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb X ->
account_snapshot mid last bs tx /\full_packet last parent prev /\resumed_storage cacheTag x last child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros X C Floor Order M Fc Fr Gap Low Room Ev Cur E Eq Ch Out Fit0 Log0 Resources Roots Prefix Effect Sw Arms Dispatch Run Flow Tail BL LT Addr Seed.
assert(G:globals u=globals s)by exact(f_equal globals Eq).
assert(Mu:mapped u)by(change(mapped(state_frame u));now rewrite Eq).
destruct(switched_deposit_parent en mid u child parent prev rest bs tx msg fence first Fc Fr Gap Effect Sw
Out Fit0 Log0 Resources Roots)as(Fit & Log & Full & Pl & Zero & _).
assert(Ready:pop_ready u parent prev).
{ refine(conj _(conj Fit(conj Log Zero)));unfold active_child in Ev.
refine(conj _(conj _(conj(ex_intro _ empty _)Pl)));unfold active_child;now rewrite G. }
pose proof Effect as(_ & (Full0 & (D & Grow & W & _) & _) & _).
pose proof(full_packet_frame en mid parent prev Full0 D Grow W)as FullMid.
pose proof(switched_storage cacheTag mid u parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT FullMid Sw Seed)as SeedU.
assert(Which:p=failed_message_arm \/p=returned_message_arm \/p=successful_create_result)by tauto.
assert(Body:account_snapshot u v bs tx /\full_packet v parent prev /\resumed_storage cacheTag x v child top parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ refine(storage_arm cacheTag x u v p child top parent prev rest o bs pl rows n bo arr tx log buf msg fence first ws kb
C Floor Order Fr Gap Low Room Ready Full Mu Ch _ Run Flow (headers_join x en mid u parent prev Prefix Full0 W Sw) BL LT SeedU).
destruct Arms as[(Bad & R & L)|(Good & Success)].
- left;exact(conj Bad(conj Fc(conj (rollback_ready_frame mid u child (f_equal memory Sw)(f_equal memaddrs Sw)(f_equal be Sw)R)
(child_message_links_frame mid u child msg (f_equal memory Sw) L)))).
- right;exact(conj Good(conj(proj1 Ready)(switched_storage_handles cacheTag mid u parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X Seed Success Addr Sw))). }
destruct Body as(Snap & Fv & Bv).
destruct(dispatch_storage_tail cacheTag x s u v last p r o child top parent prev rest bs pl rows n bo arr tx log buf msg fence first
BL LT M Eq Fr Dispatch Which Run Tail Fv Bv)as(EndSnap & Post).
split;[|exact Post].
refine(account_snapshot_trans mid u last bs tx _
(account_snapshot_trans u v last bs tx Snap EndSnap)).
exact(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X mid u Seed
(f_equal memaddrs Sw)(f_equal be Sw)(fun a _=>f_equal (fun m=>m a)(f_equal memory Sw:memory u=memory mid))).
Qed.
End TrackCache.
End Qz3229.

Module Qz322a.
Import Qz314f.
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
Import Qz1c53 Qz292c Qz1ea2 Qzf0a Qzdb Qz1 Qz488 Qz44f Qz34d Qz1f52 Qz150 Qze5 Qz1b09 Qz2e3 Qzd57 Qz17 Qz47a Qz487 Qz47f Qz2ff Qz50 Qz3140 Qz2ea4 Qz3078 Qz3066 Qz3069 Qz306d Qz3076 Qz306c Qz3077 Qz3054 Qz3229 Qz3219 Qz3072 Qz3046 Qz2ea3 Qz30f1 Qz3115 Qz96b Qz1b0a Qz5 Qz11f1 Qz100d Qz9ec Qz189c.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_storage_site (base en z:S) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
let X:=chain_regions base ((child,rec)::(parent,prev)::rest) in
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_link en rec parent prev (n2w 2) message ->
forall sn mid,lreach Qz34d.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->gas_cell mid rec 8=panSem.Word prev ->
forall ws kb,pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,pinned_bundle cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot en mid bs tx.

Lemma accounting_storage (base en z:S) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first result empty ws kb:
let X:=chain_regions base ((child,rec)::(parent,prev)::rest) in
current_chain base child rec ((parent,prev)::rest) ->
receipt_packet_stack base msg ->receipt_order base ->pop_headers base en parent ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+59<=w2n tx ->
caller_table_links en ->pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
mapped en ->current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
frame_record child ->w2n child+280<=w2n parent ->parent_output_state en parent ->message_support en child parent ->
parent_push_fits en parent ->return_log en parent prev ->full_packet en parent prev ->
pop_resources en parent prev rest bs tx msg fence first ->pop_roots en bs tx msg fence first ->
child_message_links en child msg ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->
frame_record p /\w2n child+280<=w2n r /\full_packet en p r) ->
(forall sn mid,lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child) ->
output_packet en parent prev rec ->
pop_account_sites en z child rec parent prev rest bs tx msg fence first ->
creation_storage_site base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
account_snapshot en z bs tx /\full_packet z parent prev /\resumed_storage cacheTag base z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros X C0 Floor Order Prefix BL LT Addr Links Seed M Chain Empty Fr Low Gap Flow Run Prev Fc Above ParentOut Support Fit Log Full Resources Roots Child0 Pack Restore Output Sites Deposit.
pose proof Chain as(A & R & Sp).
assert(Link:exists kind message,frame_link en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail & Eq);injection Eq as <- <- <-;exists k,m;exact Saved. }
destruct Link as(kind & message & Link).
destruct(pop_switch en z child rec parent prev kind message result empty M A R Empty Link Flow Run Prev)
as(s & last & At & Ev & Cur & Ch & K & Msg & E & Switch & Call & End).
assert(Window:kind<>n2w 2 ->forall p v,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(None,v) ->selected_output_range v scratchStart(w2n prev)).
{ intros NC p v Which Done.
destruct Switch as[(_ & Eq & Off & Size)|(Bad & _)];[|contradiction].
exact(output_after_arm en s v parent prev rec p (path_mapped _ _ _ _ M At) Fr Ev Output Eq Off Size
Which Done (message_output_fields en s v child parent prev p empty M (path_mapped _ _ _ _ M At) At Fc Fr ltac:(lia) Low Gap Ev Cur Ch E Eq ParentOut Support Which Done)). }
destruct(pop_dispatch_arm en s last result parent prev kind child empty (path_mapped _ _ _ _ M At)
Ev K Ch E At Fr Low Gap Flow Call Window)as(p & x & v & o & Eq & C & CaseP & Path & Body & Out & Tail).
assert(Which:p=failed_message_arm \/p=returned_message_arm \/p=successful_create_result)by tauto.
assert(Middle:exists mid ws1 kb1,state_frame x=state_frame(switch_parent mid parent prev) /\
deposit_effect en mid child parent prev rest bs tx msg fence first /\
((p=failed_message_arm /\rollback_ready mid child /\child_message_links mid child msg) \/
((p=returned_message_arm \/p=successful_create_result) /\caller_table_links mid)) /\
pinned_bundle cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot en mid bs tx).
{ destruct Switch as[(_ & F & _)|(Two & sn & mid & Path0 & F & K0 & Ch0 & Msg0 & Pre & Saved & Sw)].
- exists en,ws,kb;split;[exact(eq_trans Eq F)|split].
+ split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full|split].
* split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
* split;[intros Q Qr;exists Q;split;[exact Qr|intros;assumption]|intros;assumption].
+ split;[|exact(conj Seed(account_snapshot_start en bs tx))].
destruct Which as[Bad|Good];[left;exact(conj Bad(conj(proj1 Support)Child0))|right;auto].
- subst kind.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved)
as(_ & (High & Pass & Park) & Fail & Success).
destruct(Deposit result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved ws kb Seed)
as(ws1 & kb1 & New).
destruct(deposit_prefix_growth en sn mid M F Pre)as(Dom & Grow).
exists mid,ws1,kb1;split;[exact(eq_trans Eq Sw)|split].
+ exact(conj High (deposit_packet_frame en mid child parent prev rest bs tx msg fence first Pack High Dom Grow Pass Park)).
+ split;[|exact New].
assert(E160:gas_cell s child 160=gas_cell mid child 160)by(unfold gas_cell;now rewrite(f_equal memory Sw:memory s=memory mid)).
destruct CaseP as[(_ & [(NZ & Bad)|(Zero & Good)])|(Ne & _)].
* left;split;[exact Bad|split;[exact(Restore sn mid Path0 F Pre)|apply Fail;now rewrite <-E160]].
* right;split;[now right|apply Success;now rewrite <-E160].
* exact(False_rect _ (Ne eq_refl)). }
destruct Middle as(mid & ws1 & kb1 & Sw & Effect & Arms & New & Snap).
destruct(dispatch_storage_ready cacheTag base en mid s x v last child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ws1 kb1 empty p o (Some result)
C0 Floor Order (path_mapped _ _ _ _ M At) Fc Fr Above Low Gap Ev Cur E Eq C ParentOut Fit Log Resources Roots Prefix Effect Sw Arms Call Body Out Tail BL LT Addr New)
as(More & Packet & a & b & Y & Bundle & Old & Covers).
split;[exact(account_snapshot_frame en last z bs tx (eq_sym End)(account_snapshot_trans en mid last bs tx Snap More))|].
split.
- exact(full_packet_frame last z parent prev Packet (f_equal memaddrs(eq_sym End))
ltac:(intros l;rewrite(f_equal globals End:globals last=globals z);trivial)
ltac:(intros;rewrite(f_equal memory End:memory last=memory z);reflexivity)).
- exists a,b,Y;split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT (eq_sym End) Bundle)|].
split;[exact Old|].
intros q len Part;apply Covers;unfold Qz1f52.packet_allocations,relocated_segment,gas_cell in *.
rewrite(f_equal memory End:memory last=memory z);exact Part.
Qed.
End TrackCache.
End Qz322a.

Module Qz322b.
Import Qz314f.
Import SourceSemantics Parameters.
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
Import Qz21eb Qz2466 Qz2467 Qzdb Qz1 Qz18f8 Qz44f Qz34d Qz150 Qze5 Qz2e3 Qz17 Qz50 Qz3222 Qz3220 Qz322a Qz30f1 Qz3115 Qz5 Qz100d Qz189c.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition returned_storage_site (base en z:S) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
let X:=chain_regions base ((child,rec)::(parent,prev)::rest) in
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_link en rec parent prev (n2w 2) message ->
forall sn mid,lreach Qz34d.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->gas_cell mid rec 8=panSem.Word prev ->
returned_deposit en en mid child message ->
forall ws kb,pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,pinned_bundle cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot en mid bs tx.

Theorem deposit_storage_cases base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped en ->frame_record child ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
returned_storage_site base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
creation_storage_site cacheTag base en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Fc Links Bounds Success result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved ws kb Seed.
destruct(classical_dec(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ exists ws,kb.
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
assert(Err:gas_cell sn child 160<>panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(failed_replay_path sn mid child Ms K C Err Pre)as(e & w & E & W & End).
exact(replay_path_snapshot cacheTag en mid bs pl rows n bo arr tx log buf msg fence first floor ws kb _ M Links Bounds
(ex_intro _ e(ex_intro _ w(conj(eq_trans E Eq)(conj W End)))) Seed). }
assert(Z:gas_cell sn child 160=panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(deposit_frames Qz34d.finish_body en sn mid child message (lreach_reached _ _ _ _ Path)
(proj1 M) K C Msg Z Pre)as(d & done & At & Kid & Name & Frame & Branch).
pose proof(eq_trans Frame Eq)as F.
destruct Branch as[(rv & Body & End)|(err & h & last & Body & Hit & Err & Caught & Handler & End)].
- assert(Ret:returned_deposit en en mid child message).
{ split;[exact Zero|exists d,done,rv;auto 8]. }
exact(Success result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved Ret ws kb Seed).
- exists ws,kb.
exact(caught_deposit_snapshot cacheTag en d done h last mid child err empty bs pl rows n bo arr tx log buf msg fence first floor ws kb _
M Fc (proj1 Chain) Empty Links Bounds F Body Caught Err Handler End Seed).
Qed.
End TrackCache.
End Qz322b.

Module Qz322c.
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
Import Qzd6b Qz1ace Qz1b68 Qz1c53 Qz22b1 Qz2751 Qz292c Qz292d Qz1f55 Qzd62 Qzdb Qz455 Qz18f8 Qz160b Qz13d2 Qz13d6 Qz34d Qzf47 Qz1735 Qz436 Qz1c1 Qz46 Qz1c5 Qze5 Qz1b09 Qz2e3 Qzd8a Qz45b Qz260 Qz4be Qz17 Qz13a3 Qz1c41 Qz1c51 Qzef9 Qz7e Qz12f9 Qz50 Qz2e8d Qz2ea4 Qz2ea6 Qz305f Qz322b Qz3066 Qz307a Qz3083 Qz306c Qz3063 Qz2ea8 Qz3077 Qz3054 Qz3153 Qz307f Qz3081 Qz322a Qz3221 Qz3046 Qz2ea3 Qz30f1 Qz3115 Qz96b Qz5 Qz1d Qz2cd Qz9ec Qz96c Qz1b08 Qz189c Qz4b.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition finish_deposit_sites (start x y:T) bs pl rows n bo arr tx log buf msg fence first:=
forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
frame_record parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
startup_stack y parent prev ->observed_equal x y parent prev ->
forall mid ep en result z,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->
evaluate(Qz455.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
reached frame_iteration(dec_clock x)Qz34d.finish_body en ->state_frame en=state_frame ep ->
mapped en ->evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
clock y<=clock z ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
forall ws kb,witness_cache_after_workspaces start ws ->FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions x ((child,rec)::(parent,prev)::rest)) ->
reached Qz1d.entry_call start Qz34d.finish_body en ->
frame_record child ->caller_table_links en ->creation_journal_names en log ->
(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->
forall message key,gas_cell en message 32=panSem.Word key ->
w2n child+280<=w2n(message+n2w 32)%w ->created_key en bs tx msg fence first key ->
publish_storage cacheTag en child message bs pl rows n bo arr tx log buf msg fence first ws kb
(chain_regions x ((child,rec)::(parent,prev)::rest)).

Theorem finish_storage_of_deposits (start x y:T) bs pl rows n bo arr tx log buf msg fence first floor:
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
creation_journal_names x log ->mapped x ->banked_buffer_head start x ->packet_full_head start x ->
packet_owner x bs tx msg fence first ->receipt_packet_stack x msg ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x ->
w2n(block_key_address bs)+59<=w2n tx ->caller_table_links x ->
creation_journal_bounds bs tx log bo arr floor ->
receipt_order x ->
payment_key_stack bs tx msg fence first x ->
cleanup_exit_sites x y bs pl rows n bo arr tx log buf msg fence first ->
publication_getters start (clock y) ->publication_clears start ->receipt_saved_output x ->receipt_exit_support start x y ->
finish_deposit_sites start x y bs pl rows n bo arr tx log buf msg fence first ->
finish_storage_site cacheTag start x y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Order Keys Sites Get Clear Saved Support Deposit
child rec parent prev rest Chain Fr Gap PrevLow Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Time Out ws0 kb0 Work Key0 Seed.
assert(Before:full_packet x parent prev).
{ destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _).
exact(Packets parent prev (or_introl eq_refl)). }
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
pose proof(Sites child rec parent prev rest Chain Fr Gap St Obs Before)as Ready.
pose proof(proj1(nested_records_above _ _ _ _ _ N parent prev (or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(nested_frame_geometry _ _ _ N))))as BaseChild.
assert(Older:forall p r,List.In(p,r)rest ->frame_record p).
{ intros p r Old;exact(proj2(nested_records_above _ _ _ _ _ N p r (or_intror Old))). }
destruct(pop_epilogue_call start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia) Older Links Geo Mid Call End (fun snap count _ _ N0 Lt=>Ready count N0 ltac:(lia)))as(TargetEn & LinksEn & Move & ChildEn & High & Transfer).
destruct Warm as(ev0 & rec0 & wa & wb & _ & _ & _ & (Ev0 & _) & Rt & _ & Child0).
unfold active_child in Ev0;rewrite A in Ev0;injection Ev0 as <-.
pose proof(Move (message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) Rt)as RtEn.
assert(Resources:pop_resources en parent prev rest bs tx msg fence first).
{ refine(parked_resources x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets. }
assert(RootEn:pop_roots en bs tx msg fence first).
{ exists(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
split;[exact RtEn|split;[left;left;left;auto|split;[left;right;auto|right;auto]]]. }
pose proof Transfer as(_ & (D0 & G0 & W0 & _) & _).
pose proof(full_packet_frame x en parent prev Before D0 G0 W0)as Packet.
pose proof(child_has_parked_bank start x child rec parent prev rest (proj1 Full) Chain)as Bk.
pose proof(proj2(proj1(suspended_bank_exact x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk))))as Room0.
assert(Keep:forall i,i<=232 ->gas_cell en parent i=gas_cell x parent i).
{ intros i I;apply(proj1 High);change(w2n heap_limit)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Fit:parent_push_fits en parent).
{ unfold parent_push_fits,cell_nat in Room0|-*;rewrite !Keep by lia;exact Room0. }
assert(Log:return_log en parent prev).
{ destruct(proj2 Full child rec _ Chain)as(_ & (l & Place & Slot) & _).
refine(log_slots x en parent prev _ (ex_intro _ l(conj Slot Place))).
intros i I;apply Keep;lia. }
pose proof(proj1(epilogue_chain start x en child rec _ Bank Chain (executing_stack_floor _ _ _ Ex) High))as Ce.
destruct(proj1 Ex)as(_ & _ & (empty & Empty) & _).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
assert(Parent:memory x rec=panSem.Word parent /\gas_cell x rec 8=panSem.Word prev).
{ inversion Ch as[|? ? a b k m fs0 Kind0 Link More];subst.
destruct(spill_head _ _ _ _ More)as(tail & E0);injection E0 as <- <- <-;exact(conj(proj1 Link)(proj1(proj2 Link))). }
destruct Parent as(Parent & Previous).
pose proof(proj1(proj1(nested_frame_geometry _ _ _ N)))as Fc.
assert(Finish:finish_or_error(Some result))by(destruct Flow as[(rv & ->)|(exn & ->)];[exact Logic.I|reflexivity]).
assert(GetZ:publication_getters start (clock z)).
{ intros a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 T0.
exact(Get a b key w b0 p0 r0 n0 bo0 arr0 t0 l0 builder m0 f0 f1 V S G R0 L0 K0 Q0 Run0 (N.le_trans _ _ _ Time T0)). }
pose proof(Support child rec parent prev A B Parent Previous Fc mid ep en (Some result) z At Mid Sel Call Route Edge Visit End BodyRun Finish Time (proj1 Ce))as(HitEn & Fields & Restore).
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_ & _ & _ & b & q & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & _ & _ & _ & Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
pose proof Own as(_ & (hp & _ & _ & _ & Ptr & _ & Limit & _) & _).
pose proof(parked_output_state start x en child rec parent prev rest hp Bank Chain (Saved parent rec B Parent) Fr ltac:(lia) Ptr Limit High)as Parked.
pose proof(output_at_entry start x en child rec parent prev rest Bank Chain
(Saved parent rec B Parent)(executing_stack_floor _ _ _ Ex) Fr High)as Output.
assert(EntryKey:payment_saved_key bs tx msg fence first en child rec).
{ intros Tag pm Field.
pose proof(executing_stack_floor _ _ _ Ex)as RecLow.
pose proof(proj1(proj2(proj1(nested_frame_geometry _ _ _ N))))as RecEnd.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(KeepR:forall i,i<=40 ->gas_cell en rec i=gas_cell x rec i).
{ intros i Small;unfold gas_cell;apply(proj1 High);change(w2n heap_limit)with scratchStart.
destruct Fc as(_ & Roof & _);rewrite frame_slot_offset by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec (or_introl eq_refl) Tag pm Field)as(key & Cell & AboveKey & Held).
exists key;split;[|exact(conj AboveKey(created_key_keep x en bs tx msg fence first key Move Held))].
unfold gas_cell;rewrite(proj1 High);[exact Cell|change(w2n heap_limit)with scratchStart;pose proof(proj1 Fc);lia]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->
parked_journal en ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(parked_journal_end x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ _ Links Geo Mid Call End _).
- intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets.
- assert(Mm:mapped mid)by(change(mapped(state_frame mid));now rewrite Mid).
destruct(epilogue_exit mid ep (proj1 Mm) Call)as[Same|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
+ rewrite(f_equal globals (eq_trans End (eq_trans Same Mid)):globals en=globals x)in Name;exact(Ready count Name Pos).
+ destruct(pop_restore_started e last W)as[->|(snap & cnt & _ & Name0 & Lt)].
* assert(Eq0:state_frame en=state_frame x)by(now rewrite End,Fl,Fe,Mid).
rewrite(f_equal globals Eq0:globals en=globals x)in Name;exact(Ready count Name Pos).
* rewrite(f_equal globals (eq_trans Fe Mid):globals e=globals x)in Name0;exact(Ready cnt Name0 ltac:(lia)). }
assert(Paths:pop_publication_sites en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link sn m0 Path Eq0 K Kid Msg Pre Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
pose proof Geo as(BL & LT & BA & AT & _).
refine(accounting_storage cacheTag x en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first result empty ws0 kb0
Chain Floor Order (owned_pop_headers x en parent prev Before W0) BL ltac:(lia) Addr LinksEn Seed Me Ce WordEn Fr PrevLow
Room Flow BodyRun Out Fc ltac:(lia) Parked Fields Fit Log Packet Resources RootEn (ChildEn Fc Child0)
(deposit_entry_packets x en root stack child rec parent prev rest bs tx msg fence first N
ltac:(destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets) High Transfer)
Restore Output
(publication_sites_account start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Ms Base Low HitEn Cursor RtEn GetZ Clear Addr
(creation_journal_reached frame_iteration (dec_clock x) _ en log (proj1 M) ltac:(split;reflexivity) Visit Jx)
Me Fc LinksEn Geo (ChildEn Fc Child0) (proj1 Resources) EntryKey Paths)
(deposit_storage_cases cacheTag x en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Me Fc LinksEn Geo _)).
intros rv message empty0 Flow0 Run0 Chain0 Empty0 Link sn done Path Eq K Ch0 Msg0 Pre Saved0 Ret ws1 kb1 Unused.
destruct(EntryKey (proj1(proj2(proj2 Link))) message (proj2(proj2(proj2 Link))))as(key & Slot & AboveKey & Held).
exact(returned_deposit_bundle cacheTag en done child message bs pl rows n bo arr tx log buf msg fence first ws0 kb0 _
BL ltac:(lia) Me (proj1 Chain0) Fc LinksEn Ret Seed
(Deposit child rec parent prev rest Chain Fr Gap PrevLow Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Time Out ws0 kb0 Work Key0 Seed HitEn Fc LinksEn
(creation_journal_reached frame_iteration (dec_clock x) _ en log (proj1 M) ltac:(split;reflexivity) Visit Jx)
Cursor message key Slot AboveKey Held)).
Qed.
End TrackCache.
End Qz322c.

Module Qz322d.
Import Qz1a81 Qz3080.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206f Qz18f8 Qz437 Qz250 Qz1c5 Qz1c6 Qz22 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz60f Qz10 Qz7e Qz50 Qz2ffa Qz30e8 Qz2e8e Qz305f Qz3063 Qz3081 Qz3221 Qz322c Qz3116 Qz3218 Qz30f2 Qz2ec4 Qz1a3 Qz5 Qz1d Qzc Qz9ec.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition pinned_storage_actions (start head:T) (lower:N) (bs pl rows n bo arr tx log buf msg fence first:word 64) (Live:T->Prop):=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->state_frame y<>state_frame x ->
cleanup_step(dec_clock x)y j ->storage_chains bs pl rows n bo arr tx log buf msg fence first y /\cache_motion x y /\
pop_preserves_pins x y bs pl rows n bo arr tx log buf msg fence first.

Theorem storage_from_deposits input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor (Live:T->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1d.entry_call start(cut+1) ->
saved_pair_words Qz1d.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1d.entry_call start driver head ->cut<=high ->
creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->
(forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
high+1<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
Live x ->live_history Live head x ->Live y ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x ->
state_frame y<>state_frame x ->cleanup_step(dec_clock x)y j ->
(forall cacheTag,finish_deposit_sites cacheTag start x y bs pl rows n bo arr tx log buf msg fence first)) ->
pinned_storage_actions start head (high+1) bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start Layout U P Res H High Geo Addr Deposit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
intros x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step.
assert(Low:cut+1<=clock y)by lia.
pose proof Head as((Bx & Keys) & _ & _ & Journal).
destruct(Journal Pre Lx x eq_refl)as(_ & Sponge & BL & LT & Warm & Links0 & Links & Names).
refine(pop_storage_body input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first floor x y j
D Layout U P Res H Pre On Run Ony Low Bx Step Inv Links Geo _).
pose proof Inv as(Full & Floor & Own & Order & _).
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved & _ & Callbacks).
pose proof(timed_support input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
pose proof(reached_trans _ _ _ _ _ _ H(buffer_prefix_reached head x Pre))as HitX.
intro cacheTag.
refine(finish_storage_of_deposits cacheTag start x y bs pl rows n bo arr tx log buf msg fence first floor
M Base Sponge Names (path_mapped _ _ _ _ M HitX) Bx Full Own Floor Warm Addr Links Geo Order Keys _
(getters_from_start input ctxt s0 k (cut+1) (clock y) D U P Low)
(clears_from_start input ctxt s0 k D) Saved Support (Deposit x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step cacheTag)).
intros child rec parent prev rest Chain Fr Gap St Obs Before count Name Pos.
destruct(pop_storage_seed input ctxt s0 k x child rec _ bs pl rows n bo arr tx log buf msg fence first
D HitX Chain ltac:(lia) Inv)as(ws & kb & _ & _ & _ & item & address & L & _ & _ & _ & _ & Rows & Sep).
refine(rows_parked x _ bs pl rows n bo arr tx log buf address msg fence first (w2n tx) L Rows _).
intros r I b len c size (p & q & J & Seg) Part.
apply(Sep r I b len c size);[left;exists p,q;split;[now right|now left]|exact Part].
Qed.
End Qz322d.

Module Qz322e.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz46b Qz9e2 Qz46c Qz2a0.
Import Qzcea Qzce9 Qz9be Qz9bc Qz5d6 Qz9bf Qz99b Qzc97.
Local Opaque functions keeps_key Qz2f5.entry_ok after_fork_routine forallb.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd18 Qz9ed Qz436.
Local Definition deposit_body(p:prog 64):bool:=match p with
|DecCall k _ f _ (Seq (panLang.Call _ name _) (DecCall eq _ cmp _ _))=>bool_decide(k=strlit "h" /\f=strlit "alloc" /\name=strlit "keccak256" /\eq=strlit "eq" /\cmp=strlit "memeq")
|_=>false end.
Definition before_deposit:=outside_names(map strlit ["create_finish";"depth0_prepare";"execute_block";"finish_child";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_frames";"set_code";"set_delegation"]).
Example deposit_after_init_checked:
forallb(cut_entry tail_marker deposit_body before_deposit)(functions guestAst)=true /\
before_cut tail_marker deposit_body before_deposit Qz1d.entry_call=true /\
before_cut tail_marker deposit_body before_deposit(function_body guestFn_set_code)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_deposit_region_order input ctxt s0 k root sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
before_cut tail_marker deposit_body before_deposit root=false ->
reached Qz1d.entry_call start root sys ->
reached root sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)nibble_key=Some(ValWord ptr) /\w2n ptr+64<=w2n bs /\w2n sponge_frontier<=w2n bs.
Proof.
intros D start Bad Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct deposit_after_init_checked as(Closed & Safe & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Visit)as(hp & H & Hi & owner & tab & B' & Slot & Floor & _);rewrite B in B';injection B' as <-.
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|exact(conj Fit Floor)]].
Qed.



Theorem initialized_set_code_nibble_order input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_set_code)sys ->
reached (function_body guestFn_set_code)sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)nibble_key=Some(ValWord ptr) /\w2n ptr+64<=w2n bs /\w2n sponge_frontier<=w2n bs.
Proof.
intros D start;exact(initialized_deposit_region_order input ctxt s0 k _ sys p u D (proj2(proj2 deposit_after_init_checked))).
Qed.
End Qz322e.

Module Qz322f.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e66 Qzd59 Qz3 Qz2f5 Qz46b Qz99a Qzced Qz99b Qz9e5 Qz19d Qz1db0 Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz6b7.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1e65 Qz322e.
Theorem publication_storage_key input ctxt s0 k en p u bs tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_set_code) en ->reached (function_body guestFn_set_code) en p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->
w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\w2n(block_key_address bs)+64<=w2n log.
Proof.
intros D start Root Local Bs Ts Journal Pos;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct deposit_after_init_checked as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad Root)as(q & st & Q & At & Path).
pose proof(reached_selected tail_marker _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Path Local)as Full.
destruct(tail_transaction_floor input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(j & Lo & Hi & J).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(path_code _ _ C _ _ At)as Cs.
destruct journal_globals_fixed as((JStable & JK) & _).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ Cs JStable Full)),J in Journal;injection Journal as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full)),BG in Bs;injection Bs as <-.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End Qz322f.

Module Qz3230.
Import Qz315d Qz31d6 Qz314f Qz256c.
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
Import Qz22b1 Qz2578 Qz256a Qz20fd Qz242d Qz2608 Qz2157 Qzd62 Qz3 Qz1eb6 Qz1 Qz18f8 Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz3060 Qz3059 Qz3115 Qzd6c Qz5 Qz67b Qz1181 Qz1d Qz9ec Qz189c.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma publication_commit_bundle (boot u last:S) bs pl rows n bo arr tx log buf msg fence first ca v ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped boot ->reached Qz1d.entry_call boot(function_body guestFn_modify_state_commit)u ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links u ->creation_journal_names u log ->
FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
has_word u(strlit "addr")ca ->created_key u bs tx msg fence first ca ->
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) ->
publication_effect bs tx msg fence first u last ->
pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz314f.account_snapshot u last bs tx.
Proof.
intros builder Map Path Order High After R Links (Ju & Cap) Buf A Created Body (_ & _ & Move & _) Bu.
pose proof(receipt_lookup_indexes u bs pl rows n bo arr tx log builder msg fence first R Links ltac:(lia))as Ix.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Links bs tx Bs Ts)as(F & Fields & _).
assert(New:indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first)
by(exact(conj R(conj(proj2(proj2 Ix))(conj F Fields)))).
assert(Ku:readable_key bs tx msg fence first u ca)by(now right).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Bu as(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).

assert(Gap:journal_cache_gap log inner item).
{ intros b0 len c0 size [(-> & ->)|(q0 & In0 & Seg)] Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
destruct(cache_slot_below_block u ws bs item(proj1 Cache)Placed)as(Base & Span).
destruct(commit_layout_snapshot bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) boot u last v ca inner ws item kb
Map Path Base Span Gap Order High After New Buf Rows Cache A (readable_reserved _ _ _ _ _ _ _ Ku) Body)as(Snap & Rend & Cend).
split;[split;[exact(Move sel RT)|]|exact Snap].
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(cache_placed_slab u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(ReadTx:separated_account_commit_key tx ca \/created_key u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
destruct New as(Rm & Idx & Floors & All).
destruct(transfer_early_commit u last bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Map Path) Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)
as(_ & _ & _ & _ & _ & _ & Early).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
End TrackCache.
End Qz3230.

Module Qz3231.
Import Qz3178 Qz18a1 Qzf0b Qz889 Qz4b.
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
Import Qzd6b Qz22ef Qzd62 Qzdb Qz3 Qz1 Qz1a85 Qz46 Qzd57 Qz17 Qz2ff Qz7e Qz3150 Qz3159 Qz314f Qz1e7c Qzddf Qzdea Qzd6c Qz5 Qz67b Qz1d Qz9ec Qz6b0 Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem code_journal_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
gas_cell s tx 48=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M R Before After J Cap Slot T K V Run.
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & MF & FH & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(returning_jset_writer_frame (function_body guestFn_jset) s s t hp log tab key value ret M H Lim Fit J Cap T K V
(reached_root _ _) Run)as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:runtime_tables_owning en bs tx msg fence first owns).
{ refine(reserved_tables_across_journal s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be
(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:gas_cell en tx 48=Word tab).
{ unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
refine(account_snapshot_trans s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log journal_bytes R H De Be Own Before After (fun a E Gap=>Jf a (or_introl E) ltac:(lia))) _).
refine(account_snapshot_frame en fin t bs tx Ft _).
refine(tx_mutation_snapshot en fin bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 48 32 32 8) tab rv Pen ltac:(cbn;auto 10) Se (path_mapped _ _ _ _ M AtE) Te _).
left;exists key,value;auto.
Qed.

Import Qz315d Qz31d6 Qz314f Qz256c.
Import SourceSemantics SourceAllocation Parameters.
Import HostMemory.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz66d Qz256a Qz2502 Qz250a Qz20fd Qz1a5b Qz2157 Qzd62 Qzdb Qz3 Qz1 Qz18f8 Qzd57 Qz17 Qz2ff Qz7e Qz3065 Qz3059 Qz3115 Qzd6c Qz1642 Qzf0b Qz5 Qz67b Qz1d Qz6b0 Qz189c.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.

Lemma publication_code_bundle (start origin s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first tab key value ret ws kb X:
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_jset)s ->
runtime_message_tables origin bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->hash_reservations origin s bs tx msg fence first key ->
(forall a,query_words key 32 a ->contained_word key 32 a) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->
gas_cell s tx 48=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
publication_effect bs tx msg fence first s t /\pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X /\Qz314f.account_snapshot s t bs tx.
Proof.
intros builder M At Orig Links Hash Q Before After Names Slot T K V Run
(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).
pose proof(publication_code_effect origin s t bs pl rows n bo arr tx log builder msg fence first tab key value ret
(path_mapped _ _ _ _ M At) Orig Links Hash Q Before After Names Slot T K V Run)as E.
split;[exact E|].
split;[split;[exact(proj1(proj2(proj2 E)) X RT)|]|].
2:{ pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
exact(code_journal_snapshot s t bs pl rows n bo arr tx log builder msg fence first tab key value ret
(path_mapped _ _ _ _ M At) R Before After (proj1 Names) (proj2 Names) Slot T K V Run). }
assert(Gap:journal_cache_gap log inner item).
{ intros b0 len c0 size [(-> & ->)|(q0 & In0 & Seg)] Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
destruct(cache_slot_below_block s ws bs item(proj1 Cache)Placed)as(Base & Span).

pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key /\len=32)).
assert(Rs:runtime_tables_owning s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & Tx & _).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
destruct(bound_row_nth _ _ _ 5%nat (Build_record_table 48 32 32 8) Tx eq_refl)as(q & _ & (Dom & _) & _).
pose proof(Fields (Build_record_table 48 32 32 8) tab ltac:(cbn;auto 10) Slot)as Bound.
destruct(query_jset_cache_rows start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) inner ws item kb
M Before ltac:(lia) After T K V ltac:(cbn;tauto) (conj Dom Slot) Rows Base Span Cache Gap At Run ltac:(lia))as(Rend & Cend & Keep).
{ intros hp r H A Tr;right.
pose proof(hash_undo_key s bs tx msg fence first owns tab hp r key Rs (or_intror(conj eq_refl eq_refl)) Q Slot H A Tr)as K0.
exact(proj2(resident_tx_key_at s tab key hp r (resident_from_undo s tab key K0) H A (proj1 Tr))). }
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a Low High;apply(Keep (n2w 88)(w2n bs+80-88) a).
- left;left;right;right;right;right;right;split;reflexivity.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- lia.
Qed.
End TrackCache.
End Qz3231.

Module Qz3232.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.

Import Qz3 Qz2f5 Qz46b Qz99a Qzea5 Qz322e Qz99b Qz891 Qz9e3 Qz19d Qz7e Qz1a3 Qz890 Qz5 Qz1d Qzaea.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Theorem deposit_nibble_origin input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_set_code) sys ->
reached (function_body guestFn_set_code) sys p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start Root Later.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct deposit_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _
(path_code _ _ C _ _ Visit) Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Visit).
Qed.
End Qz3232.

Module Qz3233.
Import Qz315d Qz31d6 Qz314f Qz256c.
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
Import Qz22b1 Qzd62 Qz3 Qz1 Qz436 Qz22 Qzd57 Qz17 Qz60f Qz7e Qz12f9 Qz3156 Qz3060 Qz3063 Qz3232 Qz3059 Qz3115 Qz1a3 Qzd6c Qz5 Qz1d Qz9ec Qz189c.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.

Lemma publication_getter_bundle input ctxt s0 k lower sys en t target rv bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let root:=function_body guestFn_set_code in
reached Qz1d.entry_call start root sys ->reached root sys(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+59<=w2n tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces start ws ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links en ->has_word en(strlit "addr")target ->created_key en bs tx msg fence first target ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
publication_effect bs tx msg fence first en t /\pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X /\Qz314f.account_snapshot en t bs tx.
Proof.
intros D start builder root Sys Hit U P Floor Gap BL LT Work R Links Key New Run Time Seed.
pose proof(getters_from_start input ctxt s0 k lower lower D U P (N.le_refl _) en t target rv bs pl rows n bo arr tx log builder msg fence first
(Qz1a3.reached_trans _ _ _ _ _ _ Sys Hit) Floor Gap R Links Key (or_intror New) Run Time)as E.
split;[exact E|].
destruct Seed as(Rx & item & address & L & Place & Gaps & Loc & High & Rows & Saved).

pose proof(receipt_lookup_indexes en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
destruct(root_getter_rows_placed input ctxt s0 k lower root sys en t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) L target rv ws item kb
D (fun p u=>deposit_nibble_origin input ctxt s0 k sys p u D Sys) Map Sys Hit U P
(conj Place Rows) BL LT Floor Work (or_intror(created_key_reads en bs tx msg fence first target New (proj2(proj2 Ix)))) Key Run Time)as(Post & Next).
split;[split;[exact(proj1(proj2(proj2 E)) X Rx)|]|].
2:{ exact(get_account_snapshot_mode input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ Sys Hit) U P Run Time Floor R target
(or_intror(created_key_reads en bs tx msg fence first target New (proj2(proj2 Ix)))) Key). }
exists item,address,L;exact(conj Post(conj Gaps(conj Loc(conj High(conj Next Saved))))).
Qed.
End TrackCache.
End Qz3233.

Module Qz3234.
Import Qz3152 Qz314f.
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
Import Qzd6b Qz66d Qz1cc4 Qz21e4 Qz2513 Qz2502 Qz2957 Qz1f40 Qz20fd Qz1a6b Qz2640 Qz244b Qzd62 Qz3 Qz1 Qz1853 Qz16f4 Qzd57 Qz400 Qz1ccc Qz11fa Qz17 Qz2ff Qz14f4 Qz7e Qz50 Qz1a73 Qz3115 Qz1ee4 Qz1915 Qzd6c Qz5 Qz67b Qz1e86 Qz162 Qz189c Qz4b.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.

Lemma cache_heap_window {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:
w2n ws<=w2n bs ->cache_placed x ws bs ->cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at x hp ->heap_ptr_at y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
cache_placed y ws bs /\cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros LowWs P C H Ptr Al Bounds Keys D B Keep.
pose proof C as((h & H0 & _ & _ & Low & Ready) & Apart & KeyBuf & top & old & fresh & warm & Layout & Sep).
pose proof Layout as(Ht & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H,H0,Ht;rewrite H in H0,Ht;injection H0 as <-;injection Ht as <-.
split.
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first C P);intros;apply Keep;lia.
- split.
+ exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame x y hp stop ws item Ready (proj1 Bounds) (Keys (strlit "ws") ltac:(discriminate)) D B _).
intros base len a R W;apply Keep.
{ unfold contained_word in W;destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Earlier & Tree).
pose proof(instance_segment_after_header x hp item Tree base len Seg);lia. }
pose proof(cache_regions_fit x hp ws item Low Ready base len R);unfold contained_word in W;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(runtime_lookup_layout_frame x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds (Keys (strlit "bs") ltac:(discriminate)) (Keys (strlit "ts") ltac:(discriminate)) D B _).
intros a Cell;apply Keep;[pose proof(lookup_layout_above_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell);lia|].
exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.

Lemma publication_hash_bundle (s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ws0 kb X ptr len key st pad frontier ret:
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:state 64 HostMemory.HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
w2n frontier<=w2n ws0 ->w2n ws0<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws0 kb X ->
mapped s ->Tables s ->caller_table_links s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
account_snapshot s en bs tx /\
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws0 kb X /\
reached(function_body guestFn_set_code)s set_code_updates en /\
mapped en /\Tables en /\caller_table_links en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")len /\
has_word en(strlit "code")ptr /\has_word en(strlit "addr")key /\
(forall a,query_words hp 32 a ->contained_word hp 32 a) /\
hash_reservations s en bs tx msg fence first hp /\call_records s en tx msg /\replay_extension s en bs tx msg /\
epilogue_protected s en /\setter_words s en bs tx msg fence first /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros builder Tables Low0 Ws BL LT Seed M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp & os & fs & ws & H & Al & Cap & BT & TF & FM & MF & FH & _).
destruct(hash_before_updates s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en & fin & Visit & Hash & Narg & Loc & Top & Span & Gl & D & B & W & Updates & End).
set(next:=heap_next hp(n2w 32))in *.
assert(Align:aligned 3 next)by exact(aligned_heap_next _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(runtime_message_band s en bs pl rows n bo arr tx log builder msg fence first hp next
R H Top Align ltac:(lia) Bs Ts D B Above)as Re.
pose proof(payment_links_window s en bs tx msg fence first hp next
(message_table_regions bs pl rows n bo arr tx log builder fence first) hp 0 (w2n bs)
R H Top ltac:(lia) ltac:(left;lia) (or_intror eq_refl) Bs Ts D B (N.le_refl _)
(or_intror(message_prefix_region bs pl rows n bo arr tx log builder fence first))
(fun a L U _=>Above a L U) Links)as Le.
destruct(hash_resources s en bs pl rows n bo arr tx log builder msg fence first hp next
R Re H Top Align Span Gl D B Above)as(P & C & Ext).
exists en,fin,hp;split.
{ refine(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws0 kb X s en hp Seed H D B _).
intros a A U;apply W;[lia|now left]. }
split.
{ destruct Seed as(Rx & item & address & L & (Placed & Prefix) & Gaps & Loc0 & High & Rows & Saved).
split;[exact(runtime_subset en bs tx msg fence first X _ (P X Rx)(fun b k I=>or_introl I))|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc0(conj High(conj _ Saved))))).
- refine(cache_heap_window s en ws0 item kb bs pl rows n bo arr tx log builder msg fence first hp next
Ws Placed Prefix H Top Align ltac:(lia) _ D B _).
+ intros k Ne;rewrite Gl,FLOOKUP_UPDATE;destruct (decide _);congruence.
+ intros a A U;apply W;[lia|now left].
- exact(hash_rows s en bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) hp next L
BL LT H Align ltac:(lia) Gl D B Above Rows). }
refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(conj (setter_words_heap s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold has_word;rewrite Loc by discriminate;exact Code.
- unfold has_word;rewrite Loc by discriminate;exact Addr.
- intros x(j & Jj & ->);unfold contained_word.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
rewrite(query_cell_address hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+ intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+ split;[exact D|intros low(p & Ptr & Bound)].
exists next;split;[exact Top|rewrite(heap_fold s hp p H Ptr)in Bound;lia].
Qed.
End TrackCache.
End Qz3234.

Module Qz3235.
Import Qz3152 Qz314f.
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
Import Qzd6b Qz18a0 Qz66d Qz21e4 Qz2503 Qz1a59 Qz1a6b Qz244a Qz2515 Qz244b Qzd62 Qzdb Qz3 Qz1 Qz16f4 Qzd57 Qz400 Qz17 Qz2ff Qz7e Qz9ff Qz50 Qz3140 Qz1a74 Qz3234 Qz3153 Qz3059 Qz3115 Qz18bb Qz1a3 Qzd6c Qz5 Qz67b Qz1e86 Qzde9 Qz189c.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem publication_updates_bundle bs tx msg fence first pl rows n bo arr log buf ws kb X (s t:state 64 HostMemory.HostMemory)ptr len key st pad frontier ret lower:
let builder:=BuilderKeyBuffer buf in
let Hold:=fun u:state 64 HostMemory.HostMemory=>pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X in
w2n frontier<=w2n ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->Hold s ->
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(function_body guestFn_jset)x ->
mapped x ->publication_progress bs tx msg fence first s x hash ->(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Hold x ->publication_effect bs tx msg fence first x y /\Hold y /\account_snapshot x y bs tx) ->
(forall b x y v hash,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->publication_progress bs tx msg fence first s x hash ->has_word x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Hold x ->publication_effect bs tx msg fence first x y /\Hold y /\account_snapshot x y bs tx) ->
Hold t /\account_snapshot s t bs tx.
Proof.
intros builder Hold Floor Ws BL LT Seed M R Links Code Len Addr Scratch Low Run Time Publish Account.
destruct(publication_hash_bundle cacheTag s t bs pl rows n bo arr tx log buf msg fence first ws kb X ptr len key st pad frontier ret
Floor Ws BL LT Seed M R Links Code Len Addr Scratch Low Run)
as(en & fin & hp & Snap & Held & Visit & Me & Ge & Le & Hash & Narg & Ptr & Key & Words & Own & C & Ext & High & Preserved & Updates & Back).
assert(Initial:publication_progress bs tx msg fence first s en hp).
{ split;[|exact Own].
refine(conj Le(conj(setter_full s en High)(conj _(conj Preserved C)))).
intros owns T;exact(runtime_table_restriction en bs tx msg fence first _ owns (fun b len I=>or_introl I)(Own owns T)). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);exact T. }
assert(AfterCall:forall b x y v,reached set_code_updates en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x /\mapped x /\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose (I:=fun x=>publication_progress bs tx msg fence first s x hp /\Hold x /\account_snapshot s x bs tx).
assert(Current:forall x,I x ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ intros x (((_ & _ & P & _) & _) & _);exact(P (message_table_regions bs pl rows n bo arr tx log builder fence first) R). }
assert(Move:forall x y,mapped y ->state_frame y=state_frame x ->I x ->I y).
{ intros x y My E (Px & Hx & Sx);split;[|split;[exact(pinned_frame cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT E Hx)|exact(account_snapshot_frame s x y bs tx E Sx)]];pose proof Px as((L & _) & _).
apply(publication_next bs tx msg fence first s x y hp Px).
refine(conj(caller_table_links_frame x y E L)(conj(setter_full x y(epilogue_frame x y E))
(conj(preserve_reservations_frame x y _ _ _ _ _ E)(conj _
(call_records_frame x y _ _ E))))).
intros owns Rt b size O Lb a W;exact(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)E). }
assert(Pfin:I fin).
{ refine(setter_updates en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates (conj Initial(conj Held Snap))).
- intros x Px;destruct(Current x Px)as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px.
pose proof(Current x Px)as Rx.
destruct Px as(Px & Hx & Sx);split;[|split;[exact(bundle_heap_frame cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X p top BL LT Frame Keys Hx)|
exact(account_snapshot_trans s x y bs tx Sx
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y p Hx
(table_heap_before _ _ _ _ Frame)(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)
(fun a _=>table_older_words _ _ _ _ Frame a))) ]].
apply(publication_next bs tx msg fence first s x y hp Px).
destruct(install_resources x y bs pl rows n bo arr tx log builder msg fence first p top Frame Rx)as(P & Rec & Rep).
refine(conj(payment_runtime_frame x y bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
p top Rx Frame(proj1(proj1 Px)))(conj _(conj P(conj _ Rec)))).
+ apply setter_full.
destruct Frame as[H T Al Span _ _ D _ _].
split;[exact Keep|split].
* intros k J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
* split;[exact D|intros low(q & Q & Bound)].
exists top;split;[exact T|rewrite(heap_fold x p q H Q)in Bound;lia].
+ apply(setter_words_heap x y bs tx msg fence first p (table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot (Px & Hx & Sx) Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
destruct(Publish x y v tab desc hp Site Mx Px Words T K V Slot Body Ty Hx)as(E & Hy & Sy);exact(conj(publication_next bs tx msg fence first s x y hp Px E)(conj Hy(account_snapshot_trans s x y bs tx Sx Sy))).
- intros b x y v Which Hit Inh (Px & Hx & Sx) Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
destruct(Account b x y v hp Which Site Mx Px (Inh key Key) Body Ty Hx)as(E & Hy & Sy);exact(conj(publication_next bs tx msg fence first s x y hp Px E)(conj Hy(account_snapshot_trans s x y bs tx Sx Sy))). }
exact(proj2(Move fin t (mapped_preserved _ _ _ _ Run M) Back Pfin)).
Qed.
End TrackCache.
End Qz3235.

Module Qz3236.
Import Qz305f.
Import Qz305a Qz1a59.
Import Qz3063 Qz22b1 Qz1ebf Qz9ec.
Import Qz3065 Qz18f8 Qz2ff.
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
Import Qzd6b Qz66d Qzdb Qz3 Qz1 Qz34d Qz436 Qz46 Qze5 Qzd8a Qz17 Qz7e Qz9ff Qz1e8e Qz3067 Qz3059 Qz1b90 Qz1a3 Qzd6c Qz5 Qz67b Qz1d Qzde9 Qz189c Qz4b.
Import Qz322f Qz3230 Qz3231 Qz3233 Qz3235 Qz3153 Qz3115 Qz2157 Qzd62 Qz12f9 Qz60f Qzd57 Qz1502 Qzdfe.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table guestAst.
Local Abbreviation root:=(function_body guestFn_set_code).


Lemma publication_storage input ctxt s0 k lower (en z:state 64 HostMemory.HostMemory) result child message bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start Qz34d.finish_body en ->
evaluate(Qz34d.finish_body,en)=(result,z) ->lower<=clock z ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->creation_journal_names en log ->
(exists key,gas_cell en message 32=panSem.Word key /\
w2n child+280<=w2n(message+n2w 32)%w /\created_key en bs tx msg fence first key) ->
publish_storage cacheTag en child message bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start M Base U P Reach End Cut Before After Work Names (addr & Target & Above & Held)
x y rv hp len key At Frame Mx A Eq Zero Code Len Addr Cell Msg Small Range Pass Links Run Seed.
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite End,Run in Time;cbn[snd]in Time.
pose proof Seed as(_ & item & address & L & (Placed & Cache) & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & Rx & _) & _) & _).
destruct(cache_slot_below_block x ws bs item(proj1 Cache)Placed)as(Wbase & Span).
assert(Ident:key=addr)by(rewrite (Msg Above),Target in Cell;congruence).
subst addr.
set(builder:=BuilderKeyBuffer buf).
pose proof(created_key_keep en x bs tx msg fence first key Pass Held)as Made.
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M Reach).
pose proof(reached_trans _ _ _ _ _ _ Reach At)as Root.
pose proof Rx as(_ & _ & _ & _ & _ & _ & _ & BL & _ & _ & _ & _ & Bs & Ts & _).
assert(Jx:creation_journal_names x log)by exact(creation_journal_reached Qz34d.finish_body en _ x log (proj1 Me) ltac:(split;reflexivity) At Names).
pose proof(proj2(publication_storage_key input ctxt s0 k x root x bs tx log D Root (reached_root _ _) Bs Ts (proj1 Jx) BL))as Gap.
assert(Low:w2n sponge_frontier<=w2n bs)by(pose proof(proj1 Work);lia).
exists ws,kb.
refine(publication_updates_bundle cacheTag bs tx msg fence first pl rows n bo arr log buf ws kb X x y hp len key _ _ _ rv lower
(proj1 Work) ltac:(lia) Before After Seed Mx Rx Links Code Len Addr (reached_set_code_workspace start x M Base Root) Low Run ltac:(lia) _ _).
- intros u v w tab desc hash Hit Mu ((Lu & _) & Hash) Q T K V Slot Body _ Hu.
refine(publication_code_bundle cacheTag start x u v bs pl rows n bo arr tx log buf msg fence first tab hash desc w ws kb X
M (reached_trans _ _ _ _ _ _ Root Hit) Rx Lu Hash Q Before After _ Slot T K V Body Hu).
exact(creation_journal_reached Qz34d.finish_body en _ u log (proj1 Me) ltac:(split;reflexivity)
(reached_trans _ _ _ _ _ _ At Hit) Names).
- intros b u v w hash Which Hit Mu ((Lu & _ & Pu & _) & _) Name Body TimeV Hu.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(Pu base Rx)as Ru.
pose proof(created_key_keep x u bs tx msg fence first key Pu Made)as Ku.
destruct Which as[->| ->].
+ exact(publication_getter_bundle cacheTag input ctxt s0 k lower x u v key w bs pl rows n bo arr tx log buf msg fence first ws kb X
D Root Hit U P Low ltac:(lia) Before After Work Ru Lu Name Ku Body TimeV Hu).
+ assert(Ju:creation_journal_names u log)by exact(creation_journal_reached Qz34d.finish_body en _ u log (proj1 Me) ltac:(split;reflexivity)
(reached_trans _ _ _ _ _ _ At Hit) Names).
pose proof Ru as(h & _ & _ & _ & _ & _ & Lim & BLu & TL & MF & Ff & Fh & Bu & Tu & _).
pose proof(proj1(publication_storage_key input ctxt s0 k x _ u bs tx log D Root Hit Bu Tu (proj1 Ju) BLu))as Buf.
assert(Order:storage_key_order bs tx)by(split;[apply block_key_above_record;lia|lia]).
assert(E:publication_effect bs tx msg fence first u v).
{ pose proof(clears_from_start input ctxt s0 k D)as Clear.
refine(publication_commit bs tx msg fence first u v key w pl rows n bo arr log builder Mu (Pu base Rx) Lu Name Body _ _).
+ intros i j r tab value Site Mi (Li & _ & Pi & _) Slot T K V Ev.
refine(publication_row_effect i j false bs pl rows n bo arr tx log builder msg fence first tab key value r
Mi (Pi base(Pu base Rx)) Li _ Before ltac:(lia) _ Slot T K V Ev).
* right.
exact(created_key_keep u i bs tx msg fence first key Pi(created_key_keep x u bs tx msg fence first key Pu Made)).
* exact(creation_journal_reached Qz34d.finish_body en _ i log (proj1 Me) ltac:(split;reflexivity)
(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Hit Site)) Names).
+ intros i j r Site Mi Step Ev.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Hit Site))as Path.
destruct Step as(Li & _ & Pi & _).
refine(Clear i j bs pl rows n bo arr tx log builder msg fence first r
(reached_trans _ _ _ _ _ _ Reach Path) Mi (Pi base(Pu base Rx)) Li _ Before ltac:(lia) Ev).
exact(creation_journal_reached Qz34d.finish_body en _ i log (proj1 Me) ltac:(split;reflexivity) Path Names). }

exact(conj E(publication_commit_bundle cacheTag start u v bs pl rows n bo arr tx log buf msg fence first key w ws kb X
M (reached_trans _ _ _ _ _ _ Root Hit) Order Gap After Ru Lu Ju Buf Name Ku Body E Hu)).
Qed.
End TrackCache.
End Qz3236.

Module Qz3237.
Import Qz1a81.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206f Qz18f8 Qz437 Qz250 Qz1c5 Qz1c6 Qz22 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz60f Qz10 Qz7e Qz50 Qz2ffa Qz30e8 Qz2e8e Qz305f Qz3063 Qz3081 Qz3221 Qz322c Qz3116 Qz3218 Qz30f2 Qz2ec4 Qz1a3 Qz5 Qz1d Qzc Qz9ec.
Import Qz322d Qz3236.
Import Qz313f Qz313e Qz9fd Qz313d Qz1cba Qz21b1.
Open Scope N_scope.

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem storage_from_cleanup_pins input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor (Live:T->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1d.entry_call start(cut+1) ->
saved_pair_words Qz1d.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1d.entry_call start driver head ->cut<=high ->
creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->
pinned_storage_actions start head (high+1) bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start Layout U P Res H High Geo Addr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
refine(storage_from_deposits input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Res H High Geo Addr _).
intros x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step cacheTag
child rec parent prev rest Chain Fr Gap PrevLow Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Ty Out ws kb Work Key0 Seed Hit Fc Links Names Sp message key Cell Bound Made.
destruct Geo as(BL & Bo & Arr & Tx & _).
exact(publication_storage cacheTag input ctxt s0 k (cut+1) en z (Some result) child message bs pl rows n bo arr tx log buf msg fence first ws kb _
D M Base U P Hit BodyRun ltac:(lia) BL ltac:(lia) Work Names (ex_intro _ key(conj Cell(conj Bound Made)))).
Qed.

Theorem storage_from_cleanup input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor (Live:T->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1d.entry_call start(cut+1) ->
saved_pair_words Qz1d.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1d.entry_call start driver head ->cut<=high ->
creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->
storage_actions start head (high+1) bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start Layout U P Res H High Geo Addr x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step.
destruct(storage_from_cleanup_pins input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Res H High Geo Addr x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step)as(Store & Motion & _).
exact(conj Store Motion).
Qed.
End Qz3237.

Module Qz3238.
Import Qz3112 Qz3171.
Import Qz3176.
Import Qz3134.
Import Qz1a81.
Import Qz2640.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz1f46 Qz2094 Qz2095 Qz1f55 Qzd62 Qzf0a Qz454 Qz455 Qz1 Qz18f8 Qz44c Qz436 Qz1bf Qz1c5 Qz1c6 Qzd8a Qz190c Qzf Qz17 Qz2a3 Qz2c4 Qz60f Qz1911 Qz1fed Qz1ecd Qz1b2a Qz3113 Qz7e Qz51 Qz3041 Qz30e6 Qz30e4 Qz3024 Qz2e8f Qz30e0 Qz30e8 Qz2e8d Qz2e8e Qz2e97 Qz3021 Qz30c3 Qz316a Qz3170 Qz316f Qz3031 Qz3033 Qz2d9a Qz18a4 Qz1e18 Qz463 Qzf0b Qz5 Qzd2f Qz1d Qz2cd Qz9ec Qz189c.
Import Qz3218 Qz3001 Qz31ef.
Import Qz206f Qz3237.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition payment_seed (start:state 64 HostMemory.HostMemory) lower:=
setter_tables_from start lower /\completed_authorizations start lower /\
timed_transfer_sites start lower /\
payment_startup start lower /\
payment_light_sites start (lower+1) /\ launch_storage_ready start (lower+1) /\
rollback_heads_from start(lower+1) /\ clean_residuals start lower.

Definition payment_seeds (start:state 64 HostMemory.HostMemory) lower:=
forall high,lower<=high ->payment_seed start high.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition payment_storage_writers(start s:state 64 F)lower :=
receipt_creation_bindings start s (lower+1) bs tx msg fence first (payment_history L s) /\
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin L s a lower ->L a ->forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).

Definition payment_storage_sites(start s:state 64 F)lower :=
payment_meter_origin s lower L /\
payment_storage_writers start s lower.

End Driver.

Lemma payment_storage_sound (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop) input ctxt s0 k (s:state 64 HostMemory.HostMemory) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->code start=guest_table ->reached Qz1d.entry_call start driver s ->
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
(lower+1<=clock s ->storage_entry s bs pl rows n bo arr tx log buf msg fence first) ->
payment_storage_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower ->
payment_residual_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry (Fuel & Step & Finish & Dispatch).
destruct(Seeds lower (N.le_refl _))as(Ready & Auth & Prologue & Seed & Light & LaunchReady & Layout & Clean).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
refine(payment_iterations_sound bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower
Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance
(conj Fuel(conj _ (conj Step(conj Finish Dispatch))))).
refine(payment_protected_sites_timed_exited bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower
(fun high H=>proj1(proj2(proj2(proj2(Seeds (high+1) ltac:(lia)))))) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal
Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step (fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>
Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time (previous_payment_origin _ _ _ _ O)) input ctxt s0 k D eq_refl Up Sp (setter_tables_next _ _ Ready) Auth (timed_transfer_sites_up start lower (lower+1) ltac:(lia) Prologue)
ltac:(lia) (proj1 Geo) _ Entry _).
- destruct Geo as(_ & A & B & C & _);lia.
- intros high H Pair Heads Pass.
refine(dispatch_storage input ctxt s0 k s lower high bs pl rows n bo arr tx log buf msg fence first floor owns _
D At H Up Sp Bound Geo (N.le_trans _ _ _ Sponge Low) Query0 Journal _ Heads Light LaunchReady Pass
(storage_from_cleanup input ctxt s0 k lower high s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At H Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))).
intros x ((R & Link) & _).
exact(conj(proj1 R)(conj(runtime_subset x bs tx msg fence first _ owns (proj1 R) Sub)Link)).
Qed.
End Qz3238.

Module Qz3239.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz12c7 Qz195b Qz17b9 Qz34d Qz2b2 Qz288c Qz2f0 Qz45b Qz195e Qz1c2b Qz1ea0 Qz17 Qzee1 Qzed4 Qz2ff Qz31f Qz7e Qz9ff Qz51 Qz2e8f Qz30e0 Qz2e8c Qz1233 Qz18a4 Qz5 Qz1958 Qz123d Qz100d Qz2b7 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Definition history_other_calls (en:state 64 F) lower (watch:word 64):=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz34d.finish_body en site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
classify_finish f=finish_other ->
(f<>strlit "state_restore" ->f<>strlit "create_finish" ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z f args) ->
G call ->memory call watch=memory en watch ->G z /\memory z watch=memory call watch.

Theorem history_finish_effects (en z:state 64 F) r lower watch:
mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n watch+8<=scratchStart ->payment_finish_frames en bs tx msg fence first ->
payment_finish_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower ->
history_other_calls en lower watch ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->memory z watch=memory en watch.
Proof.
intros M EmptyAtEntry Owned Room BelowWatch (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation) Calls Other Run Flow Cut Init.
set(Hold:=fun x:state 64 F=>G x /\memory x watch=memory en watch).
set(step:=fun x y=>Hold x ->Hold y).
assert(Scratch:forall p x y o,mapped x ->scratch_frame x y ->evaluate(p,x)=(o,y) ->step x y).
{ intros p x y o Mx Effect E (Rx & Same).
split;[exact(payment_scratch_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p x y o Mx Owned Room Effect E Rx)|].
exact(eq_trans(proj2 Effect watch BelowWatch)Same). }
set(P:=fun x:state 64 F=>exists y,mapped y /\Hold y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Hold x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B (u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->Hold x).
{ intros x(y & My & ((Ry & W) & Same) & E & D & B);injection E as Mem Gl.
split;[|now rewrite Mem].
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
refine(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h
My Owned Room D B Ptr _ _ (conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qz34d.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qz1233.preserves_lexical_phrase Qz34d.finish_body en P Qz34d.finish_body).
{ refine(lexical_finish_effects Qz34d.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals F) E)|exact(f_equal (@memaddrs 64 F) E)|exact(f_equal (@be 64 F) E)].
- intros k e K x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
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
- left;exact(Site (proj1 R)).
- left;exact(Site (proj1 R)).
- exfalso;rewrite(classify_exception f Kind)in Here;exact(finish_exception_unreached en x site args Lex Here).
- right;intros (Rg & Same).
destruct(Other site f args x body ls rt o y Pick Lex Here Enter Body End (Time _ _ _ _ Inside Body) Kind Site Rg Same)as(Gy & W).
exact(conj Gy(eq_trans W Same)). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Scratch body (set_locals ls(dec_clock x)) y o Mx
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
assert(Pz:P z).
{ refine(Plan _ _ _ (lr0 _ _)(Intro en M (conj Init eq_refl)) Run _).
destruct r as[[]|];cbn in Flow|-*;auto. }
exact(proj2(Get z Pz)).
Qed.
End Body.
End Qz3239.

Module Qz323a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qz18f8 Qzd68 Qz1735 Qz17bb Qz191e Qz17 Qz2ff Qz945 Qz31f Qz7e Qz2b72 Qz30fb Qz30f8 Qz30f9 Qz30e0 Qz1a7e Qz18a4 Qz18a9 Qz5 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).

Local Abbreviation undo:=(function_body guestFn_state_restore).
Definition history_restore_inputs (root:prog 64):=forall q args s ls rt rv z,
reached root entry q s ->calls_here q(strlit "state_restore")args ->
Qz7e.entry_call s(strlit "state_restore")args undo ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->
reg call owns ->caller_table_links call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
history_read_limit call dir (w2n tx) /\
exists address,floored_live call bs pl rows count bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).
Theorem history_child_restores root:mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n msg+176<=w2n packet ->creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs root ->
payment_restores bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns root entry lower.
Proof.
intros M Base Room Bounds Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time (R & Links).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
exact(conj(registered_message_frame call (empty_locals call) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(caller_table_links_frame call (empty_locals call) eq_refl Links)).
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(Limit & address & Live).
pose proof(frozen_replay_separation bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns
call z address Ms Links Bounds Live (proj2 R) Limit)as Separate0.
split.
+ destruct(restore_exit call z _ Ev)as(last & W & _ & ->).
destruct(history_replays_from_separation bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns
call (empty_locals last) (fun b len K=>Base b len(or_introl K)) Separate0 call last eq_refl eq_refl W)
as(addr & prior & Seed & Steps).
apply(registered_message_frame last (empty_locals last) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
exact(history_journal_packets bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns
call last addr prior Base Room Ms Links Bounds Seed W R Steps).
+ exact(proj1(payment_restore_live call z bs pl rows count bo arr tx log buf address msg fence first floor rv Ms Links Bounds
(floored_live_live call bs pl rows count bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) Live) Ev)).
Qed.
End Writers.
End Qz323a.

Module Qz323b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd62 Qz3 Qz18f8 Qz1735 Qz17bb Qz191e Qz45b Qz17 Qz2ff Qz945 Qz31f Qz7e Qz323a Qz30fa Qz1a7e Qz18a4 Qz5 Qz67b Qz162 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).

Local Abbreviation undo:=(function_body guestFn_state_restore).

Theorem history_child_restore_word root:mapped entry ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns root ->
forall q args s body ls rt r z,reached root entry q s ->calls_here q(strlit "state_restore")args ->
Qz7e.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call owns /\caller_table_links call ->
forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->
forall p,contained_word b len p ->memory z p=memory call p.
Proof.
intros M Bounds Replay q args s body ls rt r z At Here Enter call Ev Flow Time (R & Links) b len L Size End p Cell.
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
assert(Below:forall top,heap_ptr_at call top ->w2n b+len<=w2n top).
{ intros top Q;change(heap_ptr_at call hp)in H;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
pose proof(journal_before_transaction call bs pl rows count bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior b len
Live Floor Links End)as Group.
exact(proj2(Pass b len (fun _=>False)L Size Below Group)p Cell).
Qed.
End Writers.
End Qz323b.

Module Qz323c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzd62 Qz454 Qz18f8 Qz12c7 Qzd68 Qz195b Qz17b9 Qz34d Qz2b2 Qz2f0 Qz45b Qz17 Qz2ff Qz31f Qz7e Qz323a Qz323b Qz3239 Qz2e8a Qz2e8b Qz30e0 Qz2e8c Qz18a4 Qz1a3 Qz5 Qz67b Qz100d Qz1d Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Definition history_four_calls (en:state 64 F) lower (watch:word 64):=
forall site f args x body ls rt r z,
(f=strlit "create_finish" \/f=strlit "rollback_child_access" \/
f=strlit "incorporate_child_on_success" \/f=strlit "set_retdata") ->
lreach Qz34d.finish_body en site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z f args ->
G call ->memory call watch=memory en watch ->memory z watch=memory call watch.
End Body.

Lemma finish_other_choices f:
finish_allow f=true ->classify_finish f=finish_other ->f<>strlit "state_restore" ->
f=strlit "create_finish" \/f=strlit "rollback_child_access" \/
f=strlit "incorporate_child_on_success" \/f=strlit "set_retdata".
Proof.
unfold finish_allow;rewrite existsb_exists.
intros(g & In & Same);apply bool_decide_spec in Same;subst f.
cbn[finish_names List.map List.In]in In.
repeat destruct In as[<-|In];try contradiction;try discriminate 1;intuition.
Qed.

Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.

Theorem history_non_scratch initial (ep en:state 64 F) lower base len watch:
mapped initial ->reached Qz1d.entry_call initial child_arm ep ->mapped ep ->
reached child_arm ep Qz34d.finish_body en ->
empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm ->
payment_publications ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ->
payment_finish_frames en bs tx msg fence first ->
88<=w2n base ->24<=len ->w2n base+len<=w2n tx ->contained_word base len watch ->
history_four_calls bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch ->
history_other_calls bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)
Low Size High Cell Four site f args x body ls rt o y Pick Lex Here Enter call Body End Time Kind Site R Same.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct(decide(f=strlit "state_restore"))as[->|Diff].
- split.
+ exact(history_child_restores ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+ exact(history_child_restore_word ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R base len Low Size High watch Cell).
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
End Qz323c.

Module Qz323d.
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
Import Qzd6b Qz18a0 Qz1d6f Qzd62 Qz455 Qz18f8 Qz14e7 Qz1735 Qz191e Qz1920 Qz1757 Qzd57 Qz260 Qz17 Qz50 Qz2b72 Qz30fb Qz1a7e Qz30ef Qz1684 Qz5 Qz67b Qz6b0 Qz162 Qz9f7 Qz189c.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma replay_registry_end {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor prior:
let builder:=BuilderKeyBuffer buf in
mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
witer journal_guard journal_body en last ->
rollback_live_p last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior.
Proof.
intros builder M Links (Before & After & Bo & Arr & _) (rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) W.
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
pose proof(restore_head_live_p en last tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia) Ord Low Cap N Dir Hist Regs Before ltac:(lia) Rt O Ext Cv W)as(cnt & items & Next).
exists cnt,items;exact Next.
Qed.

Section RestoreStart.
Context {F:Type}(bs pl rows n bo arr tx log buf dir msg fence first:word 64).
Let Frozen:=fun s:state 64 F=>exists parts records zones index,history_frozen s dir (w2n tx) parts records zones index.
Definition history_restore_start (s:state 64 F):=
Frozen s /\exists address,floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).

Lemma history_start_frame (x y:state 64 F):
mapped x ->state_frame y=state_frame x ->history_restore_start x ->history_restore_start y.
Proof.
intros M E (Hold & address & Live);split.
- refine(frozen_same tx dir x y M Hold (f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E) _ _ _);
rewrite (f_equal(@globals _ _)E:globals y=globals x);reflexivity.
- exists address;exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Live).
Qed.

Theorem history_epilogue_start (a ep:state 64 F) frames floor cell packet bytes:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
runtime_registered_packet a bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
history_read_limit a dir (w2n tx) ->evaluate(Qz455.epilogue_call,a)=(None,ep) ->
history_restore_start ep.
Proof.
intros Ma Links Bounds (_ & _ & _ & address & lo & prior & Low & State & Floor & _) Packet Limit Epi.
assert(Start:Frozen a).
{ destruct Packet as(hp & p & r & z & old & fresh & index & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
destruct Limit as(top & parts & records & zones & Dir & Reads).
pose proof(proj1 Dir)as A;unfold heap_ptr_at in A,H;rewrite H in A;injection A as <-.
exists parts,records,zones,index,hp;exact(conj Dir(conj Reads(conj Name Ready))). }

assert(Seed:history_restore_start a).
{ split;[exact Start|exists address,prior;split;[exact State|intros p R;exact(N.le_trans _ _ _ Low (Floor p R))]]. }
destruct(epilogue_exit a ep (proj1 Ma) Epi)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
- exact(history_start_frame a ep Ma Eq Seed).
- assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
destruct(history_start_frame a e Ma Fe Seed)as(Hold & addr & items & Live & Fit).
pose proof(caller_table_links_frame a e Fe Links)as L.
pose proof(proj1(payment_restore_iterations e last bs pl rows n bo arr tx log buf addr msg fence first floor
Me L Bounds (rollback_live_p_live e bs pl rows n bo arr tx first log (n2w 0) addr (BuilderKeyBuffer buf) msg fence first items Live) W))as Ml.
apply(history_start_frame last ep Ml Fl).
split.
+ exact(frozen_journal_prefix bs pl rows n bo arr tx log buf dir floor msg fence first e last addr items Me L Bounds Live Fit Hold W).
+ exists addr,items;split;[|exact Fit].
exact(replay_registry_end e last bs pl rows n bo arr tx log buf addr msg fence first floor items Me L Bounds Live W).
Qed.

Theorem history_start_operand (x y:state 64 F) floor:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->
history_restore_start x ->operand_heap x y ->
history_read_limit y dir (w2n tx) /\
exists address,floored_live y bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).
Proof.
intros M (BL & LB & BA & AT & _) ((parts & records & zones & index & Seed) & address & prior & Live & Fit) (G & D & B & W).
pose proof Live as(rn & _ & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _).
assert(Ptr:heap_ptr_at y hp)by(unfold heap_ptr_at;now rewrite G).
split.
- apply(history_frozen_limit y dir _ parts records zones index).
refine(history_frozen_step x y dir _ _ _ _ _ hp hp Seed M H Ptr (N.le_refl _) D B _ _ _);[now rewrite G|now rewrite G|].
intros b len P a C;apply W.
destruct Seed as(h & Dir & _ & _ & Ready).
pose proof(proj1 Dir)as A;unfold heap_ptr_at in A,H;rewrite H in A;injection A as <-.
change(w2n hp<=scratchStart)in Max;unfold contained_word in C.
destruct P as[J|I].
+ pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len J)as(_ & _ & End);lia.
+ destruct Ready as(L & Width & Wide & Content).
pose proof(table_contents_segments _ _ _ _ _ _ Content L Wide b len I)as(_ & _ & End);lia.
- exists address,prior;split;[|exact Fit].
refine(rollback_live_p_heap x y hp hp bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first prior
Live _ _ _ _ BL ltac:(lia));try now rewrite G.
constructor;[exact H|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
End RestoreStart.
End Qz323d.

Module Qz323e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1a2 Qz19d Qz2f4 Qz31f Qz7e Qz431 Qz17 Qz1d6f Qz2461 Qz2464 Qze5 Qzd8a Qz34d Qz454 Qz2462 Qz1a6f Qz48c Qz44f Qz5 Qz3 Qz50.
Open Scope N_scope.

Definition restore_site (p:prog 64):=match p with
|panLang.Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "state_restore")
|_=>false end.
Definition away_restore (f:funname):=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"finish_child";"frame_epilogue";"main";"process_checked_system_transaction";
"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";
"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).
Local Example no_nested_restore:
forallb(excluded_entry restore_site away_restore)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Lemma restore_free {F} p(s:state 64 F) q u args:
code s=guest_table ->excludes_site restore_site away_restore p=true ->
reached p s q u ->calls_here q(strlit "state_restore")args ->False.
Proof.
intros C Check Path Here.
pose proof(excluded_reach restore_site away_restore no_nested_restore p s q u C Check Path)as Bad.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
Qed.

Definition restore_prefix(p:prog 64):=forall {F}(s:state 64 F)child q u args,
mapped s ->active_child s child ->frame_record child ->
reached p s q u ->calls_here q(strlit "state_restore")args ->operand_heap s u.

Lemma restore_free_prefix p:excludes_site restore_site away_restore p=true ->restore_prefix p.
Proof.
intros E F s child q u args M A R Path Call.
exfalso;exact(restore_free p s q u args(proj1 M)E Path Call).
Qed.

Lemma restore_dec k sh e p:restore_prefix p ->restore_prefix(Dec k sh e p).
Proof.
intros P F s child q u args M A R Path Call.
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)];[contradiction|].
inversion Step;subst;exact(P _ (set_var k val s) child _ _ _ M A R Rest Call).
Qed.

Lemma restore_seq p t:restore_prefix p ->excludes_site restore_site away_restore t=true ->restore_prefix(Seq p t).
Proof.
intros P Free F s child q u args M A R Path Call.
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)];[contradiction|].
inversion Step;subst.
- exact(P _ _ child _ _ _ M A R Rest Call).
- exfalso;eapply restore_free;[|exact Free|exact Rest|exact Call].
exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step)).
Qed.

Lemma restore_if g p t:restore_prefix p ->restore_prefix t ->restore_prefix(If g p t).
Proof.
intros P Q F s child q u args M A R Path Call.
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)];[contradiction|].
inversion Step;subst;destruct(negb _)in Rest;[exact(P _ _ child _ _ _ M A R Rest Call)|exact(Q _ _ child _ _ _ M A R Rest Call)].
Qed.

Lemma direct_restore_prefix:restore_prefix failed_create_restore.
Proof.
intros F s child q u args M A R Path Call.
destruct(reach_first _ _ _ _ Path)as[(_ & <-)|(a & x & Step & Rest)].
- repeat split;intros;reflexivity.
- inversion Step;subst;exfalso.
refine(restore_free _ (set_locals _ _) q u args _ _ Rest Call);[exact(proj1 M)|].
eapply excluded_body;[exact no_nested_restore|exact(proj1 M)|eassumption|reflexivity].
Qed.

Lemma caught_restore_prefix:restore_prefix creation_deposit_handler.
Proof.
rewrite create_handler_shape;apply restore_dec.
intros F s child q u args M A R Path Call.
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)].
{ destruct Call as[Bad _];discriminate Bad. }
inversion Step;subst.
- exfalso;refine(restore_free _ (set_locals _ _) q u args _ _ Rest Call);[exact(proj1 M)|].
eapply excluded_body;[exact no_nested_restore|exact(proj1 M)|eassumption|reflexivity].
- assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(function_body guestFn_create_finish,One)))by(vm_compute;reflexivity).
match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L)as Eq;subst body.
match goal with E:evaluate(_,?en)=(Some(Exception _ ?err),?z) |- _=>
destruct(caught_fee_frame en child z err M A E)as(G & D & B & W) end.
assert(Fee:recovery_change s u0 child).
{ refine(conj G(conj D(conj B _)));intros a H;apply W;intros i I;apply H;cbn in I|-*;tauto. }
rewrite deposit_exception_shape in Rest.
destruct(reach_first _ _ _ _ Rest)as[(<- & _)|(p & y & Next & Hit)];[contradiction|].
inversion Next;subst.
+ pose proof(@direct_restore_prefix F (set_var (strlit "err") exn (set_locals(locals s)u0)) child q u args)as Here.
assert(Mu:mapped u0)by(eapply mapped_preserved;[eassumption|exact M]).
assert(Au:active_child u0 child)by(unfold active_child;change(globals u0=globals s)in G;now rewrite G).
destruct(Here Mu Au R Hit Call)as(G1 & D1 & B1 & W1).
refine(conj(eq_trans G1 G)(conj(eq_trans D1 D)(conj(eq_trans B1 B)_))).
intros a Low;exact(eq_trans(W1 a Low)(recovery_low s u0 child R Fee a Low)).
+ exfalso;refine(restore_free _ _ q u args _ _ Hit Call);[|reflexivity].
exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step) Next)).
Qed.

Lemma finish_restore_prefix:restore_prefix Qz34d.finish_body.
Proof.
do 11 apply restore_dec.
apply restore_seq;[change(restore_prefix creation_finish_prefix)|vm_compute;reflexivity].
destruct failed_prefix_shape as(First & Snap & Cond).
rewrite First;apply restore_if;[|apply restore_free_prefix;reflexivity].
rewrite Snap;apply restore_dec;rewrite Cond;apply restore_if;[exact caught_restore_prefix|exact direct_restore_prefix].
Qed.

Lemma child_restore_prefix:restore_prefix child_arm.
Proof.
apply restore_dec.
intros F s child q u args M A R Path Call.
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)];[destruct Call as[Bad _];discriminate Bad|].
unfold child_invoke in Step;inversion Step;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) finish_decl L)as -> end.
exact(@finish_restore_prefix F (set_locals ls(dec_clock s)) child q u args M A R Rest Call).
- exfalso;refine(restore_free _ _ q u args _ _ Rest Call);[|reflexivity].
exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step)).
Qed.
End Qz323e.

Module Qz323f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz12c7 Qz2b2 Qz45b Qz17 Qz1960 Qz1c2f Qz10 Qz945 Qz7e Qz30e0 Qz2020 Qz18a4 Qz1417 Qz5 Qz67b Qzc Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Import SourceSemantics.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Lemma history_retdata_word(x z:state 64 F) args body ls rt r watch:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n tx ->empty_word x ->
Qz7e.entry_call x(strlit "set_retdata")args body ls rt ->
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
+ destruct(Qz1417.retdata_arguments x _ body ls rt (proj1 Mx) Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(registered_buffer_read bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x)) ev len cap Mx Active Placed (Reuse Nonliteral) Cap NZ Fits).
Qed.

Lemma history_access_word(x z:state 64 F) args body ls rt r base len watch:
mapped x ->owns base len ->contained_word base len watch ->w2n watch+8<=scratchStart ->
Qz7e.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z (strlit "rollback_child_access") args ->
G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Cell Below Enter call Body End Site R.
unfold payment_other_finish in Site.
assert(Nd:bool_decide(strlit "rollback_child_access"=strlit "set_retdata")=false)by(vm_compute;reflexivity).
assert(Rd:bool_decide(strlit "rollback_child_access"=strlit "rollback_child_access")=true)by(apply bool_decide_spec;reflexivity).
rewrite Nd,Rd in Site.
destruct(quiet_call_finishes_as_return x z (strlit "rollback_child_access") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with (~?P0 ->_)=>destruct(classic P0)as[Matched|Different] end.
* destruct Matched as(child & Ch & Ac & St).

exact(proj2(matched_access_frame call z child rv Mx Ch Ac St Body)watch Below).
* destruct(Site Different R)as(Bs & Tx & Msg & ch & h & ac & sk & Ch & Fr & Access & Links & _).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)call)as(k & Work).
destruct(owned_access_rollback call z bs tx msg fence first owns ch h ac sk rv k Mx Ch Fr Access Links
(proj1(proj1 R)) Bs Tx Msg Body Work)as(_ & _ & Keep & _).
exact(Keep base len watch Owned Cell).
Qed.
End Body.
End Qz323f.

Module Qz3240.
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
Import Qz2f9 Qz1f4f Qz1f4d Qz1f4e Qz3 Qz1 Qz1964 Qz12c7 Qz2bc Qze5 Qz1b09 Qzd8a Qz203b Qz11f8 Qz45b Qz11fc Qz17 Qzed4 Qz1adc Qz945 Qz1adf Qz31f Qz7e Qz30e0 Qz18a4 Qz1b90 Qz5 Qz100d Qz1ae7 Qz1ad9 Qz479 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qzef9 Qz306e Qz3054.
Import extra.
Import SourceSemantics.

Import Qzd6b Qz18a0 Qz1a59 Qzd62 Qz2b2 Qzedb Qz2ea9 Qz3060 Qz18bb Qzd6c Qz9ec Qz6b0.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Definition history_parent_packet (u:state 64 F) parent:=
exists previous rest,
placed_stack u parent /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\
full_packet u parent previous /\pop_resources u parent previous rest bs tx msg fence first.

Lemma history_success_word (x z:state 64 F) args body ls rt r watch:
mapped x ->w2n watch+8<=w2n tx ->
Qz7e.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z (strlit "incorporate_child_on_success") args ->
G call ->
memory z watch=memory call watch.
Proof.
intros Mx Low Enter call Body End Site R.
unfold payment_other_finish in Site.
assert(Nd:bool_decide(strlit "incorporate_child_on_success"=strlit "set_retdata")=false)by(vm_compute;reflexivity).
assert(Nr:bool_decide(strlit "incorporate_child_on_success"=strlit "rollback_child_access")=false)by(vm_compute;reflexivity).
assert(Rd:bool_decide(strlit "incorporate_child_on_success"=strlit "incorporate_child_on_success")=true)by(apply bool_decide_spec;reflexivity).
rewrite Nd,Nr,Rd in Site.
destruct(Site R)as(parent & Active & Placed & Nonempty).
destruct(quiet_call_finishes_as_return x z (strlit "incorporate_child_on_success") args body ls rt r (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
destruct(classic(empty_merge_input call parent))as[Zero|Other].

- pose proof(proj1(proj1 R))as(hp & os & fs & ws0 & Ptr & Al & Max & _ & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Max.
exact(proj2(proj1(empty_registered_merge call z parent rv Mx Active Placed Zero Body))watch ltac:(lia)).
- exact(proj2(Nonempty Other)watch Low).
Qed.
End Body.
End Qz3240.

Module Qz3241.
Import Qzf.
Import Qz1f55 Qzf43 Qz1c6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz454 Qz455 Qz1 Qz18f8 Qzd68 Qz34d Qz44c Qz191e Qz1c5 Qz45b Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz50 Qz30ec Qz30f6 Qz30fb Qz30f8 Qz30f9 Qz30fd Qz2e8f Qz30e0 Qz30ef Qz3238 Qz18a4 Qz18a9 Qz5 Qz67b Qz189c.
Import Qz30e4 Qz3239 Qz2e8c Qz2f0 Qz2b2 Qz1a3.
Import Qz323c Qz323a Qz323d Qz2e8a Qz323e Qz1d6f Qz1a83 Qz1d Qzd8a.
Import Qz323f Qz31f Qz100d.
Import Qz9ec Qz3240 Qz1964 Qze5.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition history_success_packet (en:state 64 F) lower:=
forall site args x body ls rt r z,
lreach Qz34d.finish_body en site x ->calls_here site (strlit "incorporate_child_on_success") args ->
Qz7e.entry_call x (strlit "incorporate_child_on_success") args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
G call ->forall parent,active_child x parent ->frame_record parent ->~empty_merge_input call parent ->
history_parent_packet bs tx msg fence first x parent.

Definition history_creation_word (en:state 64 F) lower (watch:word 64):=
forall site args x body ls rt r z,
lreach Qz34d.finish_body en site x ->calls_here site (strlit "create_finish") args ->
Qz7e.entry_call x (strlit "create_finish") args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z (strlit "create_finish") args ->
G call ->memory call watch=memory en watch ->memory z watch=memory call watch.

Definition finish_body_words (s:state 64 F) lower (sel:word 64->N->Prop):=
forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a lower ->
L a ->
forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->
forall en r z,reached child_arm ep Qz34d.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) Qz34d.finish_body en ->state_frame en=state_frame ep ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
payment_finish_frames en bs tx msg fence first ->history_success_packet en lower /\
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
contained_word base len p ->
history_creation_word en lower p.

(* The read induction supplies coverage at this iteration only. *)
Definition covered_finish_inputs (start s:state 64 F) lower sel :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<clock b ->payment_origin L s a lower ->L a ->forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
covered_reads dir (w2n arr+128) (w2n tx) sel a ->
(exists pre,Qzf43.driver_prefix s pre /\enters_loop frame_guard pre=true /\
lower+1<=clock pre /\state_frame a=state_frame pre /\banked_buffer_head start pre /\
payment_created_head pre bs tx msg fence first) /\
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower).

Theorem finish_arm_words start s lower sel:
mapped start ->reached Qz1d.entry_call start driver s ->
(forall a,reached driver s frame_finish_select a ->creation_journal_names a log ->
payment_publications a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns frame_finish_select) ->
(forall base len,sel base len ->24<=len) ->(forall base len,sel base len ->owns base len) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
covered_finish_inputs start s lower sel ->
finish_body_words s lower sel ->
forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->
L a ->L b ->covered_reads dir (w2n arr+128) (w2n tx) sel a ->
forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
contained_word base len p ->memory b p=memory ep p.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Input Body a b At Done E Cut Origin (Ga & Sa) Live Read ep Epi Kind Path Arm base len p Pick LowBase High Cell.
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:payment_origin L s a lower).
{ destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Storage a Here)as(frames & Head).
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
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max & _ & Tx & Fence & Msg & Fit & _).
change(w2n hp<=scratchStart)in Max;unfold contained_word in Cell;lia. }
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
(operand_heap_frame ep site call eq_refl (@child_restore_prefix F ep ev q site args (mapped_preserved _ _ _ _ Epi Ma) Ae Fr Hit Here0))). }
assert(Names:creation_journal_names a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(payment_publications_reach a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
frame_finish_select child_arm ep Path (Publish a At Names))as All.
refine(history_non_scratch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower base len p M0 (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Path))
(mapped_preserved _ _ _ _ Epi Ma) HereEn (reached_global_word _ _ _ _ _ ToEn Empty)
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Cover Bounds Restore All Frames ltac:(lia)
(Sizes base len Pick) High Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(lreach_reached _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(history_retdata_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room
ltac:(unfold contained_word in Cell;lia) (reached_global_word _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToEn Reach) Empty)
Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+ exact(history_access_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o base len p Mx (Incl base len Pick) Cell Below Enter Eval End Other Reg).
+ destruct(Body a b At Done E Cut Here (conj Ga Sa) ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success & Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")
by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
* exact(Creation base len p Pick LowBase High Cell
site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
* exact(history_success_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx ltac:(unfold contained_word in Cell;lia) Enter Eval End Other Reg).
Qed.
End Driver.
End Qz3241.

Module Qz3242.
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
Import Qz292c Qz1 Qz44f Qz34d Qz151 Qze5 Qz1b09 Qzd8a Qz203b Qz47a Qz31f Qz7e Qz50 Qz3241 Qz306d Qz306c Qz306b Qz3054 Qz3072 Qz96b Qz1ea1 Qz5 Qz100d.
Import Qzdb Qz306a Qz304c Qzedb Qz1c51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

(* Both lexical success sites use the same parent switch. The creation
   arm introduces one extra local and leaves the state frame intact. *)
Lemma history_success_frame (en s x:S) site args:
code en=guest_table ->reached Qz34d.finish_body en finish_dispatch s ->
lreach Qz34d.finish_body en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
state_frame x=state_frame s.
Proof.
intros M Visit Lex Call.
pose proof(finish_dispatch_lexical en s M Visit)as At.
destruct(finish_incorporate_message_reach en x site args Lex Call)as[Arm|Arm].
- destruct(finish_incorporate_creation en x site args Lex Call Arm)as(sn & mid & ds & v & _ & _ & _ & _ & D & _ & _ & _ & -> & _).
rewrite(dispatch_unique en ds s D At);reflexivity.
- destruct Arm as(ds & D & _ & _ & _ & -> & _).
rewrite(dispatch_unique en ds s D At);reflexivity.
Qed.

Theorem history_success_from_switch (en s:S) child rec parent prev rest kind message
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower:
code en=guest_table ->reached Qz34d.finish_body en finish_dispatch s ->
active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
frame_record child ->w2n child+280<=w2n parent ->
pop_switch_run en s child rec parent prev kind message ->
placed_stack en parent ->
full_packet en parent prev ->pop_resources en parent prev rest bs tx msg fence first ->
pop_roots en bs tx msg fence first ->
(kind=n2w 2 ->forall sn mid,lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->
deposit_effect en mid child parent prev rest bs tx msg fence first) ->
history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros M Visit Ev Cur Fc Gap Switch Placed Full0 Resources Roots Create
site args x body ls rt r z Lex Here Enter call Eval End Time Reg p Active Fr Nonempty.
pose proof(history_success_frame en s x site args M Visit Lex Here)as Eq.
assert(G:globals x=globals s)by exact(f_equal globals Eq).
assert(p=parent)by(unfold active_child in Active,Ev;rewrite G,Ev in Active;now injection Active).
subst p.
assert(Mid:exists mid,state_frame x=state_frame(switch_parent mid parent prev) /\
deposit_effect en mid child parent prev rest bs tx msg fence first).
{ destruct Switch as[(_ & A & _)|(Two & sn & mid & L & Same & K & Ch & Msg & Run & _ & Sw)].
- exists en;split;[exact(eq_trans Eq A)|].
split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full0|split].
+ split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
+ split;[intros Q R;exists Q;split;[exact R|intros;assumption]|intros;assumption].
- exists mid;exact(conj(eq_trans Eq Sw)(Create Two sn mid L Same K Ch Msg Run)). }
destruct Mid as(mid & Sw & Effect).
destruct Effect as((High & Keys) & Transfer & Back).
destruct(deposit_resources en mid parent prev rest bs tx msg fence first Transfer Back Resources Roots)as(Rm & _).
destruct(switched_resources mid x parent prev rest bs tx msg fence first Sw Rm)as(Rx & _).
pose proof Transfer as(Full & (D & Grow & Cells & _) & _).
assert(Mem:memory x=memory mid)by exact(f_equal memory Sw).
assert(Keep:forall i,i<=232 ->gas_cell x parent i=gas_cell en parent i).
{ intros i I;unfold gas_cell;rewrite Mem;apply High.
rewrite frame_offset by(first[exact Fr|lia]);lia. }
exists prev,rest;split.
- destruct Placed as(b & sp & cap & fp & top & W).
exists b,sp,cap,fp,top;rewrite !Keep by lia.
rewrite(f_equal globals Sw:globals x=globals(switch_parent mid parent prev)).
cbn[switch_parent set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite (Keys(strlit "scratch_ptr")),(Keys(strlit "frame_mem_ptr")) by(cbn;tauto);exact W.
- split;[now rewrite G|split;[|exact Rx]].
refine(full_packet_frame en x parent prev Full (eq_trans(f_equal memaddrs Sw)D) _ _).
+ intros l A;destruct(Grow l A)as(h & H & B).
exists h;rewrite(f_equal globals Sw:globals x=globals(switch_parent mid parent prev)).
cbn[switch_parent set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
+ intros;rewrite Mem;now apply Cells.
Qed.
End Qz3242.

Module Qz3243.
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
Import Qz292c Qz1 Qz44f Qz34d Qz151 Qze5 Qz1b09 Qzd8a Qz203b Qz47a Qz31f Qz7e Qz50 Qz3241 Qz306d Qz306c Qz306b Qz3054 Qz3072 Qz96b Qz1ea1 Qz5 Qz100d.
Import Qz3242 Qz2053 Qz245f Qz150 Qz17 Qzdb Qz1a3 Qz45b Qz352 Qz2b2 Qz2ff.
Import Qz1c53 Qz2e3 Qzd6b Qzd62 Qzf0b.
Import Qzedb.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.


Theorem history_success_from_run (en z:S) child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower r:
mapped en ->current_chain en child rec ((parent,prev)::rest) ->empty_word en ->
frame_record child ->w2n child+280<=w2n parent ->
placed_stack en parent ->
full_packet en parent prev ->pop_resources en parent prev rest bs tx msg fence first ->
runtime_tables_owning en bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->
(forall message,frame_link en rec parent prev (n2w 2) message ->forall sn mid,reached Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid rec 8=panSem.Word prev /\deposit_effect en mid child parent prev rest bs tx msg fence first) ->
history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros M (A & R & Sp) (empty & Empty) Fc Gap Out Full Resources Tables Cover Run Flow Create.
assert(Roots:pop_roots en bs tx msg fence first).
{ exists owns;split;[exact Tables|split;[apply Cover;left;left;left;auto|split;apply Cover;[left;right;auto|right;auto]]]. }
assert(Link:exists kind message,frame_link en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail & Eq);injection Eq as <- <- <-;exists k,m;exact Saved. }
destruct Link as(kind & message & Link).
destruct r as[result|];[|contradiction].
assert(Returned:((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn)).
{ destruct result as[| | | |rv|tag ex|evt];try contradiction.
- left;exists rv;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
assert(Keep:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ enough(Dispatch:exists s last,reached Qz34d.finish_body en finish_dispatch s /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\
evaluate(finish_dispatch,s)=(Some result,last) /\state_frame last=state_frame z).
{ destruct Dispatch as(s & last & Visit & Cur & Exec & Same).
pose proof(proj2(finish_dispatch_globals s last _ (proj1(path_mapped _ _ _ _ M Visit)) Exec))as K.
rewrite <-(f_equal globals Same:globals last=globals z),K;exact Cur. }
destruct(decide(kind=n2w 2))as[->|Diff].
- destruct(creation_cut en z child rec parent prev message result (proj1 M) Returned R A Link Run)
as(sn & mid & Path & Eq & K & Ch & Msg & Body & Resume).
destruct(Resume (proj1(Create message Link sn mid Path Eq K Ch Msg Body)))as(s & last & Visit & _ & Cur & _ & _ & _ & _ & Exec & Same & _).
exists s,last;auto.
- assert(OK:result<>Error)by(destruct Returned as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words en z child rec parent prev kind message result OK R A Link Diff Run)
as(s & last & Visit & _ & Cur & _ & _ & _ & _ & Exec & Same & _).
exists s,last;auto. }
destruct(pop_switch en z child rec parent prev kind message result empty M A R Empty Link Returned Run Keep)
as(s & last & Visit & Ev & Cur & _ & _ & _ & _ & Switch & _).
refine(history_success_from_switch en s child rec parent prev rest kind message
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower
(proj1 M) Visit Ev Cur Fc Gap Switch Out Full Resources Roots _).
intros -> sn mid Lex E K C Msg Eval.
exact(proj2(Create message Link sn mid (lreach_reached _ _ _ _ Lex) E K C Msg Eval)).
Qed.
End Qz3243.

Module Qz3244.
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
Import Qz5 Qze5 Qzf0a Qz1ad0 Qz113c Qzef9.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzd6c Qz1a68 Qzefc Qzdb Qz170d Qz19a2 Qz843 Qzefa Qz162 Qzd6b Qz9fd Qz11a3.
Import Qz2ea9.
Lemma rejoin_history_reads {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
beacon_reads s bs tx msg ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->placed_frame_buffer s child ->child_message_links s child msg ->
joint_live bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables (Cache & Idx & Aa & Ak) Fr Low Gap St Buf Links.
pose proof Tables as(hp & old & fresh & warm & H & _ & Limit & Bt & Tf & Fm & _ & _ & _ & _ & _ & _ & W & Group & _).
split.
{ refine(handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Tables _).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
exists bs,tx;auto. }
split;[|exists child,rec;exact(conj Fr(conj Gap(conj St Buf)))].
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_ & WordA) & Wa & _);change(gas_cell s msg 152=Word(table_address a))in WordA.
destruct BindB as((_ & WordB) & Wb & _);change(gas_cell s msg 160=Word(table_address b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' & Sa & Ta);destruct(Ak hp H)as(b' & Sb & Tb).
assert(a'=a)by(apply(reusable_address_unique s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(reusable_address_unique s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:load_table(memory s)msg 152=table_address a)by(change(theWord(gas_cell s msg 152)=table_address a);now rewrite WordA).
assert(B:load_table(memory s)msg 160=table_address b)by(change(theWord(gas_cell s msg 160)=table_address b);now rewrite WordB).
assert(Apart:a<>b)by(intro Same;subst b;change(table_bytes a=20)in Wa;change(table_bytes a=52)in Wb;lia).
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L & _);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB (fun E=>Apart(reusable_address_unique s hp hp a b RA RB E)))
(conj(older_instance_apart_child s hp a child RA Floor)(older_instance_apart_child s hp b child RB Floor))))))).
Qed.
End Qz3244.

Module Qz3245.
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
Import Qzd6b Qz18a0 Qz1a6a Qz1a6b Qzd62 Qzdb Qz455 Qz1 Qz18f8 Qz1735 Qz1733 Qz191e Qz1920 Qzd57 Qz465 Qzdd7 Qz260 Qz17 Qz50 Qz30ef Qz161d Qz1684 Qz5 Qz6b0 Qz189c.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem history_undo_reads {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv:
let builder:=BuilderKeyBuffer buf in
mapped w ->
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->replay_extension w u bs tx msg.
Proof.
intros builder Mw LiveW Guard Nz B.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & (h & os & fs & ws & Lay) & _ & Ext & Cv).
destruct(journal_guard_live w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(restore_physical_table_update(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite FrEn;exact Mw).
refine(replay_trans w fin u bs tx msg _ (replay_frame fin u bs tx msg FrU)).
intro R.
refine(beacon_replay_reads w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men R _ T K _).
- assert(Mem:memory en=memory w)by exact(f_equal (@memory _ _)FrEn).
destruct Known as[(off & I & _ & Sl)|[Eq|Rg]].
+ left;exists off;split;[cbn in I|-*;tauto|unfold gas_cell;rewrite Mem;exact Sl].
+ pose proof LiveW as(_ & _ & _ & _ & (hp1 & outer1 & members1 & _ & _ & Id & (_ & Slot & _) & _) & _).
left;exists 32;split;[cbn;auto|unfold gas_cell;rewrite Mem,Eq,<-Id;exact(proj2 Slot)].
+ now right.
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval].
Qed.

Theorem history_undo_loop {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
witer journal_guard journal_body en last ->
replay_extension en last bs tx msg.
Proof.
intros builder M Links (Before & After & Bo & Arr & _) (rn & prior & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) W.
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
enough(H:mapped last /\replay_extension en last bs tx msg)by exact(proj2 H).
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact(conj M (replay_frame en en bs tx msg eq_refl)).
- destruct IH as(Mw & Prev).
pose proof(restore_head_live_p en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia) Ord Low Cap N Dir Hist Regs Before ltac:(lia) Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(byte_flow_sound journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r;split;[exact(mapped_preserved _ _ _ _ B Mw)|].
exact(replay_trans en w u bs tx msg Prev
(history_undo_reads w u bs pl rows n bo arr tx log buf address msg fence first prior wv Mw Live Guard Nz B)).
Qed.

Lemma history_epilogue_replay {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->caller_table_links x ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Qz455.epilogue_call,x)=(None,ep) ->
replay_extension x ep bs tx msg.
Proof.
intros M Bounds Links H Run.
destruct(epilogue_exit x ep (proj1 M) Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ exact(replay_frame x ep bs tx msg Eq). }
destruct H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
refine(replay_trans x e ep bs tx msg (replay_frame x e bs tx msg Fe)
(replay_trans e last ep bs tx msg _ (replay_frame last ep bs tx msg Fl))).
exact(history_undo_loop e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Fe Links) Bounds
(rollback_live_frame x e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State)))) W).
Qed.
End Qz3245.

Module Qz3246.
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
Import Qz1924 Qz1a7d Qz204f Qz2014 Qz1a59 Qz1f4f Qz1a6b Qz1f4e Qz1a57 Qzf0a Qz204e Qz44c Qz46 Qz7f Qz113c Qz39b Qz1ad0 Qz1208 Qz19a2 Qz1af8 Qzef9 Qz1c99 Qz1b0a Qzd6c Qz2032 Qz1218.
Import Qzd6b Qz1b68 Qz1c53 Qz2751 Qz292c Qz292d Qz1f55 Qzd62 Qzdb Qz455 Qz1 Qz18f8 Qz13d6 Qz44f Qz34d Qz150 Qze5 Qz1b09 Qz2e3 Qzd8a Qz45b Qz17 Qz13a3 Qz1c51 Qz7e Qz50 Qz3241 Qz3243 Qz30e7 Qz2ea6 Qz306d Qz307a Qz306c Qz2ea8 Qz3054 Qz3081 Qz30ee Qz30ef Qz96b Qz1b90 Qzf0b Qz5 Qz2cd Qz96c Qz1b08 Qz189c Qz4b.
Import Qz1c54 Qzedb.
Import Qz18a0 Qz245e Qz3040 Qz2ea9 Qz3244 Qz3245 Qz30f6 Qz2304.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Section ParkedReturn.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let builder:=BuilderKeyBuffer buf.
Definition history_parked_entry (s:state 64 F):Prop:=
joint_live bs pl rows n bo arr tx log builder msg fence first s /\
exists child rec parent previous kind message,
startup_stack s child rec /\frame_link s rec parent previous kind message /\
w2n child+280<=w2n parent /\suspended_operand_stack s parent /\frame_record parent /\
scratchStart<=w2n previous /\w2n previous+104<=w2n parent /\
placed_frame_buffer s parent /\holds(suspended_output parent rec)(memory s) /\
reserved_chain s bs tx msg fence first [(parent,previous)] /\full_packet s parent previous /\
reserved_log s bs tx msg fence first parent.

End ParkedReturn.

Theorem history_parked (start x mid ep en:T) child rec parent prev rest kind message
bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->banked_buffer_head start x ->
return_parent x en child rec parent prev kind message rest ->
payment_packet start bs tx msg fence first x ->
receipt_journal x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first x ((child,rec)::(parent,prev)::rest) ->
state_frame mid=state_frame x ->evaluate(Qz455.epilogue_call,mid)=(None,ep) ->
state_frame en=state_frame ep ->
holds(suspended_output parent rec)(memory x) ->
parked_journal en [(parent,prev)] bs pl rows n bo arr tx log buf msg fence first /\
history_parked_entry bs pl rows n bo arr tx log buf msg fence first en.
Proof.
intros M Bank (Chain & _ & _ & Fc & Rlo & Ord & Ahead & Fr & Room & _ & _ & Lk)
(Full & Floor & Own & Order) (Tables & _ & _ & _ & Warm & Core & Links & _) Geo Storage Mid Call End Out.
set(builder:=BuilderKeyBuffer buf)in *.
assert(MidM:mapped mid)by(change(mapped(state_frame mid));now rewrite Mid).
pose proof(history_epilogue_replay mid ep bs pl rows n bo arr tx log buf msg fence first _ floor
MidM Geo (caller_table_links_frame x mid Mid Links)
(storage_head_eq _ _ _ _ _ _ _ _ _ _ _ _ x mid _ Mid Storage) Call)as Rep.
pose proof(replay_trans x mid en bs tx msg (replay_frame x mid _ _ _ Mid)
(replay_trans mid ep en bs tx msg Rep(replay_frame ep en _ _ _ End)))as Replay.
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _ & _ & ActiveBuf & fp & Fm & Buf).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.

assert(Above:w2n child+280<=w2n parent)by lia.
assert(Low:scratchStart<=w2n prev)by lia.
assert(Older:forall p r,List.In(p,r)rest ->frame_record p).
{ intros p r Old;exact(proj2(nested_records_above _ _ _ _ _ N p r (or_intror Old))). }
destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent prev (or_introl eq_refl))as Before.
assert(Ready:parked_journal x ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first).
{ destruct Storage as(_ & _ & _ & address & lo & prior & Low0 & State & Floor0 & Gap).
pose proof(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own)) child rec _ Chain)as All.
refine(registered_parked x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor0 _ _).
+ refine(reserved_chain_sub _ _ _ _ _ _ _ _ All _);intros p I;now right.
+ intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_ & p & r & I & Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]]. }
split.
{ assert(All:parked_journal en ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first).
{ refine(parked_journal_end x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ Packets Links Geo Mid Call End Ready).
intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)]. }
destruct All as(Live & Sep);split;[exact Live|].
intros p q [Hit|[]];exact(Sep p q (or_introl Hit)). }
destruct(pop_epilogue_call start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia) Older Links Geo Mid Call End (fun _ _ _ _ _ _=>Ready))as(_ & _ & Pres & _ & High & Transfer).
assert(Resources:pop_resources en parent prev rest bs tx msg fence first).
{ refine(parked_resources x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & MorePackets & _) & _) & _);exact MorePackets. }
pose proof Transfer as(_ & (D0 & G0 & W0 & _) & _).
pose proof(full_packet_frame x en parent prev Before D0 G0 W0)as Packet.
destruct Resources as(C0 & Logs).
assert(C:reserved_chain en bs tx msg fence first [(parent,prev)]).
{ refine(reserved_chain_sub _ _ _ _ _ _ _ _ C0 _);intros p [Hit|[]];left;exact Hit. }
pose proof(child_has_parked_bank start x child rec parent prev rest (proj1 Full) Chain)as Bk.
pose proof(proj1 Ex)as(Act & Cur & (ew & Empty) & Pl).
pose proof(proj1(parked_stack_placement x x child parent prev rest Pl ltac:(lia) Bk(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof(parked_parent_placed x fp child rec parent prev rest Fm Buf)as PB.
pose proof High as(Hi & Keys & _).
assert(Keys4:forall k,List.In k [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals en)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fc as(_ & Roof & _);lia).
assert(St:startup_stack en child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact Act|split;[rewrite Keys by(cbn;tauto);exact Cur|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(placed_stack_kept x en child rec Hi Keys4 Fc Rlo Top Pl). }
assert(Jx:joint_live bs pl rows n bo arr tx log builder msg fence first x).
{ split;[exact(handles_from_core x _ _ _ _ _ _ _ _ _ _ _ _ Tables Core)|].
split;[exact Warm|exists child,rec;exact(conj Fc(conj Ord(conj(proj1 Ex) ActiveBuf)))]. }
destruct(Replay(joint_to_reads x bs pl rows n bo arr tx log builder msg fence first Jx))as(Reads & Cells).
assert(Active:child_message_links x child msg).
{ destruct Jx as(_ & (ev0 & r0 & a & b & _ & _ & _ & (Ev & _) & _ & _ & ChildLinks) & _).
unfold active_child in Ev,Act;rewrite Act in Ev;now injection Ev as <-. }
split.
- exact(rejoin_history_reads en child rec bs pl rows n bo arr tx log builder msg fence first
(Pres (message_table_regions bs pl rows n bo arr tx log builder fence first) Tables) Reads Fc Rlo Ord St
(placed_buffer_kept x en child rec Hi Keys4 Fc Rlo Top ActiveBuf)
(restored_links x en child msg Fc High Cells Active)).
- exists child,rec,parent,prev,kind,message.
refine(conj St(conj Lk(conj Above(conj _ (conj Fr(conj Low(conj Room(conj _ (conj _ (conj C(conj Packet Logs))))))))))).
+ apply suspend_placed_stack;exact(placed_stack_kept x en parent rec Hi Keys4 Fr Rlo Top PlP).
+ exact(placed_buffer_kept x en parent rec Hi Keys4 Fr Rlo Top PB).
+ exact(suspended_kept x en parent rec Hi Fr Rlo Top Out).
Qed.

Lemma parked_log_fields {F}(en:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent prev:
frame_record parent ->full_packet en parent prev ->
reserved_chain en bs tx msg fence first [(parent,prev)] ->
reserved_log en bs tx msg fence first parent ->
parent_log_owned en parent bs pl rows n bo arr tx log builder msg fence first /\log_above en parent fence.
Proof.
intros Fr Packet C Logs.
pose proof C as(owns & (hp & os & fs & ws & _ & _ & Limit & _ & _ & FM & MF & FH & _) & _).
assert(FS:w2n fence<=scratchStart)by(change(w2n hp<=scratchStart)in Limit;lia).
exact(reserved_log_facts en bs pl rows n bo arr tx log builder msg fence first parent prev Fr Packet FM FS Logs).
Qed.
End Qz3246.

Module Qz3247.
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
Import Qz2754 Qz2755 Qz245e Qz246c Qz24f2 Qz2304 Qz1f4e Qz13e7 Qzd62 Qzdb Qz34d Qz1b09 Qzd8a Qz113c Qz11f8 Qz17 Qz1208 Qz2053 Qz47a Qz1ae8 Qz1af8 Qz50 Qz30ea Qz30eb Qz13e8 Qz1b90 Qz5 Qze5f Qz2cd Qz2d4 Qz1197.
Import Qz30e9 Qz3246.
Import Qz2bc Qz2be.
Import Qz47f Qz487 Qze5 Qz151 Qz1 Qz843 Qz11f1 Qz1ad0 Qzef9 Qz39b Qz1218 Qz488 Qz2328 Qz2763 Qz2756.
Import Qz11d3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition history_arm_ready (s:S) bs pl rows n bo arr tx log buf msg fence first child rec parent previous :=
let builder:=BuilderKeyBuffer buf in
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
startup_stack s child rec /\w2n child+280<=w2n previous /\
suspended_operand_stack s parent /\frame_record parent /\
scratchStart<=w2n previous /\w2n previous+104<=w2n parent /\
placed_frame_buffer s parent /\holds(suspended_output parent rec)(memory s) /\
reserved_chain s bs tx msg fence first [(parent,previous)] /\full_packet s parent previous /\
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first /\log_above s parent fence.

Lemma history_arm_debit (s u v:S) bs pl rows n bo arr tx log buf msg fence first
child rec parent previous arm o:
history_arm_ready s bs pl rows n bo arr tx log buf msg fence first child rec parent previous ->
((arm=failed_message_arm \/arm=returned_message_arm) ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s) ->
return_bank s parent previous ->mapped u ->has_word u(strlit "child")child ->
state_frame u=state_frame(switch_parent s parent previous) ->
(arm=failed_message_arm \/arm=returned_message_arm \/arm=successful_create_result) ->
evaluate(arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
spendable v parent<=spendable s parent+spendable s child /\
((arm=failed_message_arm \/arm=returned_message_arm) ->
has_word u(strlit "out_start")(load_table(memory s)rec 72) ->
has_word u(strlit "out_size")(load_table(memory s)rec 80) ->o=None ->
selected_output_range v scratchStart(w2n previous)).
Proof.
intros (Handles & Stack & Ahead & Saved & Fr & Low & Gap & Buf & SO & Chain & Pk & Logs & Floor)
Joint Bank Mu Ch Frame Cases Arm Ok.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Above:w2n child+280<=w2n parent)by lia.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Iu:indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(parent_switch_index s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia) Saved Handles)). }
assert(Bu:placed_frame_buffer u parent).
{ apply(buffer_fields_transfer s u parent);[rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ eapply reserved_chain_frame;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)as Lu.
assert(Site:Qz1ae8.owned_success_layouts u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm Layout.
refine(protected_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Lu Fu hp old fresh warm Layout (fun _=>False) _ _ _ _ _).
- intros q Hit;left;now left.
- intros q [].
- intros l d k T U0 V0 W X q [].
- intros base len Seg q []. }
assert(BankU:return_bank u parent previous).
{ apply(return_bank_frame s u parent previous);[intros;unfold gas_cell;now rewrite Mem|exact Bank]. }
split.
2:{ intros Which Off Size Eq;subst o;exact(history_output_range s u v child parent previous rec arm bs pl rows n bo arr tx log buf msg fence first
(Joint Which) (proj1 Stack) Fr Low Gap Mu Ch Iu Bu SO View Above Site Off Size Which Arm Ahead Buf). }
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
replace (spendable s parent+spendable s child) with (spendable u parent+spendable u child)
by(unfold spendable,cell_nat,gas_cell;now rewrite Mem).
destruct Cases as[->|[->| ->]].
+ exact(history_failed_debit s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
(Joint (or_introl eq_refl)) (proj1 Stack) Fr Low Gap Mu Ch Iu Bu BankU Zero View Arm Ok Above).
+ exact(history_returned_debit u v child parent previous o cleanup_result bs pl rows n bo arr tx log buf msg fence first
Mu Fr Low Gap Above Ch Iu BankU (or_introl(conj eq_refl Zero)) Cu Pu Lu Fu Site Arm Ok).
+ rewrite create_success_structure in Arm.
exact(history_returned_debit u v child parent previous o create_success_tail bs pl rows n bo arr tx log buf msg fence first
Mu Fr Low Gap Above Ch Iu BankU (or_intror eq_refl) Cu Pu Lu Fu Site Arm Ok).
Qed.

Theorem history_message_debit (before s t:S) bs pl rows n bo arr tx log buf msg fence first
child rec parent previous kind message rest result:
return_parent before s child rec parent previous kind message rest ->
kind<>n2w 2 ->return_bank s parent previous ->mapped s ->
history_parked_entry bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_body,s)=(Some result,t) ->
spendable t parent<=spendable s parent+spendable s child.
Proof.
intros Head Kind Bank M Ready Flow Run.
pose proof Head as(C & L & _ & _ & _ & _ & Ahead & _ & _ & A & R & EnLink).
set(builder:=BuilderKeyBuffer buf)in *.
destruct Ready as(Joint & e & r & p0 & prev & k & m & Stack & Link &
Above & Saved & Fr & Low & Gap & Buf & SO & Chain & Pk & Reserve).
destruct(parked_log_fields s bs pl rows n bo arr tx log builder msg fence first p0 prev Fr Pk Chain Reserve)as(Logs & Floor).
pose proof Stack as(Ev0 & Cur0 & _);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & P16 & P40).
pose proof EnLink as(L0 & L8 & L16 & L40).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
rewrite L16 in P16;injection P16 as <-;rewrite L40 in P40;injection P40 as <-.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words s t child rec parent previous kind message result OK (proj1(proj2 Stack))(proj1 Stack) EnLink Kind Run)
as(u & last & At & Ev & Cur & Ch & Ki & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
set(Credit:=fun z:S=>spendable z parent<=spendable s parent+spendable s child).
assert(SizeP:w2n parent+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
change(Credit(state_frame t));rewrite <-End;change(Credit last).
refine(meter_message_dispatch parent previous Gap Credit _ finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
- intros x y Same;unfold Credit,spendable,cell_nat;rewrite !Same by(cbn;tauto);auto.
- intros p v o Which J Arm Ok.
destruct(history_arm_debit s u v bs pl rows n bo arr tx log buf msg fence first child rec parent previous p o
(conj (proj1 Joint)(conj Stack(conj Ahead(conj Saved(conj Fr(conj Low(conj Gap(conj Buf(conj SO(conj Chain(conj Pk(conj Logs Floor))))))))))))
(fun _=>Joint) Bank Mu Ch Frame ltac:(tauto) Arm Ok)as(Pay & Range).
exact(conj Pay (Range Which Off Size)).
Qed.
End Qz3247.

Module Qz3248.
Import Qz162.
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
Import Qz3057 Qz21c2 Qz2467 Qz2503 Qz2468 Qz1a59 Qz2506 Qz2922 Qzdb Qz3 Qz1 Qz34d Qz46 Qze5 Qz1b0c Qzd8a Qz17 Qz7e Qz51 Qz1a74 Qz3066 Qz1b90 Qz1b0a Qz1a51 Qz5 Qz67b Qzde9 Qz189c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qz2463 Qz2465 Qz9ff.
Import Qz2e8a Qz256b.
Import ListNotations.

Definition history_deposit_frame (en mid:T) child (rec parent prev:word 64) rest bs tx msg fence first:=
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory en a) /\
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)k=FLOOKUP(globals en)k) /\
preserves_regions en mid bs tx msg fence first /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->parked_words en mid p).

Definition history_publication_frame (en mid:T) child (rec:word 64) message bs tx msg fence first (frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached Qz34d.finish_body en (function_body guestFn_set_code)x ->
table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) ->mapped x ->active_child x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=FLOOKUP(globals en)(strlit "frame_mem_ptr") ->
FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") ->
FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") ->
gas_cell x child 160=panSem.Word(n2w 0) ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->has_word x(strlit "addr")key ->
gas_cell x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
preserves_reservations en x bs tx msg fence first ->caller_table_links x ->payment_code_target bs tx msg fence first x ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
memory_globals mid=memory_globals y ->memaddrs mid=memaddrs y ->be mid=be y ->
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory y a=memory x a) /\
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
preserves_regions x y bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment en p b len ->
forall a,contained_word b len a ->memory y a=memory x a).

Lemma history_returned_frame (en mid:T) child (rec parent prev:word 64) rest message bs tx msg fence first:
scratchStart<=w2n rec ->mapped en ->active_child en child ->frame_record child ->
reserved_chain en bs tx msg fence first ((parent,prev)::rest) ->caller_table_links en ->
returned_deposit en en mid child message ->
(exists target,gas_cell en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\reserved_address_key en bs tx msg fence first target) ->
history_publication_frame en mid child rec message bs tx msg fence first ((parent,prev)::rest) ->
history_deposit_frame en mid child rec parent prev rest bs tx msg fence first.
Proof.
intros Low M A Fr (owns & R & Seg) Links Ret (target & Read & Above0 & Held) Publish.
pose proof R as(hp & os & fs & ws & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(returned_setter en en mid child message hp M A H Cap Ret)
as(c & x & y & rv & len & key & At & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }

assert(Pass:preserves_reservations en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(reserved_tables_across_fresh_region en x bs tx msg fence first _ _ Q Q
(fun _ _ I=>or_introl I) Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32).
{ intro Above;unfold gas_cell;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite (frame_slot_offset child i) in Eq by lia;lia. }
assert(Tgt:payment_code_target bs tx msg fence first x).
{ rewrite (Msg Above0),Read in Cell;injection Cell as ->.
destruct(payment_reserved_query en bs tx msg fence first key Held)as(wide & T & Query).
exists key,wide;exact(conj Addr(conj(Pass wide T)Query)). }
destruct(Publish x y rv hp len key At Step Mx Ax (proj2 Safe (strlit "scratch_ptr") ltac:(cbn;tauto))
(proj2 Safe (strlit "frame_mem_ptr") ltac:(cbn;tauto))
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity) Zero Code Len Addr Cell Msg Small Bound Pass
(payment_runtime_frame en x bs tx msg fence first owns _ _ R Step Links) Tgt Body MG D B)
as(Wy & Ky & Reg & Park).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split;[intros q Above Off;rewrite Mem,(Wy q Above Off);apply(proj1 Safe);[lia|exact Off]|].
split;[intros k I;rewrite Glb,(Ky k I);exact(proj2 Safe k I)|].
split.
- intros Q Tq;destruct(Reg Q (Pass Q Tq))as(Q1 & R1 & Sub).
exists Q1;split;[|exact Sub].
exact(runtime_tables_heap_frame y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb) ltac:(intros;now rewrite Mem)).
- intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _ (proj1(Seg p r I b len0 Part)))as(_ & _ & End).
destruct Cell0;lia.
Qed.
End Qz3248.

Module Qz3249.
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
Import Qz2754 Qz2755 Qz245e Qz246c Qz24f2 Qz2304 Qz1f4e Qz13e7 Qzd62 Qzdb Qz34d Qz1b09 Qzd8a Qz113c Qz11f8 Qz17 Qz1208 Qz2053 Qz47a Qz1ae8 Qz1af8 Qz50 Qz30ea Qz30eb Qz13e8 Qz1b90 Qz5 Qze5f Qz2cd Qz2d4 Qz1197.
Import Qz30e9 Qz3246.
Import Qz2bc Qz2be.
Import Qz47f Qz487 Qze5 Qz151 Qz1 Qz843 Qz11f1 Qz1ad0 Qzef9 Qz39b Qz1218 Qz488 Qz2328 Qz2763 Qz2756.
Import Qz7e Qz3247 Qz245f Qz44f Qz3072 Qz946 Qz2ff.
Import Qz2014 Qz2468 Qz2465 Qz1a59 Qz1f4f Qz1a6b Qzf0a Qz46 Qzd6b Qz150 Qz3244 Qz304b Qz1b0a.
Import Qz3248 Qz3066 Qz3069 Qz2397 Qz304c Qz2463.
Import Qz9ec Qz189c Qz11d3 Qz3060 Qz2ea9 Qz6b0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition deposit_reads (s mid:S) bs tx msg child :=
replay_extension s mid bs tx msg \/
(gas_cell mid child 160=panSem.Word(n2w 0) /\caller_table_links mid /\w2n(block_key_address bs)+59<=w2n tx).

Definition history_deposit_effect (s:S) bs tx msg fence first child rec parent prev message cut :=
forall sn mid,reached Qz34d.finish_body s creation_finish_prefix sn ->
state_frame sn=state_frame s ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->cut<=clock mid ->
history_deposit_frame s mid child rec parent prev [] bs tx msg fence first /\
deposit_reads s mid bs tx msg child /\
spendable mid parent+spendable mid child<=spendable s parent+spendable s child.

Definition history_deposit_credit (s:S) bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut :=
forall sn mid,reached Qz34d.finish_body s creation_finish_prefix sn ->
state_frame sn=state_frame s ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->cut<=clock mid ->
gas_cell mid rec 8=panSem.Word prev /\return_bank mid parent prev /\
(gas_cell mid child 160<>panSem.Word(n2w 0) ->joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first mid) /\
history_arm_ready mid bs pl rows n bo arr tx log buf msg fence first child rec parent prev /\
spendable mid parent+spendable mid child<=spendable s parent+spendable s child.

Lemma history_deposit_rejoin (before s:S) bs pl rows n bo arr tx log buf msg fence first
child rec parent prev message rest cut:
return_parent before s child rec parent prev (n2w 2) message rest ->mapped s ->return_bank s parent prev ->
history_parked_entry bs pl rows n bo arr tx log buf msg fence first s ->
history_deposit_effect s bs tx msg fence first child rec parent prev message cut ->
history_deposit_credit s bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut.
Proof.
intros (_ & _ & _ & Fc & Rlo & Rhi & Ahead & _ & _ & A & R & EnLink) M Bank
(Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Buf & SO & Chain & Full & Log)
Effect sn mid Path Eq Knd Ch Msg Body Time.
destruct(Effect sn mid Path Eq Knd Ch Msg Body Time)as((Keep & Keys & Regions & Park) & Replay & Paid).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
pose proof(regions_to_reserved s mid bs tx msg fence first Regions)as Pres.
destruct(deposit_prefix_growth s sn mid M Eq Body)as(D & Mono).
assert(Packets:forall p r,List.In(p,r)[(parent,prev)] ->
frame_record p /\w2n child+280<=w2n r /\full_packet s p r).
{ intros p r [Hit|[]];injection Hit as <- <-;auto. }
destruct(deposit_packet_frame s mid child parent prev [] bs tx msg fence first Packets
(deposit_high_from_record s mid child rec Fc ltac:(lia) Keep Keys) D Mono Regions Park)
as((_ & (_ & _ & K & _) & _) & _).
assert(Dim64:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Field:forall i,List.In i [8;16;24;32;40;168;176;232] ->
memory mid(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;destruct Fc as(L & H & _).
assert(B:i<=232)by(cbn in I;lia).
apply Keep;[rewrite frame_slot_offset by lia;lia|].
intros j J Q;apply(f_equal w2n)in Q;cbn in I,J;rewrite !frame_slot_offset in Q by lia;lia. }
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a ltac:(lia)(recovery_away child a Fc(or_intror L)))).
assert(St:startup_stack mid child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- destruct Pl as(base & sp & cap & fp & top & W);exists base,sp,cap,fp,top;unfold gas_cell in W|-*.
rewrite(Field 8),(Field 16),(Field 232) by(cbn;tauto).
rewrite(Keys(strlit "scratch_ptr")), (Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W. }
set(builder:=BuilderKeyBuffer buf)in *.
assert(Both:lookup_handles mid bs pl rows n bo arr tx log builder msg fence first /\
(gas_cell mid child 160<>panSem.Word(n2w 0) ->joint_live bs pl rows n bo arr tx log builder msg fence first mid)).
{ destruct Replay as[Replay|(Flag & Caller & Limit)].
2:{ pose proof(Pres (message_table_regions bs pl rows n bo arr tx log builder fence first) (proj1(proj1(proj1 Joint))))as Tables.
split;[|intros NZ;exact(False_rect _ (NZ Flag))].
split;[exact(receipt_lookup_indexes mid _ _ _ _ _ _ _ _ _ _ _ _ Tables Caller Limit)|split].
- exact(runtime_handle_order mid bs pl rows n bo arr tx log builder msg fence first Tables (Build_record_table 152 20 24 4)(or_introl eq_refl)).
- exact(runtime_handle_order mid bs pl rows n bo arr tx log builder msg fence first Tables (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }
destruct(Replay(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:joint_live bs pl rows n bo arr tx log builder msg fence first mid).
{ refine(rejoin_history_reads mid child rec bs pl rows n bo arr tx log builder msg fence first
(Pres (message_table_regions bs pl rows n bo arr tx log builder fence first) (proj1(proj1(proj1 Joint))))
Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-.
unfold placed_frame_buffer,load_table in B|-*.
rewrite(Field 24),(Field 32),(Field 40) by(cbn;tauto).
rewrite Keys by(cbn;tauto);exact B.
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-.
unfold child_message_links,load_table in Links|-*;unfold gas_cell in Cells.
rewrite(Field 168),(Field 176)by(cbn;tauto);rewrite !Cells by auto;exact Links. }
exact(conj(proj1 Jm)(fun _=>Jm)). }
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
assert(Rec:forall i,i<=80 ->gas_cell mid rec i=gas_cell s rec i).
{ intros i I;unfold gas_cell;apply Keep.
- destruct Fc as(_ & Roof & _);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia.
- apply(recovery_away child _ Fc);left;destruct Fc as(_ & Roof & _).
assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
assert(Out:holds(suspended_output parent rec)(memory mid)).
{ refine(holds_local _ _ _ _ SO);intros a [(i & I & ->)|(i & I & ->)].
- apply Slot;cbn in I;lia.
- apply Rec;cbn in I;lia. }
assert(Pack:reserved_chain mid bs tx msg fence first [(parent,prev)] /\full_packet mid parent prev /\
reserved_log mid bs tx msg fence first parent).
{ destruct Chain as(owns & R0 & Seg).
split.
- exists owns;split;[exact(Pres owns R0)|].
intros q u [Hit|[]] b len T;injection Hit as <- <-.
exact(Seg parent prev (or_introl eq_refl)b len(relocated_back s mid parent prev b len Full K T)).
- split;[exact(full_packet_frame s mid parent prev Full D Mono K)|].
intros l data cap Pub Data Cap Small Heap.
destruct Full as(tab & keys & nodes & ord & max & size & stride & Tab & _).
assert(P:gas_cell s parent 88=panSem.Word l).
{ rewrite <-Pub;unfold gas_cell;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i [0;8;16] ->gas_cell mid l i=gas_cell s l i).
{ intros i I;unfold gas_cell;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
destruct(Log l data cap P Data Cap Small Heap)as(B & X & T & O).
split;[exact B|exists X;exact(conj(Pres X T)O)].
}
destruct Pack as(Cm & Pm & Lm).
destruct(parked_log_fields mid bs pl rows n bo arr tx log builder msg fence first parent prev Fr Pm Cm Lm)as(Own & Floor).
split;[rewrite Rec by lia;exact L8|].
split;[apply(return_bank_frame s mid parent prev);[intros i I;apply Slot;cbn in I;lia|exact Bank]|].
split;[exact(proj2 Both)|split;[|exact Paid]].
refine(conj (proj1 Both)(conj St(conj Ahead(conj Placed(conj Fr(conj Low(conj Gap(conj _ (conj Out(conj Cm(conj Pm(conj Own Floor)))))))))))).
unfold placed_frame_buffer,load_table in Buf|-*;unfold gas_cell in Slot.
rewrite(Slot 24),(Slot 32),(Slot 40)by lia;rewrite Keys by(cbn;tauto);exact Buf.
Qed.

Theorem history_creation_return (before s t:S) bs pl rows n bo arr tx log buf msg fence first
child rec parent prev message rest result cut:
return_parent before s child rec parent prev (n2w 2) message rest ->mapped s ->
history_deposit_credit s bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz34d.finish_body,s)=(Some result,t) ->cut<=clock t ->
spendable t parent<=spendable s parent+spendable s child.
Proof.
intros (_ & _ & _ & _ & _ & _ & _ & Fr & Gap & A & C & Link) M Deposit Flow Run Time.
destruct(creation_cut s t child rec parent prev message result (proj1 M) Flow C A Link Run)
as(sn & mid & Path & Eq & K & Ch & Msg & Body & Resume).
destruct(Deposit sn mid Path Eq K Ch Msg Body
(N.le_trans _ _ _ Time (reached_subrun_clock _ _ _ _ _ _ _ _ Path Run Body)))
as(Slot & Bank & Joint & Ready & Paid).
destruct(Resume Slot)as(u & last & Visit & Ev & Cur & Name & Kind & _ & Switch & Dispatch & End & _).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Visit).
pose proof Ready as(_ & (_ & _ & (empty & Empty) & _) & _).
pose proof(pop_switched_empty mid u parent prev empty Switch Empty)as Eu.
set(Credit:=fun z:S=>spendable z parent<=spendable mid parent+spendable mid child).
assert(Frame:forall x y:S,(forall i,List.In i [32;64;192] ->gas_cell y parent i=gas_cell x parent i) ->
Credit x ->Credit y).
{ intros x y Same;unfold Credit,spendable,cell_nat;rewrite !Same by(cbn;tauto);auto. }
refine(N.le_trans _ _ _ _ Paid).
change(Credit(state_frame t));rewrite <-End;change(Credit last).
destruct(classic(gas_cell u child 160=panSem.Word(n2w 0)))as[Flag|Flag].
- refine(meter_normal_creation parent prev Gap Credit Frame u last child empty result Mu Kind Name Eu Flag Fr Ev _ Flow Dispatch).
intros x y o Same Child _ Arm Ok.
exact(proj1(history_arm_debit mid x y bs pl rows n bo arr tx log buf msg fence first child rec parent prev successful_create_result o
Ready ltac:(intros [H|H];discriminate H) Bank ltac:(change(mapped(state_frame x));now rewrite Same) Child (eq_trans Same Switch)
(or_intror(or_intror eq_refl)) Arm Ok)).
- refine(meter_failed_creation parent prev Gap Credit Frame u last child empty result Mu Kind Name Eu Flag Fr Ev _ Flow Dispatch).
intros x y o Same Child Arm Ok.
exact(proj1(history_arm_debit mid x y bs pl rows n bo arr tx log buf msg fence first child rec parent prev failed_message_arm o
Ready (fun _=>Joint ltac:(unfold gas_cell in Flag|-*;rewrite(f_equal memory Switch:memory u=memory mid)in Flag;exact Flag)) Bank ltac:(change(mapped(state_frame x));now rewrite Same) Child (eq_trans Same Switch)
(or_introl eq_refl) Arm Ok)).
Qed.
End Qz3249.

Module Qz324a.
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
Import Qzd6b Qz1b68 Qz1c53 Qz2751 Qz292c Qz292d Qz1f55 Qzd62 Qzdb Qz455 Qz1 Qz18f8 Qz13d6 Qz44f Qz34d Qz150 Qze5 Qz1b09 Qz2e3 Qzd8a Qz45b Qz17 Qz13a3 Qz1c51 Qz7e Qz50 Qz3241 Qz3243 Qz30e7 Qz2ea6 Qz306d Qz307a Qz306c Qz2ea8 Qz3054 Qz3081 Qz30ee Qz30ef Qz96b Qz1b90 Qzf0b Qz5 Qz2cd Qz96c Qz1b08 Qz189c Qz4b.
Import Qz1c54 Qzedb.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qz21c2 Qz46 Qz3069.

Import Qz3248.

Import Qz18a0 Qz21eb Qz1924 Qz1a6b Qz44f Qz191e Qz1a7e Qz307a Qz1a7f Qz162.

Import Qzf0b Qz67b.

Import Qz2464 Qz2463 Qz1a7d Qz2465 Qz2468 Qz1a59 Qz2922 Qzd62 Qzf0a Qzdb Qz3 Qz1 Qz1a6f Qz18f8 Qz2462 Qz48c Qz486 Qz1733 Qze5 Qzd8a Qz324 Qz260 Qz17 Qz50 Qz3066 Qz3079 Qz307b Qz1b90 Qz1b0a Qz1684 Qz5 Qz189c.
Import Qz307d Qz2466 Qz2467.

Lemma history_replay_words (origin x y:T) bs pl rows n bo arr tx log buf msg fence first floor (frames:list(word 64*word 64)):
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
forall address,rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first ->
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->journal_separated x tx log b len) ->
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->owns b len) ->
(exists e last,state_frame e=state_frame x /\witer journal_guard journal_body e last /\state_frame y=state_frame last) ->
epilogue_protected x y /\preserves_reservations x y bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->
forall q,contained_word b len q ->memory y q=memory x q).
Proof.
intros M Links Bounds address Live Sep Res (e & last & Xe & W & Ye).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Xe).
pose proof(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Xe Links) Bounds Le W)as(_ & _ & High & Move & Groups).
split;[exact(epilogue_trans x e y (epilogue_frame x e Xe)(epilogue_trans e last y High (epilogue_frame last y Ye)))
|split].
- intros O U.
exact(preserve_reservations_frame last y _ _ _ _ _ Ye O (Move O (preserve_reservations_frame x e _ _ _ _ _ Xe O U))).
- exact(replay_parked_words origin x e last y bs pl rows n bo arr tx log buf address msg fence first frames
Xe Ye Live Res Groups Sep).
Qed.

Lemma history_failed_frame (x sn y:T) child (rec parent prev:word 64) rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->scratchStart<=w2n rec ->caller_table_links x ->
creation_journal_bounds bs tx log bo arr floor ->
reserved_chain x bs tx msg fence first ((parent,prev)::rest) ->
parked_journal x ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first ->
state_frame sn=state_frame x ->has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->
gas_cell x child 160<>panSem.Word(n2w 0) ->evaluate(creation_finish_prefix,sn)=(None,y) ->
history_deposit_frame x y child rec parent prev rest bs tx msg fence first.
Proof.
intros M Low Links Bounds (owns & R & Seg) ((address & Live) & Sep) Eq K C NZ Run.
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
assert(Err:gas_cell sn child 160<>panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(failed_replay_path sn y child Ms K C Err Run)as(e & last & Fe & W & Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct(history_replay_words x x y bs pl rows n bo arr tx log buf msg fence first floor ((parent,prev)::rest)
M Links Bounds address Live Sep
(ex_intro _ owns (conj R (fun p r I b len Part=>proj1(Seg p r I b len Part))))
(ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye)))))as((Words & Keys & _) & Move & Park).
split;[intros q Q _;apply Words;change(w2n heap_limit)with scratchStart;lia|].
split;[exact Keys|split;[intros O U;exists O;split;[exact(Move O U)|intros;assumption]|exact Park]].
Qed.

Theorem history_caught_frame (s en z h last t:T) child (rec parent prev:word 64) rest err empty bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
scratchStart<=w2n rec ->reserved_chain s bs tx msg fence first ((parent,prev)::rest) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
parked_journal s ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first ->
history_deposit_frame s t child rec parent prev rest bs tx msg fence first.
Proof.
intros M Fr Act Empty Links Bounds Low (owns & R & Seg) Pre Run Caught Err Handler End ((address & Live) & Sep).
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
destruct(recovery_held s h child bs tx msg fence first owns Fr Fee R)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).

destruct(recovery_seed s h child bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first floor
Fr Fee Bounds Live)as(L & MoveSep).
destruct(history_replay_words s h u bs pl rows n bo arr tx log buf msg fence first floor ((parent,prev)::rest)
Mh (Lh Links) Bounds address L (fun p r I b len Part=>MoveSep b len(Sep p r I b len Part))
(ex_intro _ owns (conj Rh (fun p r I b len Part=>proj1(Seg p r I b len Part))))
(handler_replay_path h u Mh Restore))as(High & Move & Park).
pose proof(mapped_preserved _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:active_child u child)by(unfold active_child;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:has_word u(strlit "err")err)by(unfold has_word;rewrite(frame_slot_sound _ failed_create_restore eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }

destruct(recovery_held u t child bs tx msg fence first owns Fr Change (Move owns Rh))as(_ & Final & _ & Ct).
destruct(recovery_sandwich s h u t child Fee High Change)as(Words & K0).
split;[intros q Q;apply Words;change(w2n heap_limit)with scratchStart;lia|].
split;[exact K0|split].
- intros O Q;exists O;split;[|intros;assumption].
exact(proj1(recovery_held u t child bs tx msg fence first O Fr Change
(Move O(proj1(recovery_held s h child bs tx msg fence first O Fr Fee Q))))).
- intros p r I b len Part q Cell;pose proof(proj1(Seg p r I b len Part))as O.
now rewrite(Final b len O q Cell),(Park p r I b len Part q Cell),(First b len O q Cell).
Qed.

Import Qz2e8c Qz2e8b.
Theorem history_success_from_head (start x mid ep en z:T) child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower result:
payment_finish_frames en bs tx msg fence first ->caller_table_links en ->mapped x ->banked_buffer_head start x ->current_chain x child rec ((parent,prev)::rest) ->
payment_packet start bs tx msg fence first x ->
caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first x ((child,rec)::(parent,prev)::rest) ->
state_frame mid=state_frame x ->evaluate(Qz455.epilogue_call,mid)=(None,ep) ->
state_frame en=state_frame ep ->mapped en ->
runtime_tables_owning en bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
evaluate(Qz34d.finish_body,en)=(result,z) ->finish_or_error result ->
(forall message,frame_link en rec parent prev (n2w 2) message ->forall sn mid,reached Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->
Qz2467.returned_deposit en en mid child message ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->
reserved_chain en bs tx msg fence first ((parent,prev)::rest) ->
parked_journal en ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first ->
history_publication_frame en mid child rec message bs tx msg fence first ((parent,prev)::rest)) ->
history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros Frames LinksEn M Bank Chain (Full & Floor & Own & Order) Links Geo Storage Mid Call End Me Tables Cover Run Flow Create.
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.

pose proof(nested_records_above _ _ _ _ _ N parent prev (or_introl eq_refl))as(Above & Fr).
pose proof(proj1(proj1(proj1(nested_frame_geometry _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(nested_frame_geometry _ _ _ Sub)))). }
assert(Older:forall p r,List.In(p,r)rest ->frame_record p).
{ intros p r Old;exact(proj2(nested_records_above _ _ _ _ _ N p r (or_intror Old))). }
destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent prev (or_introl eq_refl))as Before.
assert(Ready:parked_journal x ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first).
{ destruct Storage as(_ & _ & _ & address & lo & prior & Low & State & Floor0 & Gap).
pose proof(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own)) child rec _ Chain)as All.
refine(registered_parked x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor0 _ _).
+ refine(reserved_chain_sub _ _ _ _ _ _ _ _ All _);intros p I;now right.
+ intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_ & p & r & I & Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]]. }
destruct(pop_epilogue_call start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia) Older Links Geo Mid Call End (fun _ _ _ _ _ _=>Ready))as(_ & _ & _ & _ & High & Transfer).
assert(Resources:pop_resources en parent prev rest bs tx msg fence first).
{ refine(parked_resources x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & MorePackets & _) & _) & _);exact MorePackets. }
pose proof Transfer as(_ & (D0 & G0 & W0 & _) & _).
pose proof(full_packet_frame x en parent prev Before D0 G0 W0)as Packet.
pose proof(child_has_parked_bank start x child rec parent prev rest (proj1 Full) Chain)as Bk.
assert(Keep:forall i,i<=232 ->gas_cell en parent i=gas_cell x parent i).
{ intros i I;apply(proj1 High);change(w2n heap_limit)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Parked:placed_stack en parent).
{ refine(proj1(parked_stack_placement x en child parent prev rest (proj2(proj2(proj2(proj1 Ex))))
ltac:(lia) Bk _ _)).
- intros i I;apply Keep;cbn in I;lia.
- intros key I;apply(proj1(proj2 High));cbn in I|-*;tauto. }
pose proof(proj1(epilogue_chain start x en child rec _ Bank Chain (executing_stack_floor _ _ _ Ex) High))as Ce.
destruct(proj1 Ex)as(_ & _ & (empty & Empty) & _).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
pose proof(proj1(proj1(nested_frame_geometry _ _ _ N)))as Fc.
refine(history_success_from_run en z child rec parent prev rest bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet bytes owns lower result Me Ce (ex_intro _ empty WordEn) Fc ltac:(lia)
Parked Packet Resources Tables Cover Run Flow _).
intros message Link sn t Path Frame Kind Kid Msg Pre.
assert(Journal:parked_journal en ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first).
{ refine(parked_journal_end x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ Packets Links Geo Mid Call End Ready).
intros p q [Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)]. }
assert(Done:history_deposit_frame en t child rec parent prev rest bs tx msg fence first).
{ destruct(classical_dec(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
- assert(Z:gas_cell sn child 160=panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Frame:memory sn=memory en)).
destruct(deposit_frames Qz34d.finish_body en sn t child message Path (proj1 Me) Kind Kid Msg Z Pre)
as(d & done & At & Kid0 & Name & F & Branch).
destruct Branch as[(rv & Body & Last)|(err & h & last & Body & Hit & Err & Caught & Handler & Last)].
+ assert(Ret:Qz2467.returned_deposit en en t child message).
{ split;[exact Zero|exists d,done,rv;exact(conj At(conj Kid0(conj Name(conj(eq_trans F Frame)(conj Body Last))))) ]. }
pose proof(proj1(proj2 Ex))as(base & cap & top & _ & _ & Cursor & Limit & _).
refine(history_returned_frame en t child rec parent prev rest message bs tx msg fence first
(executing_stack_floor _ _ _ Ex) Me (proj1 Ce) Fc (proj1 Resources) LinksEn Ret _ _).
{ destruct Frames as(kid & slot & par & Active & Current & _ & _ & _ & kind & pm & Tag & Msg0 & Target).
unfold active_child in Active;rewrite (proj1 Ce) in Active;injection Active as <-.
rewrite (proj1(proj2 Ce)) in Current;injection Current as <-.
rewrite (proj1(proj2(proj2 Link))) in Tag;injection Tag as <-.
rewrite (proj2(proj2(proj2 Link))) in Msg0;injection Msg0 as <-.
exact(Target eq_refl Zero). }
refine(Create message Link sn t Path Frame Kind Kid Msg Pre Ret Fc (executing_stack_floor _ _ _ Ex)
(proj1(proj2(proj1(nested_frame_geometry _ _ _ N)))) _ (proj1 Resources) Journal).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Cursor|exact Limit].
+ exact(history_caught_frame en d done h last t child rec parent prev rest err empty bs pl rows n bo arr tx log buf msg fence first floor
Me Fc (proj1 Ce) WordEn LinksEn Geo (executing_stack_floor _ _ _ Ex) (proj1 Resources)
(eq_trans F Frame) Body Caught Err Handler Last Journal).
- exact(history_failed_frame en sn t child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Me (executing_stack_floor _ _ _ Ex) LinksEn Geo (proj1 Resources) Journal Frame Kind Kid Fail Pre). }
destruct Done as(Words & Keys & Pass & Park).
pose proof(proj1(proj2(proj1(nested_frame_geometry _ _ _ N))))as Gap.
pose proof(deposit_high_from_record en t child rec Fc ltac:(lia) Words Keys)as Protected.
destruct(deposit_prefix_growth en sn t Me Frame Pre)as(Dom & Grow).
split.
- rewrite <-(proj1(proj2 Link));unfold gas_cell.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
pose proof(proj1(proj2 Fc))as Roof.
apply Words;[rewrite frame_slot_offset by lia;lia|].
apply recovery_away;[exact Fc|left;rewrite frame_slot_offset by lia;lia].
- exact(conj Protected (deposit_packet_frame en t child parent prev rest bs tx msg fence first
(deposit_entry_packets x en root stack child rec parent prev rest bs tx msg fence first N Packets High Transfer)
Protected Dom Grow Pass Park)).
Qed.
End Qz324a.

Module Qz324b.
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
Import Qzd6b Qz18a0 Qz2464 Qz21eb Qz2466 Qz2467 Qz2463 Qz2759 Qz275a Qz2465 Qz2468 Qz1a59 Qz1a6b Qzd62 Qzdb Qz3 Qz1 Qz1a6f Qz18f8 Qz2462 Qz48c Qz486 Qz44f Qz34d Qz1733 Qz46 Qze5 Qz2f1 Qz2e3 Qzd8a Qz324 Qz260 Qz17 Qz2e4 Qz7e Qz50 Qz51 Qz3249 Qz3248 Qz324a Qz3245 Qz1a7e Qz2ea8 Qz3079 Qz307d Qz1b90 Qz1684 Qz5 Qz2cd Qz2d4 Qz189c.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma history_replay_effect (x y:T) bs pl rows n bo arr tx log buf msg fence first floor address:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first ->
(exists e last,state_frame e=state_frame x /\witer journal_guard journal_body e last /\state_frame y=state_frame last) ->
replay_extension x y bs tx msg /\epilogue_protected x y /\preserves_reservations x y bs tx msg fence first.
Proof.
intros M Links Bounds Live (e & last & Xe & W & Ye).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Xe).
pose proof(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
pose proof(caller_table_links_frame x e Xe Links)as L.
split.
- exact(replay_trans x e y bs tx msg (replay_frame x e bs tx msg Xe)
(replay_trans e last y bs tx msg
(history_undo_loop e last bs pl rows n bo arr tx log buf address msg fence first floor Me L Bounds Le W)
(replay_frame last y bs tx msg Ye))).
- destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me L Bounds Le W)as(_ & _ & High & Move & _).
split;[exact(epilogue_trans x e y (epilogue_frame x e Xe)(epilogue_trans e last y High (epilogue_frame last y Ye)))|].
intros O U.
exact(preserve_reservations_frame last y _ _ _ _ _ Ye O (Move O (preserve_reservations_frame x e _ _ _ _ _ Xe O U))).
Qed.

Lemma replay_balance (x y:T) child:
frame_record child ->epilogue_protected x y ->spendable y child=spendable x child.
Proof.
intros (L & Roof & _) (High & _).
change(w2n child+280<=2965299200)in Roof.
change(forall a,scratchStart<=w2n a ->memory y a=memory x a)in High.
unfold spendable,cell_nat,gas_cell;rewrite !High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.

Lemma history_failed_effect (x sn y:T) child (rec parent prev:word 64) rest bs pl rows n bo arr tx log buf msg fence first floor:
frame_record child ->mapped x ->scratchStart<=w2n rec ->caller_table_links x ->
creation_journal_bounds bs tx log bo arr floor ->
reserved_chain x bs tx msg fence first ((parent,prev)::rest) ->
parked_journal x ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first ->
state_frame sn=state_frame x ->has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->
gas_cell x child 160<>panSem.Word(n2w 0) ->evaluate(creation_finish_prefix,sn)=(None,y) ->
history_deposit_frame x y child rec parent prev rest bs tx msg fence first /\
replay_extension x y bs tx msg /\spendable y child<=spendable x child.
Proof.
intros Fr M Low Links Bounds Chain Park Eq K C NZ Run.
split;[exact(history_failed_frame x sn y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Low Links Bounds Chain Park Eq K C NZ Run)|].
destruct Park as((address & Live) & _).
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
assert(Err:gas_cell sn child 160<>panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(failed_replay_path sn y child Ms K C Err Run)as(e & last & Fe & W & Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct(history_replay_effect x y bs pl rows n bo arr tx log buf msg fence first floor address M Links Bounds Live
(ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye)))))as(Replay & High & _).
split;[exact Replay|rewrite(replay_balance x y child Fr High);reflexivity].
Qed.

Theorem history_caught_effect (s en z h last t:T) child (rec parent prev:word 64) rest tail err empty bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
scratchStart<=w2n rec ->reserved_chain s bs tx msg fence first ((parent,prev)::rest) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
parked_journal s ((parent,prev)::rest) bs pl rows n bo arr tx log buf msg fence first ->
current_chain s child rec tail ->separated_records child rec tail ->
history_deposit_frame s t child rec parent prev rest bs tx msg fence first /\
replay_extension s t bs tx msg /\spendable t child<=spendable s child.
Proof.
intros M Fr Act Empty Links Bounds Low Reserve Pre Run Caught Err Handler End Park Chain Geo.
split;[exact(history_caught_frame s en z h last t child rec parent prev rest err empty bs pl rows n bo arr tx log buf msg fence first floor
M Fr Act Empty Links Bounds Low Reserve Pre Run Caught Err Handler End Park)|].
destruct Reserve as(owns & Rt & Seg);destruct Park as((address & Live) & Sep).
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
destruct(recovery_held s h child bs tx msg fence first owns Fr Fee Rt)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).

destruct(recovery_seed s h child bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first floor
Fr Fee Bounds Live)as(L & MoveSep).
destruct(history_replay_effect h u bs pl rows n bo arr tx log buf msg fence first floor address
Mh (Lh Links) Bounds L (handler_replay_path h u Mh Restore))as(Replay & High & Move).
pose proof(mapped_preserved _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:active_child u child)by(unfold active_child;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:has_word u(strlit "err")err)by(unfold has_word;rewrite(frame_slot_sound _ failed_create_restore eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }

split.
{ set(builder:=BuilderKeyBuffer buf)in *.
pose proof Live as(_ & _ & _ & _ & _ & _ & _ & Tables & _).
destruct(recovery_resources s h bs pl rows n bo arr tx log builder msg fence first child Fr Fee Tables)
as(Pass & _ & FirstReplay).
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
destruct(recovery_resources u t bs pl rows n bo arr tx log builder msg fence first child Fr Change
(Move O (Pass O Tables)))as(_ & _ & FinalReplay).
exact(replay_trans s h t bs tx msg FirstReplay(replay_trans h u t bs tx msg Replay FinalReplay)). }
pose proof(recovery_credit u last child err empty Mu Fr Au Erru Eu Tail)as Deb.
pose proof(replay_balance h u child Fr High)as U.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Pre;exact M).
assert(Eq:memory_globals en=memory_globals s)by(change(memory_globals(state_frame en)=memory_globals(state_frame s));now rewrite Pre).
pose proof(proj1(same_memory_chain s en child rec tail Eq Chain))as Ce.
pose proof(raised_credit en z child rec tail _ Me Ce Geo Run)as R.
change(spendable(state_frame t)child<=spendable(state_frame s)child).
rewrite End,<-Pre.
change(spendable last child<=spendable en child).
change(spendable u child=spendable(state_frame h)child)in U;rewrite Caught in U.
change(spendable u child=spendable z child)in U;lia.
Qed.

Theorem deposit_effect_from_normal (s:T) bs pl rows n bo arr tx log buf msg fence first floor
child rec parent prev message tail empty cut:
mapped s ->frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
scratchStart<=w2n rec ->w2n child+280<=w2n parent ->frame_record parent ->
reserved_chain s bs tx msg fence first [(parent,prev)] ->
parked_journal s [(parent,prev)] bs pl rows n bo arr tx log buf msg fence first ->
current_chain s child rec tail ->separated_records child rec tail ->
(forall sn mid,reached Qz34d.finish_body s creation_finish_prefix sn ->
state_frame sn=state_frame s ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->cut<=clock mid ->
returned_deposit s s mid child message ->
history_deposit_frame s mid child rec parent prev [] bs tx msg fence first /\
deposit_reads s mid bs tx msg child /\spendable mid child<=spendable s child) ->
history_deposit_effect s bs tx msg fence first child rec parent prev message cut.
Proof.
intros M Fr Act Empty Links Bounds Low Above Fp Reserve Park Chain Geo Normal sn mid Path Eq K Ch Msg Run Time.
enough(Step:history_deposit_frame s mid child rec parent prev [] bs tx msg fence first /\
deposit_reads s mid bs tx msg child /\spendable mid child<=spendable s child).
{ destruct Step as(Frame & Replay & Pay);refine(conj Frame(conj Replay _)).
apply N.add_le_mono;[|exact Pay].
assert(Keep:forall i,i<=192 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i I;apply(proj1 Frame).
all:destruct Fp as(_ & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- destruct Geo as(_ & Gap & _);rewrite frame_slot_offset by lia;lia.
- apply(recovery_away child _ Fr);right;rewrite frame_slot_offset by lia;lia. }
unfold spendable,cell_nat;rewrite !Keep by lia;reflexivity. }
destruct(classic(gas_cell s child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ destruct(history_failed_effect s sn mid child rec parent prev [] bs pl rows n bo arr tx log buf msg fence first floor
Fr M Low Links Bounds Reserve Park Eq K Ch Fail Run)as(F & Re & P);exact(conj F(conj (or_introl Re) P)). }
assert(Z:gas_cell sn child 160=panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Eq:memory sn=memory s)).
destruct(deposit_frames _ _ _ _ _ _ Path (proj1 M) K Ch Msg Z Run)
as(d & done & Site & C & N & Same & [(rv & Body & End)|(err & h & last & Body & _ & Err & H & Handler & End)]).
- apply(Normal sn mid Path Eq K Ch Msg Run Time);split;[exact Zero|].
exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Body End))))).
- destruct(history_caught_effect s d done h last mid child rec parent prev [] tail err empty bs pl rows n bo arr tx log buf msg fence first floor
M Fr Act Empty Links Bounds Low Reserve (eq_trans Same Eq) Body H Err Handler End Park Chain Geo)as(F & Re & P);exact(conj F(conj (or_introl Re) P)).
Qed.
End Qz324b.

Module Qz324c.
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
Import Qzd6b Qz21c2 Qz2765 Qz2467 Qz2751 Qz2503 Qz1a59 Qz1a6b Qz2397 Qz2304 Qz1f55 Qzd62 Qzdb Qz3 Qz1 Qz18f8 Qz44f Qz34d Qz46 Qze5 Qzd8a Qz17 Qz7e Qz50 Qz51 Qz3249 Qz324b Qz3246 Qz3248 Qz2e8a Qz2e8c Qz1a74 Qz2ea8 Qz1b90 Qz1b0a Qzd6c Qz1a51 Qz5 Qz67b Qz2cd Qz2d4 Qz256b Qz162 Qzde9 Qz189c Qz4b.
Import Qz9ec Qz3057.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition history_publication_effect (en mid:T) child (rec:word 64) message bs tx msg fence first (frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached Qz34d.finish_body en (function_body guestFn_set_code)x ->
table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) ->mapped x ->active_child x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=FLOOKUP(globals en)(strlit "frame_mem_ptr") ->
FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") ->
FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") ->
gas_cell x child 160=panSem.Word(n2w 0) ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->has_word x(strlit "addr")key ->
gas_cell x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
preserves_reservations en x bs tx msg fence first ->caller_table_links x ->payment_code_target bs tx msg fence first x ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
memory_globals mid=memory_globals y ->memaddrs mid=memaddrs y ->be mid=be y ->
(forall a,w2n rec<=w2n a ->memory y a=memory x a) /\
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
caller_table_links y /\w2n(block_key_address bs)+59<=w2n tx /\preserves_regions x y bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment en p b len ->
forall a,contained_word b len a ->memory y a=memory x a).

Lemma history_returned_effect (en mid:T) child (rec parent prev:word 64) rest message bs pl rows n bo arr tx log builder msg fence first:
w2n rec<=w2n child ->runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
scratchStart<=w2n rec ->mapped en ->active_child en child ->frame_record child ->
reserved_chain en bs tx msg fence first ((parent,prev)::rest) ->caller_table_links en ->
returned_deposit en en mid child message ->
(exists target,gas_cell en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\reserved_address_key en bs tx msg fence first target) ->
history_publication_effect en mid child rec message bs tx msg fence first ((parent,prev)::rest) ->
history_deposit_frame en mid child rec parent prev rest bs tx msg fence first /\
deposit_reads en mid bs tx msg child /\spendable mid child<=spendable en child.
Proof.
intros Ord Tables Low M A Fr (owns & R & Seg) Links Ret (target & Read & Above0 & Held) Publish.
pose proof R as(hp & os & fs & ws & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(returned_setter_credit en en mid child message hp Fr M A H Cap Ret)
as(c & x & y & rv & len & key & At & Debit & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }

destruct(install_resources en x bs pl rows n bo arr tx log builder msg fence first _ _ Step Tables)
as(Pass & _).
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32).
{ intro Above;unfold gas_cell;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite (frame_slot_offset child i) in Eq by lia;lia. }
assert(Tgt:payment_code_target bs tx msg fence first x).
{ rewrite (Msg Above0),Read in Cell;injection Cell as ->.
destruct(payment_reserved_query en bs tx msg fence first key Held)as(wide & T & Query).
exists key,wide;exact(conj Addr(conj(Pass wide T)Query)). }
destruct(Publish x y rv hp len key At Step Mx Ax (proj2 Safe (strlit "scratch_ptr") ltac:(cbn;tauto))
(proj2 Safe (strlit "frame_mem_ptr") ltac:(cbn;tauto))
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity) Zero Code Len Addr Cell Msg Small Bound Pass
(payment_runtime_frame en x bs tx msg fence first owns _ _ R Step Links) Tgt Body MG D B)
as(Wy & Ky & Caller & Limit & Reg & Park).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split.
2:{ split.
- right;split.
+ unfold gas_cell;rewrite Mem,Wy;[exact Zero|].
destruct Fr as(_ & Roof & _);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia.
+ exact(conj(caller_table_links_data y mid MG D B Caller)Limit).
- refine(N.le_trans _ _ _ _ Debit).
assert(Keep:forall i,i<=192 ->gas_cell mid child i=gas_cell x child i).
{ intros i I;unfold gas_cell;rewrite Mem;apply Wy.
destruct Fr as(_ & Roof & _);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
unfold spendable,cell_nat;rewrite !Keep by lia;reflexivity. }
split;[intros q Above Off;rewrite Mem,(Wy q Above);apply(proj1 Safe);[lia|exact Off]|].
split;[intros k I;rewrite Glb,(Ky k I);exact(proj2 Safe k I)|].
split.
- intros Q Tq;destruct(Reg Q (Pass Q Tq))as(Q1 & R1 & Sub).
exists Q1;split;[|exact Sub].
exact(runtime_tables_heap_frame y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb) ltac:(intros;now rewrite Mem)).
- intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _ (proj1(Seg p r I b len0 Part)))as(_ & _ & End).
destruct Cell0;lia.
Qed.

Lemma deposit_effect_at_finish (start x en:T) bs pl rows n bo arr tx log buf msg fence first floor
child rec parent prev message rest cut:
mapped en ->banked_buffer_head start x ->epilogue_protected x en ->
return_parent x en child rec parent prev (n2w 2) message rest ->
caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
history_parked_entry bs pl rows n bo arr tx log buf msg fence first en ->
parked_journal en [(parent,prev)] bs pl rows n bo arr tx log buf msg fence first ->
payment_finish_frames en bs tx msg fence first ->
(forall sn mid,reached Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->cut<=clock mid ->
returned_deposit en en mid child message ->
history_publication_effect en mid child rec message bs tx msg fence first [(parent,prev)]) ->
history_deposit_effect en bs tx msg fence first child rec parent prev message cut.
Proof.
intros Me Bank High (Chain & _ & _ & Fc & Low & Gap & Ahead & Fr & Room & A & R & Link) Links Geo
(Joint & ev & r & p & pr & k & m & Stack & Lk & Above & _ & _ & _ & _ & _ & _ & Reserve & _) Park Frames Create.
destruct(epilogue_chain start x en child rec _ Bank Chain Low High)as(Ce & Sep).
pose proof Stack as(Ev0 & Cur0 & (empty & Empty) & _);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Lk as(P0 & P8 & _).
pose proof Link as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
refine(deposit_effect_from_normal en bs pl rows n bo arr tx log buf msg fence first floor child rec parent prev message
_ empty cut Me Fc (proj1 Ce) Empty Links Geo Low Above Fr Reserve Park Ce Sep _).
intros sn mid Path Eq K Ch Msg Run Time Ret.
refine(history_returned_effect en mid child rec parent prev [] message bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
ltac:(lia) (proj1(proj1(proj1 Joint))) Low Me (proj1 Ce) Fc Reserve Links Ret _ (Create sn mid Path Eq K Ch Msg Run Time Ret)).
pose proof(proj1 Ret)as Zero.
destruct Frames as(kid & slot & par & Active & Current & _ & _ & _ & kind & pm & Tag & Msg0 & Target).
unfold active_child in Active;rewrite (proj1 Ce) in Active;injection Active as <-.
rewrite (proj1(proj2 Ce)) in Current;injection Current as <-.
rewrite (proj1(proj2(proj2 Link))) in Tag;injection Tag as <-.
rewrite (proj2(proj2(proj2 Link))) in Msg0;injection Msg0 as <-.
exact(Target eq_refl Zero).
Qed.
End Qz324c.

Module Qz324d.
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
Import Qzd6b Qz18a0 Qz1a64 Qz13e7 Qzd62 Qzdb Qz3 Qz1 Qz18f8 Qzd68 Qzd57 Qzdd9 Qz17 Qz2ff Qzd63 Qz7e Qzefa Qz1a6c Qz1a74 Qz1a73 Qz18a4 Qz18f0 Qz18a9 Qz2d83 Qz18bb Qz17a3 Qzd6c Qz67b Qz6b0 Qz162 Qzde9 Qz889 Qz189c.
Open Scope N_scope.

Import alignment.
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem payment_mutable_jdel {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->reg s ->
evaluate(del,s)=(Some(panSem.Return rv),t) ->
caller_table_links s ->reg t /\caller_table_links t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg M Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Room Spec Mut Slot Tab Key R Run Links.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Ali & Max & BL & TL & MF & Ff & Fh & Gbs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len B;apply Base;now left).
assert(Tables:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exact(runtime_table_restriction s bs tx msg fence first owns _ Cover (proj1 R))).
destruct(runtime_jdel_prepares_table_delete_frame_named del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia) J Cap Tab Key(reached_root _ _)Run)
as[Early|(en & last & v & At & Del & Frame & _ & Arg & _ & Fields & _ & hp & top & H & Next & Al & Span & Bs & Txs & Acc & Ix & Dom & Byte & Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R (Base _ _ (or_intror(conj eq_refl eq_refl))) Room Fr _ _);now rewrite Gl|split;[exact(payment_runtime_frame s t bs tx msg fence first owns h h (proj1 R) Fr Links)|intros;now rewrite Mem]].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
assert(Older:journal_older_frame s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log journal_bytes)by(apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm [<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 (proj1 R) H Next
(proj1 Span) ltac:(right;split;lia) (or_introl Own) Bs Txs Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
intros a _ FitA Away;apply Older;lia. }
assert(Link:linked_transaction_target en dst).
{ intros hp0 row Heap Eq Ready.
rewrite <-Bs in Gbs;rewrite <-Txs in Ts.
destruct(proj1(proj2(L bs tx Gbs Ts)) spec Spec)as(h0 & other & Heap0 & Cell & Live).
unfold heap_ptr_at in Heap,Heap0;rewrite Heap in Heap0;injection Heap0 as <-.
assert(E:row=other)by(apply(reusable_address_unique en hp0 hp0 row other Ready (proj1 Live));congruence).
subst row;exact(proj2 Live). }
destruct(registered_mutable_delete en last bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns spec dst v Cover (proj1 Ren)(proj2 Ren)
Spec Mut Field (path_mapped _ _ _ _ M At) Arg Del)as(G & C & Words).
+ intros _ h0 row H0 ((_ & Sel) & _) Ready;exact(Link _ row H0 ltac:(congruence) Ready).
+ split;[exact(registered_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
split.
{ apply(caller_table_links_frame last t Frame).
exact(payment_runtime_delete en last bs tx msg fence first owns spec dst v (proj1 Ren)
ltac:(apply Base;left;left;left;left;auto) ltac:(apply Base;left;left;right;auto)
L Spec Field (path_mapped _ _ _ _ M At) Arg Del). }
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_ & _ & Hi);destruct Cell;lia|exact Away].
Qed.
End Qz324d.

Module Qz324e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdf9 Qz66d Qzd62 Qz3 Qz17ad Qz1 Qzd68 Qz320 Qz17 Qz2ff Qz7e Qz1eab Qz1a7a Qz18a4 Qz5 Qz67b Qz9ec Qz6b0 Qz889 Qz189c.
Open Scope N_scope.
Local Abbreviation destroy := (function_body guestFn_destroy_storage).
Local Abbreviation mark := (function_body guestFn_htab_set).

Lemma reached_mark_key {F}(en s:state 64 F) key:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+52<=dimword 64 ->reached destroy en mark s ->has_word s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.Qz17ad.storage_clear_set_checked as(Decl & Parents & Root & Off & Mark & _).
destruct(reached_incoming ProofBatch0074.Qz17ad.set_entry (fun _=>false) ProofBatch0074.Qz17ad.is_set
Decl Parents destroy en s mark M Root Off At Mark)
as(p & u & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(clear_storage_mark_entry_key en u p args key ls rt M Buf Fit Path Called Entry).
Qed.

Theorem payment_storage_mark {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let key:=block_key_address bs in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->(forall b len,base b len ->owns b len) ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->
caller_table_links s ->caller_table_links t.
Proof.
intros key base reg M Cover Name At Init Run Links.
assert(Own:owns key 64)by(apply Cover;left;left;apply Qzdf9.active_key_region).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds key 64 Own)as(_ & _ & Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(clear_storage_set_operands en s tx (proj1 M) At Ts)as(dst & k & _ & Cell & T & K & V).
pose proof(reached_mark_key en s key (proj1 M) Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
refine(payment_runtime_set s t bs tx msg fence first owns false spec dst key (n2w 1) ret (proj1 Init)
ltac:(apply Cover;left;left;left;left;auto) ltac:(apply Cover;left;left;right;auto)
Links ltac:(intro E;discriminate E) _ Cell (path_mapped _ _ _ _ M At) T Key V Fit _ Run).
- unfold tx_rows;cbn[List.In];tauto.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j & J & ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address key 52 j Fit J).
pose proof(N.div_mod (w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod (w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n key+j)8 ltac:(discriminate));lia.
Qed.
End Qz324e.

Module Qz324f.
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
Import panLang.
Import Qzd6b Qzdf9 Qz18a0 Qz1502 Qzd62 Qzdb Qz3 Qz17a7 Qz18f8 Qzd68 Qz17e Qz46 Qz17 Qz2d82 Qz2ff Qz9ff Qz50 Qz1a74 Qz324d Qz1a73 Qz324e Qz18a4 Qz2d85 Qz18a9 Qz2d86 Qz67b Qz9ec Qz6b0 Qz162 Qzde9 Qz889 Qz18f4 Qz189c.
Import Qz1e71 Qz1ea6 Qzf0b Qz18bb Qz4b.
Open Scope N_scope.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).

Local Abbreviation mark:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem history_clear_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
let key:=block_key_address bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->
forall watch,((exists region size,owns region size /\contained_word region size watch /\w2n arr+128<=w2n region) \/
scratchStart<=w2n watch) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->(reg t /\caller_table_links t) /\memory t watch=memory en watch.
Proof.
intros base reg key Map Base Room (J & Cap) Geo Buf End watch Watch Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qzdf9.active_key_region).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
assert(Above:w2n arr+128<=w2n watch).
{ destruct Watch as[(region & size & _ & (LoW & _) & L0)|H];[lia|change(w2n h<=scratchStart)in Max;lia]. }
set(P:=fun s:state 64 F=>reg s /\caller_table_links s /\gas_cell s tx 32=gas_cell en tx 32 /\memory s watch=memory en watch).
enough(Result:P t)by(destruct Result as(A0 & B0 & _ & C0);exact(conj(conj A0 B0)C0)).
refine(observed_destroy_return en t P ret Map Run _ _ _ (conj Init(conj Links(conj eq_refl eq_refl)))).
- intros s z E (R & W & Cell & Kept);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(caller_table_links_frame s z E W)|split;[|now rewrite(f_equal memory E:memory z=memory s)];change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte (R & W & Cell & Kept).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(payment_runtime_frame s z bs tx msg fence first owns h h (proj1 R) Fr W)|unfold gas_cell;rewrite Mem;auto].
- intros b u v value Kind At Eval (R & W & Cell & Kept).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(transfer_table_bindings_at_reached en u clear_storage b (or_intror(or_introl eq_refl)) Code At)as Bind.
pose proof(runtime_tables_with_packet u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop
(runtime_table_restriction u bs tx msg fence first owns base Base (proj1 R)))as Layout.
destruct Kind as[->|[->| ->]].
+ destruct(registered_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt & Cells).
split;[exact Rt|split;[exact(payment_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
split.
2:{ destruct Watch as[(region & size & Held & Piece & _)|High].
- now rewrite(Cells region size watch Held Piece).
- exact(eq_trans(returning_clear_storage_mark_keeps_high_cell en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first value watch Map Layout At Eval High)Kept). }
unfold gas_cell;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold contained_word;lia].
+ assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(storage_key_range u v key value (proj1 Mu) KeyName ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
* assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(registered_key_scratch_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End52))) Low ltac:(lia) OwnKey G D B Cells).
* split.
{ pose proof(proj1 R)as(hp & o & f & w & H & _).
assert(Next:heap_ptr_at v hp)by(unfold heap_ptr_at;now rewrite G).
refine(payment_links_window u v bs tx msg fence first hp hp owns key 64 0 (proj1 R) H Next (N.le_refl _)
ltac:(right;split;lia) (or_introl OwnKey) _ _ D B (N.le_0_l _) (or_introl eq_refl) _ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
split;[|rewrite Cells;[exact Kept|right;lia]].
unfold gas_cell;rewrite Cells;[exact Cell|right;lia].
+ destruct(clear_storage_delete_operands en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
assert(Field:gas_cell u tx 32=Word tab)by(now rewrite Cell).
assert(Names:creation_journal_names u log)by(split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(payment_mutable_jdel u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto) ltac:(vm_compute;intuition discriminate) Field
Tab Arg R Eval W)as(Rt & L & Cells).
split;[exact Rt|split;[exact L|]].
split.
2:{ destruct Watch as[(region & size & Held & Piece & _)|High].
- rewrite(Cells region size watch Held Piece);[exact Kept|lia].
- exact(eq_trans(returning_clear_storage_delete_keeps_high_cell en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first value watch Map Layout Ts Cell Lo ltac:(lia)
(proj1 Names)(proj2 Names) At Eval High)Kept). }
unfold gas_cell;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold contained_word;lia|lia].
Qed.
End Qz324f.

Module Qz3250.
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
Import Qzd6b Qz18a0 Qz1a64 Qz13e7 Qzd62 Qzdb Qz3 Qz1 Qz18f8 Qzd68 Qz46 Qzd57 Qz17 Qz2ff Qz67e Qz7e Qz50 Qzefa Qz1a73 Qz1a7a Qz18a4 Qz18f0 Qz18a9 Qz1a65 Qzddf Qz67b Qz6b0 Qz162 Qz889 Qz189c.
Open Scope N_scope.

Import alignment.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Theorem payment_mutable_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
~List.In(record_offset spec)[8;24;40;56] ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->reg s ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
caller_table_links s ->reg t /\caller_table_links t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg Ms Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Member Off Slot Mut Query Tab K0 Value R Run Links.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(returning_jset_writer jset s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value (reached_root _ _) Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Jown Nm Dom Byte Write)as Ren.
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 (proj1 R) Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown) _ _ Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Strong:linked_transaction_target en dst).
{ intros hp row H Eq Ready.
rewrite <-(Nm _ (or_introl eq_refl))in Bs;rewrite <-(Nm _ (or_intror(or_introl eq_refl)))in Ts.
destruct(proj1(proj2(L bs tx Bs Ts)) spec Member)as(h0 & other & Heap & Cell & Live).
unfold heap_ptr_at in H,Heap;rewrite H in Heap;injection Heap as <-.
assert(E:row=other)by(apply(reusable_address_unique en hp hp row other Ready (proj1 Live));congruence).
subst row;exact(proj2 Live). }
destruct(registered_transaction_linked_set false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base (path_mapped _ _ _ _ Ms Visit) Ren Member Mut Strong Field (proj1 Query)(proj2 Query) T K V Exec)as(_ & RF & Cells).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
split.
{ apply(caller_table_links_frame fin t End).
exact(payment_runtime_set en fin bs tx msg fence first owns false spec dst key val v (proj1 Ren)
ltac:(apply Base;left;left;left;left;auto) ltac:(apply Base;left;left;right;auto)
L ltac:(intro FalseEq;discriminate FalseEq) Member Field (path_mapped _ _ _ _ Ms Visit) T K V (proj1 Query)(proj2 Query) Exec). }
intros b len a O Cell Away;change(memory(state_frame t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End Qz3250.

Module Qz3251.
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
Import panLang.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qz18f1 Qz18f2 Qz1 Qz18f8 Qzd68 Qz17 Qz2ff Qz67e Qz7e Qz9ff Qz1a74 Qz3250 Qz18a4 Qz18a9 Qz2c97 Qz1e72 Qz162 Qzde9 Qz889 Qz18f4 Qz189c.
Import Qz67b Qz50.
Import Qz1e71 Qz1ea6 Qzf0b Qz18bb Qz4b.
Open Scope N_scope.

Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Theorem history_commit_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
forall watch,((exists region size,owns region size /\contained_word region size watch /\w2n arr+128<=w2n region) \/
scratchStart<=w2n watch) ->
(forall u v value,reached commit en clear_storage u ->reg u ->caller_table_links u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
(reg v /\caller_table_links v) /\memory v watch=memory u watch) ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->(reg t /\caller_table_links t) /\memory t watch=memory en watch.
Proof.
intros base reg Map Key Q Base Room (J & Cap) Geo watch Watch Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>(reg s /\caller_table_links s) /\memory s watch=memory en watch).
refine(observed_commit_return en t P ret Map Run _ _ _ (conj (conj Init Links) eq_refl)).
- intros s z E ((R & W) & Kept);split;[|now rewrite(f_equal memory E:memory z=memory s)];split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame s z E W).
- intros s z Ms Data Dom Byte ((R & W) & Kept).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|now rewrite Mem].
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(payment_runtime_frame s z bs tx msg fence first owns h h (proj1 R) Fr W).
- intros b u v value Kind At Eval ((R & W) & Kept).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
pose proof(runtime_tables_with_packet u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop
(runtime_table_restriction u bs tx msg fence first owns base Base (proj1 R)))as Layout.
destruct Kind as[->| ->].
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(commit_jset_operands en u tx Code At Ts)as(tab & arg & val & _ & Slot & Tab & Key0 & Value).
pose proof(modify_state_commit_journal_key en u key Code Key At)as Ku.
change(has_word u(strlit "key")key)in Ku.
pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code At)as Bind.
assert(Names:creation_journal_names u log).
{ split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(payment_mutable_jset u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns commit_account_spec tab key val value
(path_mapped _ _ _ _ Map At) Base Names Geo ltac:(unfold tx_rows,commit_account_spec;cbn[List.In];tauto)
ltac:(unfold commit_account_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
destruct Watch as[(region & size & Held & Piece & Above)|High].
* rewrite(Cells region size watch Held Piece);[exact Kept|destruct Geo as(_ & JB & BA & _);destruct Piece;lia].
* destruct Geo as(Lo & Hi & Arr & Tx & _).
exact(eq_trans(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first value watch Map Layout Lo ltac:(lia)
(proj1 Names)(proj2 Names) At Eval High)Kept).
+ destruct(Clear u v value At R W Eval ltac:(lia))as(New & Keep);exact(conj New(eq_trans Keep Kept)).
Qed.
End Qz3251.

Module Qz3252.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18d1 Qzd6b Qz9b7 Qzfd7 Qz29d Qzd62 Qz3 Qz4ac Qz1 Qz2d8d Qz2d7d Qz18ed Qz2d8f Qz2f4 Qzd68 Qz436 Qze5 Qz2d8e Qz46b Qzd8a Qz22 Qz99b Qz17 Qz9e3 Qz1965 Qz3a5 Qz18d2 Qz146f Qz2ff Qz60f Qz67e Qz1b1c Qzef9 Qz19d Qz7e Qz13bb Qz18e7 Qz18a4 Qz18be Qz1a3 Qz5 Qz1d Qz1e3b Qz1830 Qz4b.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Parameters.
Import Qz30d3 Qz244a Qz1cb4.
Theorem history_getter_protected input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start getter en ->reached Qz1d.entry_call start getter en ->
(exists fp sp,FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n fp<=w2n sp) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
setter_protected en mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root (fp & sp & Fp & Sp & Le) Run Time Room Sub Addr Operand Init top Top.
rewrite Top in Sp;injection Sp as <-.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Ce.
assert(M:mapped en)by exact(path_mapped _ _ _ _ (conj C(declaration_domain guestAst _ s0 D)) Root).
split.
- intros a High Above.
assert(Order:scratch_order(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
exact(output_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root (fun x At=>getter_witness_order en x _ Ce Order At) High Run Time Room Sub Addr Operand Init).
- split.
+ intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
* rewrite Top;exact(get_account_returns_scratch en mid top val M Top Run).
* apply(get_account_frame_keys en mid _ Ce Run);cbn in I;intuition congruence.
+ split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low A;exact(get_account_heap_grows en mid low val Ce A Run).
Qed.
End Qz3252.

Module Qz3253.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qzd62 Qz156a Qz3 Qz2a5 Qz1 Qz18f8 Qzd68 Qz436 Qz22 Qz17 Qz2ff Qz60f Qz67e Qz7e Qz324f Qz3251 Qz3252 Qz30d5 Qz30d6 Qz30d3 Qz18a4 Qz1a3 Qz5 Qz1d Qz9ec Qz1830 Qz189c.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate guest_table guestAst.

Definition history_keys {F}(x y:state 64 F):=
forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k.
Definition history_order {F}(x:state 64 F)(watch:word 64):=
exists fp sp,FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n fp<=w2n sp /\w2n sp<=w2n watch.

Lemma commit_journal_keys {F} b (x y:state 64 F) v:
b=function_body guestFn_modify_state_commit \/b=function_body guestFn_jset ->
code x=guest_table ->evaluate(b,x)=(Some(panSem.Return v),y) ->history_keys x y.
Proof.
intros Kind C Run k I.
refine(full_globals_sound k _ (preserves_key_sound k 14)b _ x y _ C Run).
destruct Kind as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.

Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes /\caller_table_links s).

Definition history_protected_accounts:=
forall wide:word 64->N->Prop,(forall b l,owns b l ->wide b l) ->
forall body x out v key,(body=function_body guestFn_get_account \/body=function_body guestFn_modify_state_commit) ->
reached root entry body x ->has_word x(strlit "addr")key ->owned_query 20 wide key ->
Good wide x ->evaluate(body,x)=(Some(panSem.Return v),out) ->lower<=clock out ->
history_order x watch ->Good wide out /\history_keys x out /\memory out watch=memory x watch.

End Updates.

Theorem history_accounts_high input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->under_output start root entry ->
reached Qz1d.entry_call start root entry ->w2n msg+176<=w2n packet ->
forall watch,scratchStart<=w2n watch ->
history_protected_accounts root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room watch High.
intros wide More body x out v key Kind Get Name Query (R & Prev) Run Time (fp & sp & Fp & Sp & Le & Top).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->wide b n)
by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(creation_journal_reached root entry _ x log (proj1 M) Stable To J)as Names.
pose proof(commit_journal_keys _ x out v (or_introl eq_refl) (proj1(path_mapped _ _ _ _ M To)) Run)as Keys.
refine ((fun H:(_ /\memory out watch=memory x watch)=>conj(proj1 H)(conj Keys(proj2 H))) _).
refine(history_commit_word x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v
(path_mapped _ _ _ _ M To) Name Query Sub Room Names Geo watch (or_intror High) _ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0 & Out & Sub0).
destruct(output_storage_key_binding input ctxt s0 k out0 _ u D Out (reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(creation_journal_reached root entry _ u log (proj1 M) Stable AtU J)as Ju.
exact(history_clear_word u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv
(path_mapped _ _ _ _ M AtU) Sub Room Ju Geo Buf0 KeyEnd watch (or_intror High) Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:under_output start (function_body guestFn_get_account)x).
{ destruct Packet as(out0 & Out & Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia) Room Sub (ex_intro _ key(conj Name Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) x lower bs tx msg fence first wide key (path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Name Query) R Prev).
- destruct(history_getter_protected input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v key
D U P Nib Sponge Bl Arr Floor O To (ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Le)))) Run Time Room Sub Name Query R sp Sp)
as(Keep & Keys & _).
exact(conj Keys(Keep watch High Top)).
Qed.
End Qz3253.

Module Qz3254.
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
Import Qz66d Qz2504 Qz2503 Qz2505 Qz2029 Qzdb Qz3 Qz1 Qz46 Qze5 Qzdf8 Qzd8a Qz45b Qz17 Qz1793 Qz2ff Qz67e Qz7e Qz9ff Qz51 Qz1a74 Qz18a4 Qz1a3 Qzf0b Qz67b Qz256b Qz162 Qzde9 Qz189c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import Qz2e8a Qz202a.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition history_code_publications (watch:word 64)(root:prog 64):=forall x fin hp len v,
reached root entry(function_body guestFn_set_code)x ->
payment_code_target bs tx msg fence first x ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
reg x /\caller_table_links x ->memory fin watch=memory x watch.


Theorem history_deposit_word (last:state 64 F) child r (watch:word 64):
mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n packet ->
active_child entry child ->frame_record child ->
(forall v,r=Some(panSem.Return v) ->payment_deposit_targets entry bs tx msg fence first child) ->
history_code_publications watch (function_body guestFn_create_finish) ->evaluate(function_body guestFn_create_finish,entry)=(r,last) ->
finish_or_error r ->lower<=clock last ->reg entry /\caller_table_links entry ->memory last watch=memory entry watch.
Proof.
intros M Owned Room Before Active ChildPlaced Targets Publish Run Flow Time Init.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as(pm & key & Ch & Ms & Cell & Above & Held).
destruct(normal_install_prefix entry last child pm ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
pose proof(proj1(proj1 Init))as(hp & os & fs & ws0 & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 Fee);exact H).
destruct(install_target c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(fee_then_install entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(install_high entry c x child _ Fee Gl High)as(_ & Keep).
unfold gas_cell in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_ & Roof & _);rewrite(frame_slot_offset child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:payment_code_target bs tx msg fence first x).
{ destruct(payment_reserved_query entry bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:reg x).
{ refine(registered_table_heap_frame entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M (proj1 Init) Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(conj Rx(payment_runtime_frame entry x bs tx msg fence first owns _ _ (proj1(proj1 Init)) Step (proj2 Init))))as Py.
pose proof(f_equal fst Back:memory done_=memory last)as End.
rewrite <-End,(f_equal memory Close:memory done_=memory y),Py.
apply(table_older_words _ _ _ _ Step);pose proof(Fits packet bytes Owned);lia.
- destruct(registered_child_deposit entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(fun a=>a=watch) last child (Some(Exception tag err)) M Owned Room ltac:(intros a ->;exact Before) Active ChildPlaced
ltac:(intros v H;discriminate H) Run Flow Time (proj1 Init))as(_ & Keep).
exact(Keep watch eq_refl).
Qed.
End Registration.

Import Qz3241 Qz30e0 Qz12c7 Qz100d Qz31f Qz34d.

Lemma history_creation_from_code {F}(en:state 64 F) lower
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64):
mapped en ->owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n packet ->
history_code_publications en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Qz34d.finish_body ->
history_creation_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower watch.
Proof.
intros M Owned Room Before Publish site args x body ls rt r z At Here Enter call Body Flow Time Site R _.
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
change (registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\caller_table_links call ->exists child,active_child call child /\frame_record child /\
(forall v,r=Some(panSem.Return v) ->payment_deposit_targets call bs tx msg fence first child)) in Site.
destruct(Site R)as(child & Active & Placed & Targets).
refine(history_deposit_word call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns z child r watch Mx Owned Room Before Active Placed Targets _ Body Flow Time R).
intros u v hp len rv Hit.
exact(Publish u v hp len rv(reached_trans _ _ _ _ _ _ (entry_reached _ _ _ _ _ _ _ _ _ Path Here Enter) Hit)).
Qed.
End Qz3254.

Module Qz3255.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qzd62 Qz3 Qz1bf9 Qz1 Qzd68 Qz1853 Qz436 Qz17 Qz2ff Qz1e8d Qz67e Qz7e Qz9ff Qz1e8e Qz3254 Qz1a73 Qz18a4 Qz2d7f Qz1a3 Qz5 Qz1e86 Qz1d Qz162 Qz189c Qz4b.
Import Qz67b.
Open Scope N_scope.

Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition history_hashed_sites (watch:word 64):=
forall call site fin hp ptr len value,
reached root entry (function_body guestFn_set_code)call ->
(exists key,has_word call(strlit "addr")key /\owned_query 20 owns key) ->reached (function_body guestFn_set_code)call set_code_updates site ->
heap_ptr_at call hp ->has_word site(strlit "h")hp ->aligned 3 hp ->
has_word site(strlit "code")ptr ->has_word site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
let top:=heap_next hp(n2w 32)in
w2n hp+32<=w2n top ->heap_ptr_at site top ->
evaluate(set_code_updates,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(add_interval owns hp top) ->caller_table_links site ->
memory fin watch=memory site watch.

Theorem history_hash_word start (watch:word 64):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
w2n sponge_frontier<=w2n watch ->(exists b n,owns b n /\contained_word b n watch) ->history_hashed_sites watch ->
forall call fin ptr len value,reached root entry (function_body guestFn_set_code)call ->
(exists key,has_word call(strlit "addr")key /\owned_query 20 owns key) ->
has_word call(strlit "code")ptr ->has_word call(strlit "code_len")len ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,call)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg call owns /\caller_table_links call ->memory fin watch=memory call watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Low Before Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut (Init & Links).
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & Fm & Mf & TopFit & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(placed_code_hash call fin hp len _ _ _ value Mc Ptr Max Len (reached_set_code_workspace start call M Base To)Run)
as(site & last & Visit & Hash & Size & Names & H & Room & Keys & Dom & Byte & Mem & Exec & Last).
set(top:=heap_next hp(n2w 32))in *.
assert(Group:reg site(add_interval owns hp top)).
{ refine(reserve_hashed_buffer call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n sponge_frontier) Mc Init Prefix Ptr H (aligned_heap_next _ _) ltac:(lia) Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:caller_table_links site).
{ refine(payment_links_window call site bs tx msg fence first hp top owns hp 0 (w2n sponge_frontier)
(proj1 Init) Ptr H ltac:(lia) ltac:(left;lia) (or_intror eq_refl) _ _ Dom Byte Bfloor (or_intror Prefix) _ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a LBound High _;exact(Mem a LBound High). }
pose proof(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold has_word;rewrite Names by discriminate;exact Code) Size (Names (strlit "addr") ltac:(discriminate) ltac:(discriminate))
Small Range (proj1 Room) H Exec Cut' Group L)as Keep.
rewrite (f_equal memory Last:memory fin=memory last),Keep.
destruct Before as(b & n & O & (Lo & Hi));pose proof(Fits b n O).
apply Mem;[exact Low|lia].
Qed.
End Hash.

Local Opaque evaluate guest_table guestAst.

Theorem history_set_code_word {F}(start en:state 64 F) lower root
(bs pl rows n bo arr tx log buf ws dir:word 64) floor (msg fence first packet stop:word 64)
(protected:word 64->N->Prop) (watch:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start root en ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
w2n arr+128<=w2n watch ->(exists b n,protected b n /\contained_word b n watch) ->
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
(forall b size,base b size ->protected b size) ->
(forall wide:word 64->N->Prop,(forall b l,protected b l ->wide b l) ->
history_hashed_sites root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide watch) ->
history_code_publications en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected watch root.
Proof.
intros M Addr Root Sponge Floor Arr Low Before base Protect Updates.
intros x fin hp len v Path (key & region & Address & Tgt & Size & Cover) Code Len Small Range Exec Cut ((Rx & Catalog) & Prev).
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(combine_runtime_regions x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:owned_query 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b l ->wide b l)
by(intros b l H;apply Sub,Protect;exact H).
exact(history_hash_word root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) wide start watch M Addr Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _ (or_intror(conj eq_refl eq_refl))) Sponge Floor Arr ltac:(lia) ltac:(destruct Before as(b & l & O & C);exists b,l;exact(conj(Sub b l O)C)) (Updates wide Sub)
x fin hp len v Path (ex_intro _ key(conj Address Query)) Code Len Small Range Exec Cut (conj(conj Tables Catalog)Prev)).
Qed.
End Qz3255.

Module Qz3256.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qz1 Qz18f8 Qzd68 Qz1853 Qz17 Qz2ff Qz1e8b Qz67e Qz7e Qz9ff Qz3255 Qz1a74 Qz3250 Qz2d89 Qz18a4 Qz18a9 Qz1a3 Qz5 Qz67b Qzde9 Qz889 Qz189c.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate guest_table guestAst.

Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes /\caller_table_links s).

Definition history_code_accounts:=
forall wide:word 64->N->Prop,(forall b l,owns b l ->wide b l) ->
forall body x out v key,(body=function_body guestFn_get_account \/body=function_body guestFn_modify_state_commit) ->
reached root entry body x ->has_word x(strlit "addr")key ->owned_query 20 wide key ->
Good wide x ->evaluate(body,x)=(Some(panSem.Return v),out) ->lower<=clock out ->
Good wide out /\memory out watch=memory x watch.

Lemma history_code_updates:
mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->w2n msg+176<=w2n packet ->
forall b l,owns b l ->w2n arr+128<=w2n b ->contained_word b l watch ->
history_code_accounts ->
history_hashed_sites root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room base len0 Owned0 Low Cell Accounts.
intros call site fin hash ptr len value At (key & Address & OwnedKey) Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
set(wide:=add_interval owns hash top).
set(reg:=fun st:state 64 F=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x /\caller_table_links x) /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:owned_query 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:has_word site(strlit "addr")key)by(unfold has_word;rewrite Addr;exact Address).
refine(proj2(placed_code_updates site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec (conj (conj Init Links) eq_refl))).
- intros x y E ((R & W) & Prev);split;[|now rewrite (f_equal memory E:memory y=memory x)];split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y E W).
- intros x ((((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys ((R & W) & Prev);split.
2:{ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as <-.
rewrite(table_older_words _ _ _ _ Frame);[exact Prev|pose proof(Fits base len0(or_introl Owned0));destruct Cell;lia]. }
split.
+ refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(payment_runtime_frame x y bs tx msg fence first wide hp next (proj1 R) Frame W).
- intros x out v tab desc Visit Tab Key Val Slot ((R & Prev) & Word0) Run.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as To.
assert(Q:owned_query 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(query_in_segment hash top hash 32 Al (aligned_heap_next _ _) (N.le_refl _) Fit a W). }
pose proof(creation_journal_reached root entry _ x log (proj1 M) Stable To J)as Names.
destruct(payment_mutable_jset x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide code_row_spec tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B)) Names Geo ltac:(unfold tx_rows,code_row_spec;cbn[List.In];tauto)
ltac:(unfold code_row_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate) Q Tab Key Val R Run Prev)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
rewrite(Cells base len0 watch (or_introl Owned0) Cell);[exact Word0|destruct Geo as(_ & JB & BA & _);destruct Cell;lia].
- intros body x out v Kind Visit K (R & Word0) Run;pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide (fun b n O=>or_introl O) body x out v key Kind
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)) Name Query R Run ltac:(lia))as(New & Keep).
exact(conj New(eq_trans Keep Word0)).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Updates.
End Qz3256.

Module Qz3257.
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
Import Qzd6b Qz18a0 Qz1a6b Qz2304 Qzd62 Qzdb Qz454 Qz455 Qz1 Qz18f8 Qz44f Qz34d Qz44c Qz150 Qz1c5 Qz1c6 Qz2e3 Qz45b Qzf Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz50 Qz30f6 Qz3241 Qz30fd Qz324a Qz2e8f Qz30e0 Qz2e8c Qz30e8 Qz2e8e Qz306d Qz30f2 Qz30ef Qz18a4 Qz1a3 Qz5 Qz67b Qz189c.
Import Qz3254 Qz3255 Qz1d Qz436 Qzd68.
Import Qz3256.
Import Qz3248 Qz2ea8 Qz1b90 Qz1b0a Qze5.
Import Qz2e8a Qz2463 Qz9ff Qz1a59 Qzf0b Qz4b Qzde9 Qzd8a Qz3.
Import Qz3253.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition history_setter_at (en:state 64 HostMemory.HostMemory) lower (GoalAt:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->Prop):=
forall u v hp len rv,reached Qz34d.finish_body en(function_body guestFn_set_code)u ->
payment_code_target bs tx msg fence first u ->
has_word u(strlit "code")hp ->has_word u(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
G u ->GoalAt u v.

Definition history_setter_heap (u v:state 64 HostMemory.HostMemory):=
preserves_reservations u v bs tx msg fence first /\
forall more,runtime_tables_owning u bs tx msg fence first more ->
forall b l watch,more b l ->w2n arr+128<=w2n b ->contained_word b l watch ->
memory v watch=memory u watch.

Definition history_setter_cells (u v:state 64 HostMemory.HostMemory):=
forall w,scratchStart<=w2n w ->history_order u w ->history_keys u v /\memory v w=memory u w.

Lemma history_finish_from_creation start s lower sel:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start driver s ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->creation_journal_bounds bs tx log bo arr floor ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall b len,sel b len ->owns b len) ->
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall en,reached driver s Qz34d.finish_body en ->creation_journal_names en log ->
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
contained_word base len p ->
history_code_accounts Qz34d.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->
(forall en,reached driver s Qz34d.finish_body en ->creation_journal_names en log ->
history_setter_at en lower history_setter_heap) ->
(forall en,reached driver s Qz34d.finish_body en ->creation_journal_names en log ->
history_setter_at en lower history_setter_cells) ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel.
Proof.
intros M0 Addr Root Sponge Floor Arr M Owned Room Geo Cover Heads Storage Incl Stored Words Heap Cells a b At Done E Cut Origin Ga ep Epi Kind Path Arm Ge
en r z Here Edge Entry Run Flow Time Gn Frames.
split.
2:{ intros base len p Sel Low Top Cell.
refine(history_creation_from_code en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) (reached_trans _ _ _ _ _ _ Path Here))
Owned Room _ _).
2:{ refine(history_set_code_word start en lower Qz34d.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop owns p M0 Addr
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Here)))
Sponge Floor Arr _ _ _ _).
- destruct Cell;lia.
- exists base,len;exact(conj(Incl base len Sel)Cell).
- intros q size [Reg|[-> ->]];[exact(Cover q size Reg)|exact Owned].
- intros wide Sub.
assert(At0:payment_origin L s a lower).
{ destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a At0)as(frames & Head).
assert(Names:creation_journal_names a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(history_code_updates Qz34d.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop wide p (path_mapped _ _ _ _ Ma Hit) _ Geo
(creation_journal_reached frame_finish_select a _ en log (proj1 Ma) ltac:(split;reflexivity) Hit Names)
ltac:(split;reflexivity) Room base len (Sub _ _ (Incl base len Sel)) Low Cell _).
+ intros q size [Reg|[-> ->]];apply Sub;[exact(Cover q size Reg)|exact Owned].
+ intros more Next.
exact(Words en (reached_trans _ _ _ _ _ _ At Hit)
(creation_journal_reached frame_finish_select a _ en log (proj1 Ma) ltac:(split;reflexivity) Hit Names)
base len p Sel Low Top Cell more (fun b n O=>Next b n(Sub b n O))). }
pose proof(proj1(proj1 Gn))as(hp & os & fs & ws0 & _ & _ & _ & _ & Tx & Fence & _).
destruct Cell;lia. }
destruct Origin as(x & Pr & On & Low & Same & Hist).
destruct(Heads x Hist On ltac:(lia))as((Bank & _) & Packet & _).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite <-Same;exact Ma).
pose proof(caller_table_links_frame a x (eq_sym Same) (proj2(proj1 Ga)))as Links.
assert(High:epilogue_protected x en).
{ destruct Bank as(ev & rec & tail & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(A & C & _).
pose proof(Storage x Hist On ltac:(lia) ev rec tail (conj A(conj C Spill)))as Head.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Geo (proj2(proj1 Ga)) (storage_head_eq _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head) Epi)as(_ & Protected & _).
exact(epilogue_trans x a en(epilogue_frame x a Same)
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry))). }
destruct(selected_parent start x ep en Bank Kind Entry High)
as(child & rec & parent & prev & kind & pm & rest & Chain & _).
pose proof(Storage x Hist On ltac:(lia) child rec _ Chain)as Head.
refine(history_success_from_head start x a ep en z child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r
Frames (proj2 Gn) Mx Bank Chain Packet Links Geo Head Same Epi Entry
(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ Path Here))
(proj1(proj1 Gn)) Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ Ma Hit)as Me.
assert(Gu:G u).
{ refine(conj(registered_table_heap_frame en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me (proj1 Gn) Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
assert(Names:creation_journal_names a log).
{ pose proof(storage_head_eq _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)as H.
destruct H as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
destruct(Heap en (reached_trans _ _ _ _ _ _ At Hit)
(creation_journal_reached frame_finish_select a _ en log (proj1 Ma) ltac:(split;reflexivity) Hit Names)
u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move & Keep).
pose proof(Cells en (reached_trans _ _ _ _ _ _ At Hit)
(creation_journal_reached frame_finish_select a _ en log (proj1 Ma) ltac:(split;reflexivity) Hit Names)
u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->history_order u w).
{ intros w Bound.
destruct Bank as(ev & slot & tail & root & stack & Ex & _).
destruct(proj1 Ex)as(_ & _ & _ & base & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & _).
destruct Cursor as(sp & Ptr & Limit0).
rewrite (proj1(proj2 High)) in Ptr by(cbn;tauto).
rewrite S0 in Ptr;injection Ptr as <-.
exists fp,top;split;[rewrite FpStep,(proj1(proj2 High)) by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High)) by(cbn;tauto);exact S0|lia]. }
split;[intros w Bound _;exact(proj2(Preserve w ltac:(lia)(Order w Bound)))|].
split;[exact(proj1(Preserve rec LowRec (Order rec(N.le_refl _))))|split].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p q I base size Rel w Cell.
destruct Reserve as(O & R & Seg).
destruct(Seg p q I base size Rel)as(Held & Above).
refine(Keep O (Pass O R) base size w Held _ Cell).
destruct Geo as(_ & _ & _ & Tx & _).
destruct R as(h & os & fs & ws0 & _ & _ & _ & _ & TF & FM & _);lia.
Qed.
End Driver.
End Qz3257.

Module Qz3258.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c5 Qz1c6 Qzf43 Qzf Qz2c4 Qz2e8e Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

(* Read the history from its entry to recover the facts on a specific
   earlier transition, including the first one. *)
Section Forward.
Context {F:Type}(Live:state 64 F->Prop).
Inductive live_path:state 64 F->state 64 F->Prop:=
| done_path a:live_path a a
| more_path a b c:evaluate(frame_iteration,dec_clock a)=(None,b) ->
Live a ->(enters_loop frame_guard b=true ->Live b) ->live_path b c ->live_path a c.

Lemma forward_history head y:live_history Live head y ->live_path(initial_frames head)y.
Proof.
intros H;induction H as[|a b H P _ _ Step A B];[constructor|].
clear H;induction P as[|x m n St Lx Lm Path IH].
- exact(more_path _ _ _ Step A B(done_path _)).
- exact(more_path _ _ _ St Lx Lm (IH Step A)).
Qed.

Lemma history_suffix head x:Qzf43.driver_prefix head x ->
forall y,live_history Live head y ->clock y<clock x ->live_path x y.
Proof.
intros Past;induction Past as[|a b P IH On Step];intros y H Lt.
- exact(forward_history head y H).
- destruct(Qz2c4.frame_loop_enter a On)as(w & _ & _ & Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock b<=clock a-1)in Less.
pose proof(IH y H ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as <-;exact Tail.
Qed.

Lemma history_live_edge head x y:
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
live_history Live head y ->Live x /\Live y.
Proof.
intros P On Step Again H.
destruct(Qz2c4.frame_loop_enter x On)as(w & _ & _ & Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock y<=clock x-1)in Less.
pose proof(history_suffix head x P y H ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as <-;exact(conj A(B Again)).
Qed.
End Forward.
End Qz3258.

Module Qz3259.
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
Import extra.
Import HostMemory.
Import Qz1cb6 Qz1cba Qz25ec Qz25ce Qz2f5 Qz1c5 Qz1c6 Qz13c1 Qzf43 Qzf Qz17 Qz2ff Qz30f3 Qz5 Qz67b Qz9fd Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Earlier transactions can leave arrays below the current message. Only
   descriptor changes can invalidate separation from the output packet. *)
Definition packet_growth (head:S) lower (packet:word 64):Prop:=
forall x y,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<clock y ->
forall hp ws item next,heap_ptr_at x hp ->live_cache x ws item ->live_cache y ws next ->
descriptor_change x y ws (table_address item) ->
w2n packet+96<=w2n hp /\cache_separation_step hp item next.
End Qz3259.

Module Qz325a.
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
Import Qz1cba Qz25ce Qz5dc Qz2f4 Qz1c5 Qz1c6 Qz31a Qz316 Qz5da Qz13c1 Qzf43 Qzf Qz2a3 Qz5dd Qz78e Qz31f Qz7e Qz3259 Qz30f3 Qz40a Qz4b9 Qz1a3 Qz5 Qz9fd Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition history_loop_mark (p:prog 64):bool:=
match p with
|While (Cmp NotEqual (Var Local k) (Const _)) _=>bool_decide(k=strlit "go")
|_=>false end.

Local Example history_loop_checks:
forallb(excluded_entry history_loop_mark writer_family)(functions guestAst)=true /\
check_marks [] process_child_tail=true /\writes_other_heap process_child_tail=true /\
excludes_site mem_init_mark after_memory_init process_child_tail=true /\history_loop_mark frame_loop=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem history_loop_floor {F}(s head x:state 64 F) low:
code s=guest_table ->allocated_through low(globals s) ->reached process_child_tail s driver head ->
Qzf43.driver_prefix head x ->allocated_through low(globals x).
Proof.
intros Code Init At Pr.
destruct history_loop_checks as(Table & Marks & Pure & NoInit & Mark).
assert(NoReset:forall p z a,reached process_child_tail s p z ->calls_here p(strlit "mem_init")a ->False).
{ intros p z a Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(runtime_heap_floor process_child_tail s low Code NoReset history_loop_mark Table Marks Pure Init
frame_loop x (reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Pr)) Mark).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition history_relocations (head:S) lower:Prop:=
forall x y,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<clock y ->
forall hp ws item next,heap_ptr_at x hp ->live_cache x ws item ->live_cache y ws next ->
descriptor_change x y ws (table_address item) ->cache_separation_step hp item next.

Lemma packet_growth_from_relocations (s head:S) lower (packet:word 64):
code s=guest_table ->allocated_through (w2n packet+96)(globals s) ->
reached process_child_tail s driver head ->history_relocations head lower ->packet_growth head lower packet.
Proof.
intros Code Init At Carry x y Pr On Step Again Lt hp ws item next H Old New Change.
split;[|exact(Carry x y Pr On Step Again Lt hp ws item next H Old New Change)].
destruct(history_loop_floor s head x _ Code Init At Pr)as(h & Ptr & Bound & _).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-;exact Bound.
Qed.
End Qz325a.

Module Qz325b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1b68 Qz1cba Qz25ce Qzdb Qz13d6 Qz13ce Qz1bf Qz46 Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz2c4 Qz2ff Qz10 Qz1911 Qz1be8 Qz7e Qz50 Qz325a Qz30f3 Qz1a3 Qz5 Qz9fd Qz1d Qzc Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma interval_preserves_descriptor (x y:S) hp ws item base:
heap_ptr_at x hp ->live_cache x ws item ->base<=w2n ws ->
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
~descriptor_change x y ws (table_address item).
Proof.
intros Hp (h & Ptr & _ & _ & Low & Ready) Start Keep.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
pose proof Ready as(_ & _ & _ & Room & _).
pose proof(cache_regions_fit x hp ws item Low Ready (table_address item) 88
(or_intror(or_introl(conj eq_refl eq_refl))))as(_ & _ & Bound).
pose proof(w2n_lt hp).
intros[Diff|(i & J & Diff)];apply Diff;unfold gas_cell;apply Keep.
- rewrite frame_slot_offset by lia;lia.
- rewrite frame_slot_offset by lia;lia.
- assert(i<=80)by(cbn in J;intuition lia).
rewrite frame_slot_offset by lia;lia.
- assert(i<=80)by(cbn in J;intuition lia).
rewrite frame_slot_offset by lia;lia.
Qed.

Definition relocation_cases (start head:S) lower:Prop:=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_launch_head start x ->
forall hp ws item next,heap_ptr_at x hp ->live_cache x ws item ->live_cache y ws next ->
descriptor_change x y ws (table_address item) ->
let Goal:=cache_separation_step hp item next in
(cleanup_step(dec_clock x)y j ->Goal) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->Goal).

Theorem history_relocation_cases (start head:S) lower:
mapped start ->reached Qz1d.entry_call start driver head ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
banked_launch_head start x) ->
relocation_cases start head lower ->history_relocations head lower.
Proof.
intros M At Heads Cases x y Past Enabled Run On Time hp ws item next Hp Old New Change.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Past Enabled ltac:(lia))as Head.
destruct(Qz2c4.frame_loop_enter x Enabled)as(w & Guard & NZ & Cl).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(source_work_total statement_steps frame_iteration (dec_clock x))as(j & W).
destruct(Cases x y j Past Enabled Run On Time W Head hp ws item next Hp Old New Change)as(Clean & Other).
destruct(classic(cleanup_step(dec_clock x)y j))as[Finish|NC];[exact(Clean Finish)|].
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(pc & u & op & cost & Pc & Fetch & Call & _ & End & _)];[contradiction|].
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
apply(Other pc u op NC Pc Site Fetch Call End).
intros Price.
destruct Head as(ev & rec & tail & root & stack & Exec & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Exec)as Ea.
pose proof Old as(h & Ptr & _ & Hi & _).
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
destruct(priced_dispatch_footprint a u ev rec hp op Price Fetch (path_mapped _ _ _ _ M Site)
Fe (executing_stack_floor a ev rec Ea) Gap (proj1 Ea) Hp Hi Call)as(_ & _ & Keep).
refine(interval_preserves_descriptor x y hp ws item 0 Hp Old (N.le_0_l _) _ Change).
intros addr _ Fit;rewrite(f_equal (@memory 64 HostMemory.HostMemory) End:memory y=memory u).
exact(Keep addr Fit).
Qed.
End Qz325b.

Module Qz325c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1cba Qz21b1 Qz25ce Qz437 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz22 Qz13c1 Qzd57 Qzf43 Qzf Qz17 Qz2a3 Qz60f Qz62f Qz10 Qz1911 Qz7e Qz50 Qz325a Qz325b Qz30f2 Qz30f3 Qz316e Qz1a3 Qz5 Qz9fd Qz1d Qzc Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition workspace_relocations (start head:S) lower bs pl rows n bo arr tx log buf msg fence first:Prop:=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
forall hp ws item next,heap_ptr_at x hp ->live_cache x ws item ->live_cache y ws next ->
descriptor_change x y ws (table_address item) ->
let Goal:=cache_separation_step hp item next in
(cleanup_step(dec_clock x)y j ->Goal) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->~placed_workspace a op ->Goal).

Theorem history_after_workspace input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x) ->
workspace_relocations start head lower bs pl rows n bo arr tx log buf msg fence first ->
history_relocations head lower.
Proof.
intros D start At U P Front Before After Heads Cases.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
apply(history_relocation_cases start head lower M At).
- intros x Past On Lt;exact(proj1(proj1(Heads x Past On Lt))).
- intros x y j Past On Run Next Low W _ hp ws item next Hp Old New Change.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Past On ltac:(lia))as Inv.
destruct(Cases x y j Past On Run Next Low W Inv hp ws item next Hp Old New Change)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No.
destruct(classic(placed_workspace a op))as[Placed|R];[|exact(Other pc u op NC Pc Site Fetch Call End No R)].
destruct(workspace_cases a op Placed)as(Kind & Buffer).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(consumer_arenas start x frame_loop lower M (declaration_base _ _ _ D) U P eq_refl Visit ltac:(lia))as Arena.
destruct(proj1(protected_memory input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op
D Site eq_refl End ltac:(lia) Kind Front Arena Buffer Fetch Call Before After Inv))as(w & q & A & B).
destruct(live_cache_unique x ws item w q Old A)as(E & F);subst w q.
destruct(live_cache_unique y ws item ws next B New)as(_ & Eq);subst next.
intros b len _ _ _ Gap;exact Gap.
Qed.
End Qz325c.

Module Qz325d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1cba Qz2094 Qz25ce Qzdb Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz10 Qz1911 Qz1be8 Qz7e Qz50 Qz3258 Qz325c Qz3024 Qz2e8e Qz2ecd Qz30f2 Qz30f3 Qz316e Qz316f Qz5 Qz9fd Qz1d Qzc Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Joint.
Context (start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=protected_driver start bs pl rows n bo arr tx log buf msg fence first.

Definition storage_with_cache (x y:S):=
storage_chains bs pl rows n bo arr tx log buf msg fence first y /\
(lower<clock y ->forall hp ws item next,heap_ptr_at x hp ->live_cache x ws item ->live_cache y ws next ->
descriptor_change x y ws (table_address item) ->cache_separation_step hp item next).

Definition history_writer_steps (Live:S->Prop):=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->state_frame y<>state_frame x ->
(cleanup_step(dec_clock x)y j ->storage_with_cache x y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->reached driver head frame_dispatch_call a ->List.In(w2n op)packet_writers ->storage_with_cache x y).

Lemma history_writer_parts (Live:S->Prop):
mapped start ->payment_meter_origin head lower Live ->
storage_buffers head (lower+1) Live ->
history_writer_steps Live ->
storage_remaining start head lower bs pl rows n bo arr tx log buf msg fence first Live /\
( (forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
live_history Live head x) ->
workspace_relocations start head lower bs pl rows n bo arr tx log buf msg fence first).
Proof.
intros M Fuel Buff Writers.
assert(H:forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
Live x ->live_history Live head x ->Live y ->Inv x ->state_frame y<>state_frame x ->
(cleanup_step(dec_clock x)y j ->storage_with_cache x y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->~placed_workspace a op ->storage_with_cache x y)).
{ intros x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(Writers x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No Rest.
destruct(Qz2c4.frame_loop_enter x On)as(_ & _ & _ & Pos).
assert(Time:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(Qz2c4.frame_loop_enter x On)as(w & Guard & NZ & Cl).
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
}
split.
- intros x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(H x y j Past On Run Next Low W Lx History Ly Old Diff)as(End & Call).
split;[intro C;exact(proj1(End C))|].
intros pc u op a NC Pc Site Fetch Exec Back No Rest.
exact(proj1(Call pc u op NC Pc Site Fetch Exec Back No Rest)).
- intros Ready x y j Past On Run Next Low W Old hp ws item next Hp X Y Change.
pose proof(Ready y (prefix_next _ _ _ Past On Run) Next Low)as Hy.
destruct(history_live_edge Live head x y Past On Run Next Hy)as(Lx & Ly).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Diff:state_frame y<>state_frame x).
{ intro E;revert Change;unfold descriptor_change,gas_cell.
rewrite(f_equal (@memory 64 HostMemory.HostMemory) E:memory y=memory x).
intros[N|(? & _ & N)];exact(N eq_refl). }
destruct(H x y j Past On Run Next ltac:(lia) W Lx (Ready x Past On ltac:(lia)) Ly Old Diff)as(End & Call).
split;[intro C;exact(proj2(End C) Low hp ws item next Hp X Y Change)|].
intros pc u op a NC Pc Site Fetch Exec Back No Rest.
exact(proj2(Call pc u op NC Pc Site Fetch Exec Back No Rest) Low hp ws item next Hp X Y Change).
Qed.
End Joint.
End Qz325d.

Module Qz325e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz436 Qz1c6 Qzd57 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz60f Qz7e Qz3258 Qz325a Qz325c Qz325d Qz3024 Qz2e8e Qz30f2 Qz316f Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Reuse the whole-driver relocation proof at the clock of the last known
   live head. Every earlier step is then covered, without assuming that
   a later history read has already been framed. *)
Lemma earlier_history (Live:S->Prop) head last:
live_history Live head last ->
forall x,Qzf43.driver_prefix head x ->clock last<=clock x ->
live_history Live head x.
Proof.
intros Past x Prefix;induction Prefix as[|a b P IH On Step];intro Time;[constructor|].
destruct(Qz2c4.frame_loop_enter a On)as(w & _ & _ & Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock b<=clock a-1)in Less.
pose proof(history_suffix Live head a P last Past ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as <-.
exact(history_next Live head a b (IH ltac:(lia)) P On Step A B).
Qed.

Theorem prefix_relocations input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
payment_meter_origin head lower Live ->storage_buffers head (lower+1) Live ->
history_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
live_history Live head x ->protected_driver start bs pl rows n bo arr tx log buf msg fence first x) ->
forall last,live_history Live head last ->lower<clock last ->history_relocations head (clock last-1).
Proof.
intros D start M Site U P Front Before After Fuel Buff Writers Heads last Past Time.
set(cut:=clock last-1).
assert(Bound:lower<=cut)by(unfold cut;lia).
assert(Ready:forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
cut<clock x ->live_history Live head x).
{ intros x Pr _ C;exact(earlier_history Live head last Past x Pr ltac:(unfold cut in *;lia)). }
refine(history_after_workspace input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D Site _ _ Front Before After _ _).
- intros p s f args body ls sh A B C E T;exact(U p s f args body ls sh A B C E ltac:(lia)).
- intros tag s scratch frame A T;exact(P tag s scratch frame A ltac:(lia)).
- intros x Pr On T;exact(Heads x Pr On ltac:(lia) (Ready x Pr On T)).
- refine(proj2(history_writer_parts start head cut bs pl rows n bo arr tx log buf msg fence first Live M _ _ _) Ready).
+ intros x Pr On T;exact(Fuel x Pr On ltac:(lia)).
+ intros x Pr On T;exact(Buff x Pr On ltac:(lia)).
+ intros x y j Pr On Run Next Low W Lx H Ly Old Diff.
destruct(Writers x y j Pr On Run Next ltac:(lia) W Lx H Ly Old Diff)as(End & Call).
assert(Lift:storage_with_cache lower bs pl rows n bo arr tx log buf msg fence first x y ->
storage_with_cache cut bs pl rows n bo arr tx log buf msg fence first x y).
{ intros(C & Rel);split;[exact C|intro T;apply Rel;lia]. }
split;[intro Cleanup;exact(Lift(End Cleanup))|].
intros pc u op a NC Pc Visit Fetch Eval Eq No Here Byte.
exact(Lift(Call pc u op NC Pc Visit Fetch Eval Eq No Here Byte)).
Qed.
End Qz325e.

Module Qz325f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1cba Qz2094 Qz25ce Qzdb Qz1bf Qz250 Qz1c5 Qz1c2 Qz7f Qz13c1 Qz2ff Qz10 Qz1911 Qz1be8 Qz50 Qz2ecd Qz30f3 Qz316e Qz9fd Qzc Qz162.
Import Qz436 Qz1c6 Qzd57 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz60f Qz7e Qz3258 Qz325a Qz325c Qz325d Qz3024 Qz2e8e Qz30f2 Qz316f Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3218 Qz313d Qz325e.

(* The last completed iteration may end exactly at lower+1. Use its
   cache motion before weakening to the strict relocation interface. *)
Theorem inclusive_prefix_relocations input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
payment_meter_origin head lower Live ->storage_buffers head (lower+1+1) Live ->
motion_writer_steps start head (lower+1) bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
live_history Live head x ->protected_driver start bs pl rows n bo arr tx log buf msg fence first x) ->
forall last,live_history Live head last ->lower<clock last ->history_relocations head (clock last-1).
Proof.
intros D start M Site U P Front Before After Fuel Buff Writers Heads last Past Time.
set(cut:=clock last-1).
assert(Bound:lower<=cut)by(unfold cut;lia).
assert(Ready:forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
cut<clock x ->live_history Live head x).
{ intros x Pr _ C;exact(earlier_history Live head last Past x Pr ltac:(unfold cut in *;lia)). }
refine(history_after_workspace input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D Site _ _ Front Before After _ _).
- intros p s f args body ls sh A B C E T;exact(U p s f args body ls sh A B C E ltac:(lia)).
- intros tag s scratch frame A T;exact(P tag s scratch frame A ltac:(lia)).
- intros x Pr On T;exact(Heads x Pr On ltac:(lia) (Ready x Pr On T)).
- clear Past;intros x y j Past On Run Next Low W Old hp ws item next Hp X Y Change.
pose proof(Ready y (prefix_next _ _ _ Past On Run) Next Low)as Hy.
destruct(history_live_edge Live head x y Past On Run Next Hy)as(Lx & Ly).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Diff:state_frame y<>state_frame x).
{ intro E;revert Change;unfold descriptor_change,gas_cell.
rewrite(f_equal (@memory 64 HostMemory.HostMemory) E:memory y=memory x).
intros[N|(? & _ & N)];exact(N eq_refl). }
pose proof(Ready x Past On ltac:(lia))as Hist.
destruct(Writers x y j Past On Run Next ltac:(lia) W Lx Hist Ly Old Diff)as(End & Call).
split;[intro C;exact(proj2(End C) hp ws item next Hp X Y)|].
intros pc u op a NC Pc Visit Fetch Exec Back No Rest.
assert(TimeX:lower+1<=clock x)by lia.
destruct(Qz2c4.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Visit))as Code.
assert(LocalSite:reached driver head frame_dispatch_call a)
by exact(reached_iteration_dispatch _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
refine(proj2(Call pc u op NC Pc Visit Fetch Exec Back No LocalSite _) hp ws item next Hp X Y).
apply(packet_remaining_byte a op);[|exact No|].
+ intros[[[Ar|B]|T]|Mem];apply Rest;unfold placed_workspace.
* now left.
* right;now left.
* right;right;now left.
* right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(lia) Lx Hist a op eq_refl LocalSite Fetch No Mem)].
+ intros Range;exact(payment_dispatch_ranges start a x (proj1 M) Visit eq_refl
(Fuel x Past On TimeX Hist a op eq_refl LocalSite Fetch (or_introl Range))).
Qed.
End Qz325f.

Module Qz3260.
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
Import extra.
Import HostMemory.
Import Qz1cb6 Qz1cba Qz25ec Qz25ce Qz2f5 Qz1c5 Qz1c6 Qz13c1 Qzf43 Qzf Qz17 Qz2ff Qz30f3 Qz5 Qz67b Qz9fd Qz162.
Import Qz325e Qz325a Qz2e8f Qz2e8e Qz30ef Qz50 Qz2c4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition cache_clear_of (sel:word 64->N->Prop) (s:S):=
forall ws item,live_cache s ws item ->forall p len,sel p len ->
forall c k,instance_segments item c k ->segment_apart p len c k.

Lemma cache_clear_frame sel (x y:S):state_frame y=state_frame x ->
cache_clear_of sel x ->cache_clear_of sel y.
Proof.
intros E H ws item L;apply(H ws item).
change(live_cache (state_frame x) ws item);rewrite <-E;exact L.
Qed.

Theorem origin_cache_clear head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop) sel:
mapped head ->
(forall a,payment_origin Live head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall last,live_history Live head last ->lower<clock last ->history_relocations head (clock last-1)) ->
cache_clear_of sel head ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin Live head a lower ->cache_clear_of sel a.
Proof.
intros M Stored Move Seed Bounds a (x & Prefix & On & Time & Eq & Hist).
apply(cache_clear_frame sel x a Eq).
clear a Eq.
induction Hist as[|a b P IH Past Enabled Step La Lb].
- exact(cache_clear_frame sel head (initial_frames head) eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock b<=clock a-1)in Le.
specialize(IH Past Enabled ltac:(lia)).
assert(Hb:live_history Live head b)by exact(history_next Live head a b P Past Enabled Step La Lb).
assert(Origin:payment_origin Live head a lower).
{ exists a;split;[exact Past|split;[exact Enabled|split;[lia|exact(conj eq_refl P)]]]. }
destruct(Stored a Origin)as(frames & (ws & item & _ & _ & Cache & Tables) & _).
intros w next New p len Sel c k Seg.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head a Past))as Ma.
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_iteration,dec_clock a) (proj1 Ma) eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct(classic(descriptor_change a b ws (table_address item)))as[Change|Same].
+ pose proof(Move b Hb ltac:(lia) a b Past Enabled Step On ltac:(lia) hp ws item next Ptr Cache New Change)as Carry.
destruct Tables as(h & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Bounds p len Sel)as(Lo & Size & End).
exact(Carry p len Lo ltac:(lia) ltac:(lia)(IH ws item Cache p len Sel)c k Seg).
+ pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache p len Sel c k Seg).
Qed.
End Qz3260.

Module Qz3261.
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
Import Qz1cba Qz25ce Qz5dc Qz2f4 Qz1c5 Qz1c6 Qz31a Qz316 Qz5da Qz13c1 Qzf43 Qzf Qz2a3 Qz5dd Qz78e Qz31f Qz7e Qz3259 Qz30f3 Qz40a Qz4b9 Qz1a3 Qz5.
Import Qz2ff Qz13e5 Qz2f5 Qz13e7 Qz2c4 Qz2b72 Qz2e8e Qz14e7 Qz162 Qz67b Qz17 Qz50 Qz4b Qz325a Qz19d Qz14e3 Qz1550 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example loop_checks:
forallb(excluded_entry history_loop_mark writer_family)(functions guestAst)=true /\
check_marks [] frame_loop=true /\writes_other_heap frame_loop=true /\
excludes_site mem_init_mark after_memory_init frame_loop=true /\history_loop_mark frame_loop=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example directory_checks:
forallb(entry_ok(strlit "bal_accounts")after_builder_name)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")after_builder_name frame_iteration=true /\
forallb(entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)after_builder_name frame_iteration=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma history_next_heap {F}(s t:state 64 F) hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
allocated_through (w2n hp)(globals t).
Proof.
intros Code H Cap On Run.
destruct loop_checks as(Table & Marks & Pure & NoInit & Mark).
assert(NoReset:forall p z a,reached frame_loop s p z ->calls_here p(strlit "mem_init")a ->False).
{ intros p z a Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(frame_loop_enter s On)as(w & Guard & NZ & Cl).
refine(runtime_heap_floor frame_loop s (w2n hp) Code NoReset history_loop_mark Table Marks Pure _
frame_loop t _ Mark).
- exists hp;exact(conj H(conj(N.le_refl _)Cap)).
- eapply reached_child;[apply reached_root|exact(while_next_run _ _ _ w None t Guard NZ Cl Run (or_introl eq_refl))].
Qed.

Lemma history_limit_same {F}(s t:state 64 F)dir ceiling:
state_frame t=state_frame s ->history_read_limit s dir ceiling ->history_read_limit t dir ceiling.
Proof.
intros E (hp & parts & records & zones & Dir & Reads).
exists hp,parts,records,zones;split.
- exact(catalog_directory_same_frame s t hp dir parts records zones E Dir).
- change(catalog_reads_before(state_frame t)hp dir parts records zones ceiling);now rewrite E.
Qed.

Import Qz30fd.
Section Prefix.
Context {F:Type}(Live:state 64 F->Prop)(s:state 64 F)(dir:word 64)(ceiling lower lo:N)(owns:word 64->N->Prop).

(* Select a directory witness at the incoming head. Only the words read
   through this witness and its index must survive an enabled iteration. *)
Definition history_read_writes:Prop:=
forall x y,Qzf43.driver_prefix s x ->live_history Live s x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<clock y ->Live x ->Live y ->
covered_reads dir lo ceiling owns x ->
exists hp parts records zones index,heap_ptr_at x hp /\w2n hp<=w2n heap_limit /\
history_frozen x dir ceiling parts records zones index /\
(forall b len,directory_read_piece x hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory y a=memory x a).

Theorem history_live_limit:
mapped s ->covered_reads dir lo ceiling owns s ->history_read_writes ->
forall x,live_history Live s x ->enters_loop frame_guard x=true ->lower<clock x ->
covered_reads dir lo ceiling owns x.
Proof.
intros M Seed Writes x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(covered_same dir lo ceiling owns s (initial_frames s) eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
specialize(IH On ltac:(lia)).
destruct(Writes a b Prefix P On Run Again Time La (Lb Again) IH)
as(hp & parts & records & zones & index & H & Cap & Frozen & Keep).
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached s a Prefix))as Ma.
destruct(history_next_heap a b hp (proj1 Ma) H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct directory_checks as(C & K & I & J).
exact(covered_step dir lo ceiling owns a b hp top parts records zones index IH Frozen Ma H Pt Grow D B
(run_keeps_key _ _ C (frame_iteration,dec_clock a)(proj1 Ma) K _ _ Run)
(run_keeps_key _ _ I (frame_iteration,dec_clock a)(proj1 Ma) J _ _ Run) Keep).
Qed.
End Prefix.
End Qz3261.

Module Qz3262.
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
Import Qz14be Qz1cba Qz13e7 Qz14e7 Qz154f Qzefa Qz50 Qz14e3 Qz5 Qz67b Qz9fd Qz162 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2692 Qz26f2 Qz2b65 Qz14e9 Qzc2d Qzc31.

Import Qz2b8a Qz2b95 Qz2b94 Qz2b66 Qz14e8 Qz17 Qz21b1.

Import Qz2b96 Qz30f3 Qz1431 Qz1430 Qz10a8.

(* Empty padding in the catalog need not be transported. A list header
   has 24 bytes, and even a single nonce has a 16-byte payload. *)
Definition live_zones (zs:list_zones):list_zones:=
fun ad j b n=>zs ad j b n /\16<=n.

Lemma retain_live_zones (s:S) hp dir ps rs zs:
catalog_directory s hp dir ps rs zs ->
catalog_directory s hp dir ps rs (live_zones zs).
Proof.
intros(H & Name & Low & Bounds & Index & [At Rc Cov Sep Pair Fit]).
refine(conj H(conj Name(conj Low(conj Bounds(conj Index _)))));constructor.
- intros ad A k;destruct(At ad A k)as(l & data & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span &
(p & m & Hd & L & U) & (q & r & Buf & B & E)).
exists l,data,n,cap;do 8(split;[assumption|]);split.
+ exists p,m;split;[split;[exact Hd|lia]|lia].
+ assert(Min:16<=account_list_width k)by(destruct k;cbn;lia).
exists q,r;split;[split;[exact Buf|nia]|lia].
- exact Rc.
- intros ad j b n A [Z _];exact(Cov ad j b n A Z).
- intros ad peer j b n A B [Z _];exact(Sep ad peer j b n A B Z).
- intros ad peer i j A B Diff b n p k [Z _] [W _];exact(Pair ad peer i j A B Diff b n p k Z W).
- intros ad j b n A [Z _];exact(Fit ad j b n A Z).
Qed.

Lemma zone_layout_move (s t:S) dir hp top parts records zones ws item next:
cache_zone_layout s dir ->live_cache s ws item ->live_cache t ws next ->cache_separation_step hp item next ->
catalog_directory s hp dir parts records zones ->
mapped s ->memaddrs t=memaddrs s ->be t=be s ->heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n,directory_read_piece s hp dir parts records zones b n ->
forall a,contained_word b n a ->memory t a=memory s a) ->
cache_zone_layout t dir.
Proof.
intros(h & ps & rs & zs & D & Gap) Before After Step Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold heap_ptr_at in P,Q;rewrite Q in P;injection P as <-.
exists top,ps,(necessary_record s hp dir),(live_zones zs);split.
- apply retain_live_zones.
refine(catalog_directory_piece_frame s t hp top dir ps ps _ zs
(minimize_directory s hp dir ps rs zs D) M Dom Byte H G (or_introl eq_refl) Tab _).
intros b n R;exact(Keep b n (necessary_piece s hp dir ps parts records zs zones b n Dir R)).
- intros w q Live c k Seg ad j b n A (Z & Size).
destruct(live_cache_unique t ws next w q After Live)as(-> & ->).
pose proof(A _ _ _ D)as RecordAt.
destruct D as(_ & _ & _ & Bounds & _ & [_ _ Cov _ _ Fit]).
destruct(Cov ad j b n RecordAt Z)as(x & m & R & L & U).
destruct(Bounds x m R)as(Low & _).
refine(Step b n ltac:(lia) Size (Fit ad j b n RecordAt Z) _ c k Seg).
intros u l I;exact(Gap ws item Before u l I ad j b n RecordAt Z).
Qed.
End Qz3262.

Module Qz3263.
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
Import Qz1cba Qz25ce Qz5dc Qz2f4 Qz1c5 Qz1c6 Qz31a Qz316 Qz5da Qz13c1 Qzf43 Qzf Qz2a3 Qz5dd Qz78e Qz31f Qz7e Qz3259 Qz30f3 Qz40a Qz4b9 Qz1a3 Qz5.
Import Qz2ff Qz13e5 Qz2f5 Qz13e7 Qz2c4 Qz2b72 Qz2e8e Qz14e7 Qz162 Qz67b Qz17 Qz50 Qz4b Qz325a Qz19d Qz14e3 Qz1550 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz3261 Qz30fd Qz3262 Qz2b96 Qz1cb6 Qz25ec.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma history_linked (Live:S->Prop) (s x:S):live_history Live s x ->Qzf43.driver_prefix s x.
Proof. intros H;destruct H;[constructor|econstructor 2;eassumption]. Qed.

(* The driver's read frame carries only the directory and list headers.
   Vector contents can change. Protect their addresses by applying the
   relocation result at the same live transition as the read frame. *)
Theorem history_live_zones (Live:S->Prop) head dir ceiling high lo owns:
mapped head ->covered_reads dir lo ceiling owns head ->cache_zone_layout head dir ->
history_read_writes Live head dir ceiling high lo owns ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->high+1<clock x ->
exists w item,live_cache x w item) ->
(forall last,live_history Live head last ->high+1<clock last ->history_relocations head (clock last-1)) ->
forall x,live_history Live head x ->enters_loop frame_guard x=true ->high+1<clock x ->
cache_zone_layout x dir.
Proof.
intros M Cover Seed Writes LiveAt Moves x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(zone_layout_same head (initial_frames head) dir eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(Hb:live_history Live head b)by exact(history_next Live head a b P Prefix On Run La Lb).
destruct(LiveAt a P On ltac:(lia))as(ws & item & Cache).
destruct(LiveAt b Hb Again Time)as(w & next & New).
pose proof(history_live_limit Live head dir ceiling high lo owns M Cover Writes a P On ltac:(lia))as Reads.
destruct(Writes a b Prefix P On Run Again ltac:(lia) La (Lb Again) Reads)
as(hp & parts & records & zones & index & H & Cap & (h & Dir & _) & Keep).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head a Prefix))as Ma.
destruct(history_next_heap a b hp (proj1 Ma) H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof Cache as(_ & _ & _ & _ & _ & K & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_iteration,dec_clock a) (proj1 Ma) eq_refl _ _ Run)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
refine(zone_layout_move a b dir hp top parts records zones ws item next (IH On ltac:(lia)) Cache New _
Dir Ma D B Pt Grow _ (fun p len J=>Keep p len(or_introl J))).
+ destruct(classic(descriptor_change a b ws (table_address item)))as[Change|Same].
* exact(Moves b Hb Time a b Prefix On Run Again ltac:(lia) hp ws item next H Cache New Change).
* pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
intros p len _ _ _ Gap;exact Gap.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (frame_iteration,dec_clock a)(proj1 Ma) _ _ _ Run);
vm_compute;reflexivity.
Qed.
End Qz3263.

Module Qz3264.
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
Import Qz18a0 Qzd62 Qz455 Qz18f8 Qz1735 Qz191e Qz17 Qz50 Qz30fa Qz1a7e Qz30ef Qz5 Qz67b Qz162 Qz189c.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem history_epilogue_words {F}(a ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qz455.epilogue_call,a)=(None,ep) ->
forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->
forall p,contained_word b len p ->memory ep p=memory a p.
Proof.
intros M Links Bounds (_ & _ & _ & addr & lo & prior & Low & State & Floor & _) Epi b len L Size End p Cell.
destruct(epilogue_exit a ep (proj1 M) Epi)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
- exact(f_equal(fun x=>memory x p)Eq).
- assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
pose proof(caller_table_links_frame a e Fe Links)as Le.
pose proof(rollback_live_p_frame a e bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first prior Fe State)as Live.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf addr msg fence first floor
Me Le Bounds (rollback_live_p_live e bs pl rows n bo arr tx first log(n2w 0) addr (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & _ & _ & Pass).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Fit & _) & _).
assert(Below:forall q,heap_ptr_at e q ->w2n b+len<=w2n q).
{ intros q Q;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr (BuilderKeyBuffer buf) msg fence first prior b len
Live (fun t I=>N.le_trans _ _ _ Low (Floor t I)) Le End)as Group.
exact(eq_trans(f_equal(fun x=>memory x p)Fl)
(eq_trans(proj2(Pass b len (fun _=>False)L Size Below Group)p Cell)(f_equal(fun x=>memory x p)Fe))).
Qed.
End Qz3264.

Module Qz3265.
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
Import Qz18a0 Qzd62 Qz455 Qz18f8 Qz1735 Qz191e Qz17 Qz50 Qz30fa Qz1a7e Qz30ef Qz5 Qz67b Qz162 Qz189c.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qz30fd Qz3264 Qz30f6 Qz40a Qz13e7 Qz2a5 Qz1a6b.
Section Frame.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered := (covered_reads dir lo (w2n tx) owns).

Lemma covered_band (s t:state 64 F):
mapped s ->covered s ->
(forall h,heap_ptr_at s h ->exists top,heap_ptr_at t top /\w2n h<=w2n top) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,owns b len ->lo<=w2n b ->w2n b+len<=w2n tx ->
forall a,contained_word b len a ->memory t a=memory s a) ->covered t.
Proof.
intros M Read Grow Dom Byte A I Keep.
pose proof Read as(h & parts & records & zones & ix & Ptr & Frozen & Span).
destruct(Grow h Ptr)as(top & End & G).
refine(covered_step dir lo (w2n tx) owns s t h top parts records zones ix Read Frozen M Ptr End G Dom Byte A I _).
intros b len P;destruct(Span b len P)as(O & L & H);exact(Keep b len O L H).
Qed.

Theorem covered_epilogue (a ep:state 64 F)bs pl rows n bo arr log buf msg fence first frames floor:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qz455.epilogue_call,a)=(None,ep) ->
(forall b len,owns b len ->88<=w2n b /\24<=len) ->
covered a ->covered ep.
Proof.
intros M Links Bounds Storage Epi Sizes Read.
destruct(evaluate_invariants _ _ _ _ Epi)as(Dom & _ & Byte & _).
refine(covered_band a ep M Read _ Dom Byte _ _ _).
- intros h H.
pose proof Storage as((ws & item & _ & _ & _ & hp & _ & _ & _ & Q & _ & Max & _) & _).
unfold heap_ptr_at in Q,H;rewrite H in Q;injection Q as <-.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Bounds Links Storage Epi)as(_ & (_ & _ & _ & Lift) & _).
destruct(Lift (w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top & Stop & G & _).
exists top;auto.
- refine(full_globals_sound _ _ (preserves_key_sound _ 18) _ _ a ep _ (proj1 M) Epi);vm_compute;reflexivity.
- refine(full_globals_sound _ _ (preserves_key_sound _ 18) _ _ a ep _ (proj1 M) Epi);vm_compute;reflexivity.
- intros b len O _ Hi;destruct(Sizes b len O)as(L & Size).
exact(history_epilogue_words a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Links Bounds Storage Epi b len L Size Hi).
Qed.
End Frame.
End Qz3265.

Module Qz3266.
Import Qz31f.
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
Import Qz18a0 Qzd62 Qz455 Qz18f8 Qz1735 Qz191e Qz17 Qz50 Qz30fa Qz1a7e Qz30ef Qz5 Qz67b Qz162 Qz189c.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qz30fd Qz3265 Qz13e7 Qz2ff Qz1a3 Qz100d Qz1ea0 Qz34d Qz44f Qz203b Qz2039 Qzdf8 Qzf02.
Section Switch.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered := (covered_reads dir lo (w2n tx) owns).

Lemma covered_switch (s x:state 64 F):
mapped s ->mapped x ->be x=be s ->memory x=memory s ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals s)k) ->
covered s ->covered x.
Proof.
intros M X Byte Mem Keys C.
refine(covered_band dir tx lo owns s x M C _ (eq_trans(proj2 X)(eq_sym(proj2 M))) Byte _ _ _).
- intros h H;exists h;split;[unfold heap_ptr_at;rewrite Keys by discriminate;exact H|lia].
- apply Keys;discriminate.
- apply Keys;discriminate.
- now rewrite Mem.
Qed.

Definition creation_coverage (en:state 64 F):=
forall sn mid,lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->covered mid.

Lemma covered_finish_sites (en x:state 64 F) site f args:
mapped en ->covered en ->creation_coverage en ->
f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success" ->
lreach Qz34d.finish_body en site x ->calls_here site f args ->covered x.
Proof.
intros M C Pre K At Here.
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qzdf8.reached_byte_order _ _ _ _ Path)as Byte.
assert(Step:forall sn mid,lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->memory x=memory mid ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k) ->covered x).
{ intros sn mid Lex E Ch Run Mem Keys.
assert(S:mapped sn)by(change(mapped(state_frame sn));now rewrite E).
refine(covered_switch mid x (mapped_preserved _ _ _ _ Run S) X _ Mem Keys (Pre sn mid Lex E Ch Run)).
rewrite Byte,(Qzf02.evaluated_byte_order _ _ _ _ Run).
exact(f_equal (@be _ _)(eq_sym E)). }
destruct K as[->| ->].
- destruct(finish_rollback_message_reach en x site args At Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
+ destruct(finish_rollback_creation en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & _ & Keys & -> & _).
exact(Step sn mid Lex E Ch Run Mem Keys).
+ exact(covered_switch en ds M X Byte Mem Keys C).
- destruct(finish_incorporate_message_reach en x site args At Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
+ destruct(finish_incorporate_creation en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & _ & Keys & -> & _).
exact(Step sn mid Lex E Ch Run Mem Keys).
+ exact(covered_switch en ds M X Byte Mem Keys C).
Qed.
End Switch.
End Qz3266.

Module Qz3267.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1757.
Import Qz170c Qz11fa Qz1758 Qz1656 Qz14e8 Qz14e7 Qzd60.
Import Qz14e9.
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
Import Qz14be Qzd6b Qz2640 Qz1a5b Qz13e7 Qzd62 Qz14e8 Qz14d5 Qz3 Qz2a5 Qz1 Qz14e7 Qz1715 Qz191e Qz1757 Qz15e6 Qz260 Qz17 Qz15c4 Qz1e49 Qz50 Qz30f8 Qz1a75 Qz1a76 Qz15ba Qz18a4 Qzdeb Qzefd Qz1684 Qzf0b Qz5 Qz67b Qz9fd Qz162 Qz9f7.
Import Qz14f3 Qz1550 Qz18b3.
Import Qzc2d Qz14e9 Qz2e76 Qz19a2 Qzd6c Qz1441 Qz18f8 Qz9ec Qz4b.
Import Qz21c2 Qzd57.
Import Qzefa Qz1444 Qz14e3 Qz30fc.

Import Qz2b72 Qz30fd Qz154f.
Open Scope N_scope.
(* A catalog may contain additional records not referenced by the
   directory. Frame just the common records and the unique index. *)
Theorem frozen_cold_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm ceiling more others zs ix:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->memaddrs t=memaddrs s ->be t=be s ->

history_frozen s dir ceiling more others zs ix ->
(forall b len,directory_read_piece s hp dir more others zs b len \/instance_segments ix b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M (h & parts & records & zones & os & fs & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Registered & IndexAway)
(Ptr & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds) Cold Stop Grow Accounts Key Dom Byte (m & Alt & AltLimit & Id & Live) Keep.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Full:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
assert(EqB:os=old).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply Cold;right;right;right;exists r,b,len;auto. }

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
pose proof(catalog_directory_piece_frame s t hp top dir parts parts common zones Both M Dom Byte Stop Grow (or_introl eq_refl)Accounts Pieces)as Dt.
exists top,parts,common,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;now left]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;right;now left]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact(runtime_group_data_frame s t hp top _ _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
* intros r I Case;refine(joint_ready_frame s t hp top r _ Grow Dom Byte (fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Cold;right;left.
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.

* split;[intros r I b len P;exact(Shrink b len (Sep r I b len P))|].
split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]].
-- exact(joint_ready_frame s t hp top index Ready Grow Dom Byte (fun b len a S=>Keep b len(or_intror S)a)).
-- split;[exact Apart|split;[exact Scratch|split]].
++ intros b len P;exact(Shrink b len (Safe b len P)).
++ split.
** destruct Floor as(L & R & Z);split;[exact L|split].
--- intros ad [AA _];exact(R ad AA).
--- intros ad k b len [AA _];exact(Z ad k b len AA).
** split;[exact(N.le_trans _ _ _ Bound Grow)|split].
--- destruct Regions as(C & D & E & G & I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ D)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
--- exact(conj(Shrink _ _ Registered)IndexAway).
Qed.
End Qz3267.

Module Qz3268.
Import Qz13e7 Qz14e7.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qzefa Qz6b0 Qz9fa.

Import Qz3267 Qz30fd Qz30dc Qz170c Qz18a4 Qz189c Qzd5f Qz1f4d.
Lemma keep_lookup_rows {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns:
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
forall (t:state 64 F) stop,heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
intros t stop Stop Al Span BG TG Dom Byte Keep.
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




Theorem success_registered_cells {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent:
mapped s ->owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
caller_table_links s ->covered_reads dir (w2n arr+128) (w2n tx) owns s ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence a ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links t.
Proof.
intros M Layout (_ & Cat) Links (h & parts & records & zones & ix & Ptr & Frozen & Span) End Al Grow Keys Dom Byte Keep.
pose proof Layout as(H & _ & _ & _ & Fit & _ & _ & _ & Bs & Ts & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep;left;left;left.
destruct C as[B|[T|[MsgCell|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- split.
+ refine(keep_lookup_rows s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;apply Keep;left;left;now left.
+ refine(frozen_cold_catalog s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm
(w2n tx) parts records zones ix M Cat Layout Cold End (proj1 Grow) (Keys _ _) (Keys _ _) Dom Byte Frozen _).
* cbn;tauto.
* cbn;tauto.
* intros b len P a C;apply Keep;right;pose proof(Span b len P)as(_ & _ & Hi).
unfold contained_word in C;lia.
- exact(payment_cold_growth s t bs tx msg fence first hp top old fresh warm owns Layout Cold End (proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts) Dom Byte Links).
Qed.
End Qz3268.

Module Qz3269.
Import Qz11d3.
Import Qz3240 Qz11fa Qz170c.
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
Import Qz2f9 Qz1f4f Qz1f4d Qz1f4e Qz3 Qz1 Qz1964 Qz12c7 Qz2bc Qze5 Qz1b09 Qzd8a Qz203b Qz11f8 Qz45b Qz11fc Qz17 Qzed4 Qz1adc Qz945 Qz1adf Qz31f Qz7e Qz30e0 Qz18a4 Qz1b90 Qz5 Qz100d Qz1ae7 Qz1ad9 Qz479 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qzef9 Qz306e Qz3054.
Import extra.
Import SourceSemantics.

Import Qzd6b Qz18a0 Qz1a59 Qzd62 Qz2b2 Qzedb Qz2ea9 Qz3060 Qz18bb Qzd6c Qz9ec Qz6b0.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Lemma history_success_cells(u z:state 64 F) child parent ls rv hp old fresh warm:
let en:=set_locals ls(dec_clock u)in
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->
has_word u(strlit "child")child ->has_word en(strlit "child")child ->
active_child u parent ->empty_word u ->lookup_handles u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
history_parent_packet bs tx msg fence first u parent ->
owned_rollback_layout en bs tx msg fence first hp old fresh warm owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached incorporate_success_call u(function_body guestFn_incorporate_child_on_success)en ->
evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->
forall watch,beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence watch ->memory z watch=memory en watch.
Proof.
intros en M Fr Gap Ch Ch' Ev Empty Handles (previous & rest & Pl & Cur & Pk & C & Logs) Rows Cover Visit Run.
assert(Stack:startup_stack u parent previous)by exact(conj Ev(conj Cur(conj Empty Pl))).
assert(I:indexed_stack_state u parent previous bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)by exact(conj Stack Handles).
assert(L:indexed_lookup_layout u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm).
{ split;[|exact Handles].
pose proof Rows as(Ptr & Al & Max & _).
refine(runtime_lookup_layout_frame en u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm
_ Ptr Al (conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl)).
destruct Rows as(H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
unfold runtime_lookup_layout;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros r I0;destruct(proj1 Gr r I0)as(Ready & Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg). }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
destruct(reserved_log_facts u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first parent previous Fr Pk FM
ltac:(change(w2n hp<=scratchStart)in Limit;lia) Logs)as(Own & Floor).
destruct(beacon_success_sites u child parent previous bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
((parent,previous)::rest) C (or_introl eq_refl) Pk M Fr Gap Ch I Own Floor hp old fresh warm L)as(Log & Union).
set(R:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence).
assert(Entry:owned_merge_log en parent R).
{ destruct Log as(l & data & count & cap & Slot & Vec & Rest).
exists l,data,count,cap;exact(conj Slot(conj Vec Rest)). }
pose proof(success_layout_away u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a [B|B];[exact(parent_log_band u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [[Read| ->]|Early].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all: change(w2n hp<=scratchStart)in Limit;
split;[intros i J;apply scratch_frame_slot_disjoint;[exact Fr|cbn in J;intuition lia|lia]|
apply scratch_frame_slot_disjoint;[exact Fr|lia|lia]]. }

exact(success_body_owned_log_frame u en z parent child hp rv R M Visit Fr Gap (proj1(proj1 I)) (proj1(proj1 I)) Ch'
Ptr Limit Band (or_introl(or_intror eq_refl)) Away Entry Union Run).
Qed.

End Body.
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


Import Qz3240 Qz3268 Qz30fd Qz1a3 Qz4b Qz3241 Qz204d Qz1ea2 Qz2f0 Qz11d3 Qz170c Qz18bb.
Section Body.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma nonempty_success (en x z:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt r:
finish_entry_facts en child rec parent prev ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
lreach (function_body guestFn_finish_child) en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
Qz7e.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links call ->
covered_reads dir (w2n arr+128) (w2n tx) owns call ->
forall ev,active_child x ev ->
(frame_record ev ->history_parent_packet bs tx msg fence first x ev) ->
payment_merge_post bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call.
Proof.
intros Facts Cover KeyGap Lex Here Enter call Body End R Reads ev Active Packet.
destruct Facts as(_ & _ & _ & ew & _ & _ & _ & _ & _ & M & Ev & Cur & _ & Slot & _ & Placed & Low & High & _ & _ & _ & _ & _ & _ & _ & Emp & _).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
assert(Empty:empty_word x)by exact(reached_global_word _ _ _ _ _ (lreach_reached _ _ _ _ Lex)(ex_intro _ ew Emp)).
assert(Args:has_word x(strlit "child")child /\active_child x parent /\site=incorporate_success_call).
{ destruct(finish_incorporate_message_reach en x site args Lex Here)as[Arm|(ds & P & _ & Switch & _ & -> & Eq)].
- destruct(finish_incorporate_creation en x site args Lex Here Arm)as(sn & mid & ds & v & _ & _ & _ & _ & P & _ & Switch & _ & -> & Eq).
split;[|exact(conj(Switch rec parent Cur Slot)Eq)].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child en ds P);exact Ev.
- split;[unfold has_word;rewrite(dispatch_child en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot)Eq)]. }
destruct Args as(Ch & Actual & ->).
unfold active_child in Actual,Active;rewrite Actual in Active;injection Active as <-.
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
destruct(checked_success_heap_growth success call z hp _ (proj1 body_checks) Mx H Al Lim Body Logic.I)as(top & Stop & Align & Grow).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(history_success_cells bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles (Packet Placed) L Cover Visit Body)as Keep.
split.
2:{ intros a LowA;apply Keep;right;pose proof L as(_ & _ & _ & _ & F & _);lia. }
refine(success_registered_cells call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent
Mx L (proj1 R) (proj2 R) Reads Stop Align Grow _ Dom Byte Keep).
- intros key I;pose proof(proj1(forallb_forall _ _)(proj2 body_checks)key I)as OK.
apply andb_true_iff in OK as(Closed & Check);exact(Qz2f5.run_keeps_key key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body).
Qed.
End Body.
End Qz3269.

Module Qz326a.
Import Qz1f55 Qzf43 Qz1c6 Qz51.
Import Qzed7 Qz31f Qz45f Qzed4 Qz1960 Qz945.
Import Qz195b Qz17b9 Qz1c2b Qz1ea0 Qz100d Qz2020 Qz30df Qz30dd Qz1b3f Qz202b Qz30de Qz1709 Qz1964.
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
Import Qzd6b Qz18a0 Qz1a6b Qz2304 Qzd62 Qzdb Qz454 Qz455 Qz1 Qz18f8 Qz44f Qz34d Qz44c Qz150 Qz1c5 Qz1c6 Qz2e3 Qz45b Qzf Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz50 Qz30f6 Qz3241 Qz30fd Qz324a Qz2e8f Qz30e0 Qz2e8c Qz30e8 Qz2e8e Qz306d Qz30f2 Qz30ef Qz18a4 Qz1a3 Qz5 Qz67b Qz189c.
Import Qz3254 Qz3255 Qz1d Qz436 Qzd68.
Import Qz3256.
Import Qz3248 Qz2ea8 Qz1b90 Qz1b0a Qze5.
Import Qz2e8a Qz2463 Qz9ff Qz1a59 Qzf0b Qz4b Qzde9 Qzd8a Qz3.
Import Qz3253.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).

Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


(* Only these three non-local calls remain after the two creation
   callbacks. Check the partition against the actual finish whitelist. *)
Definition light_call f :=
bool_decide(f=strlit "set_retdata") || bool_decide(f=strlit "rollback_child_access") ||
bool_decide(f=strlit "incorporate_child_on_success").
Lemma other_light f:finish_allow f=true ->classify_finish f=finish_other ->
f<>strlit "state_restore" ->f<>strlit "create_finish" ->light_call f=true.
Proof.
assert(Test:List.forallb (fun g=>match classify_finish g with
|finish_other=>bool_decide(g=strlit "state_restore") || bool_decide(g=strlit "create_finish") || light_call g
|_=>true end) finish_names=true)by(vm_compute;reflexivity).
unfold finish_allow;rewrite List.existsb_exists;rewrite List.forallb_forall in Test.
intros (g & In & E) Class A B;apply bool_decide_spec in E;subst g.
specialize(Test f In);rewrite Class in Test.
apply orb_true_iff in Test as[T|T];[|exact T].
apply orb_true_iff in T as[T|T];apply bool_decide_spec in T;contradiction.
Qed.

Definition light_writers(en:state 64 HostMemory.HostMemory) lower :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz34d.finish_body en site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->G call ->
match classify_finish f with
|finish_other=>light_call f=true ->forall ev,active_child x ev ->
if bool_decide(f=strlit "set_retdata") then
args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
registered_return_buffer bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev
else if bool_decide(f=strlit "rollback_child_access") then
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
payment_rollback_post bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns call z
else ~empty_merge_input call ev ->payment_merge_post bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call
|finish_stack=>forall ev,active_child x ev ->writable_stack x ev
|finish_copy=>finish_copy_layout x args
|_=>True end.

Lemma light_sound start pre a ep en lower:
mapped a ->state_frame pre=state_frame a ->banked_buffer_head start pre ->
epilogue_protected a ep ->eval ep kind_test=Some(ValWord(n2w 0)) ->state_frame en=state_frame ep ->
mapped en ->light_writers en lower ->
payment_finish_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros Ma Same Bank Protected Kind Entry M Sites.
pose proof(epilogue_trans pre a en(epilogue_frame pre a(eq_sym Same))
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as Through.
destruct(selected_parent start pre ep en Bank Kind Entry Through)
as(child & rec & parent & prev & kind & pm & rest & Chain & Link & _ & Fc & _ & _ & _ & Fp & _ & Act & Cur & Par & _).
intros site f args x body ls rt r z Pick Lex Here Enter call Eval End Time.
destruct(finish_frame_lexical en x site child rec parent(proj1 M) Act Cur Par Fc Fp Lex)as(ev & Ev & Fr).
pose proof(Sites site f args x body ls rt r z Pick Lex Here Enter Eval End Time)as Site.
unfold finish_layout;destruct(classify_finish f)eqn:Class;try exact Logic.I.
- intro R;exists ev;exact(conj Ev(conj Fr(Site R ev Ev))).
- exact Site.
- intros Diff No;pose proof(other_light f Pick Class Diff No)as Allowed.
unfold payment_other_finish.
pose proof(fun R=>Site R Allowed ev Ev)as S.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret.
+ intros R;exists ev;exact(conj Ev(conj Fr(S R))).
+ destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Undo.
* intros Snap R;exact(S R Snap).
* unfold light_call in Allowed;rewrite Ret,Undo in Allowed;cbn in Allowed;rewrite Allowed.
intros R;exists ev;exact(conj Ev(conj Fr(S R))).
Qed.

Definition light_inputs (start s ep:state 64 HostMemory.HostMemory) lower :=
forall pre,live_history L s pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached child_arm ep Qz34d.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) Qz34d.finish_body en ->state_frame en=state_frame ep ->
epilogue_protected pre en ->mapped en ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
light_writers en lower /\driver_stack_placed z.

Lemma light_inputs_sound start s a ep lower:
mapped s ->reached driver s frame_finish_select a ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall u,payment_origin L s u lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first u frames) ->
payment_origin L s a lower ->L a ->evaluate(Qz455.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->light_inputs start s ep lower ->
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower.
Proof.
intros M At Geo Heads Stored Origin Live Epi Kind Inputs en r z Here Edge Entry Run End Time Ge.
destruct(Stored a Origin)as(frames & Head).
destruct Origin as(pre & Past & On & Cut & Same & Hist).
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(Heads pre Hist On Cut)as Ready.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor
Ma Geo (proj2(proj1 Live)) Head Epi)as(_ & Protected & _).
pose proof(epilogue_trans pre a en(epilogue_frame pre a Same)
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as Through.
pose proof(path_mapped _ _ _ _ (mapped_preserved _ _ _ _ Epi Ma) Here)as Men.
destruct(Inputs pre Hist On Cut Ready en r z Here Edge Entry Through Men Run End Time Ge)as(Writers & Stack).
exact(conj(light_sound start pre a ep en lower Ma (eq_sym Same) (proj1(proj1 Ready)) Protected Kind Entry Men Writers) Stack).
Qed.
End Driver.
End Qz326a.

Module Qz326b.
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
Import Qz1e9e Qz1ea0 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz2be Qz47f Qz487 Qz2bc Qz120d Qzdb Qzd9 Qze5 Qzd8a Qz31f Qzedb Qzed7 Qz17 Qzef9 Qz2b2 Qz162 Qz5 Qz3 Qz7e Qz324 Qz1 Qz2ff Qz1a3 Qz29f Qz843 Qz1197.
Import Qz1ea1 Qz1b Qz1c51 Qz1ea2 Qz50.

Import Qz1e9f Qz201d Qz485.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz201e Qz2037 Qz1ad9.
Import mlstring.
Import ListNotations.

Lemma failed_zero_capacity {F}(ds a b c:state 64 F) parent ev:
mapped ds ->active_child ds parent ->frame_record parent ->gas_cell ds parent 216=panSem.Word(n2w 0) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent ->
evaluate(child_merge_call,a)=(None,b) ->evaluate(refund_if_charged,b)=(None,c) ->
active_child c ev ->gas_cell c ev 216=panSem.Word(n2w 0).
Proof.
intros M A Fr Zero Roll Keep Merge Refund Ev.
assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
pose proof(pre_keys rollback_child_call _ _ _(proj1 M) ltac:(cbn;tauto) Roll)as Ka.
pose proof(pre_keys failed_accounting _ _ _(proj1 Ma) ltac:(cbn;tauto) Acc)as Kc.
pose proof(accounting_parent_fields a c parent None(proj1 Ma)(kept_active _ _ _ Ka A) Fr Acc)as Pc.
pose proof(kept_active _ _ _(keys_trans _ _ _ Ka Kc) A)as E.
unfold active_child in E,Ev;rewrite E in Ev;injection Ev as <-.
rewrite(Pc 216 ltac:(cbn;tauto)),(Keep 216 ltac:(cbn;tauto));exact Zero.
Qed.

(* On a nonliteral set_retdata the suspended capacity is still zero.
   Success in the creation arm uses the literal empty buffer instead. *)
Lemma nonliteral_capacity {F}(fin x:state 64 F) site args rec parent ev:
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell fin rec 0=panSem.Word parent ->frame_record parent ->
gas_cell fin parent 216=panSem.Word(n2w 0) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid parent 216=panSem.Word(n2w 0)) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)fin site x ->calls_here site(strlit "set_retdata")args ->
active_child x ev ->args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
gas_cell x ev 216=panSem.Word(n2w 0).
Proof.
intros M Cur Word Fr Zero Roll Merge Creation CRoll At Here Ev Nonliteral.
destruct(finish_retdata_message_reach fin x site args At Here)as[Kind|(ds & Pds & Mem & EvF & Keys & Pre)].
- destruct(finish_retdata_creation fin x site args At Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Pre).
destruct Pre as[(a & b & c & Ea & Eb & Ec & -> & Hq)|(a & Ea & -> & Hq)].
+ pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ F5))as Ms.
refine(failed_zero_capacity (set_var(strlit "empty")v ds) a b c parent ev
(conj(proj1 Ms)(proj2 Ms)) (F7 rec parent Cur Word) Fr _ Ea (CRoll ds v a F5 Ea) Eb Ec Ev).
change(gas_cell ds parent 216=panSem.Word(n2w 0));unfold gas_cell;rewrite F6;exact(Creation sn mid F1 F2 F3 F4).
+ rewrite Hq,creation_set_retdata_shape in Here;destruct Here as(_ & <-);contradiction.
- pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Md.
assert(Z:gas_cell ds parent 216=panSem.Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact Zero).
destruct Pre as[(a & b & c & Ea & Eb & Ec & -> & Hq)|(a & Ea & Pa & -> & Hq)].
+ exact(failed_zero_capacity ds a b c parent ev Md(EvF rec parent Cur Word) Fr Z Ea(Roll ds a Pds Mem Ea)Eb Ec Ev).
+ pose proof(pre_keys incorporate_success_call _ _ _(proj1 Md) ltac:(cbn;tauto) Ea)as Ka.
pose proof(kept_active ds a parent Ka(EvF rec parent Cur Word))as E.
unfold active_child in E,Ev;rewrite E in Ev;injection Ev as <-.
rewrite(Merge ds a Pds Mem Ea 216 ltac:(cbn;tauto));exact Z.
Qed.
End Qz326b.

Module Qz326c.
Import Qz1f55 Qzf43 Qz1c6 Qz51.
Import Qzed7 Qz31f Qz45f Qzed4 Qz1960 Qz945.
Import Qz195b Qz17b9 Qz1c2b Qz1ea0 Qz100d Qz2020 Qz30df Qz30dd Qz1b3f Qz202b Qz30de Qz1709 Qz1964.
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
Import Qzd6b Qz18a0 Qz1a6b Qz2304 Qzd62 Qzdb Qz454 Qz455 Qz1 Qz18f8 Qz44f Qz34d Qz44c Qz150 Qz1c5 Qz1c6 Qz2e3 Qz45b Qzf Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz50 Qz30f6 Qz3241 Qz30fd Qz324a Qz2e8f Qz30e0 Qz2e8c Qz30e8 Qz2e8e Qz306d Qz30f2 Qz30ef Qz18a4 Qz1a3 Qz5 Qz67b Qz189c.
Import Qz3254 Qz3255 Qz1d Qz436 Qzd68.
Import Qz3256.
Import Qz3248 Qz2ea8 Qz1b90 Qz1b0a Qze5.
Import Qz2e8a Qz2463 Qz9ff Qz1a59 Qzf0b Qz4b Qzde9 Qzd8a Qz3.
Import Qz3253.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz326a Qz326b Qz204d Qz201a Qz201d Qz1c51 Qz195c Qz288c Qzf4e Qz2ff9 Qz4ac Qz60f Qz4b Qz22 Qzedb.
Local Opaque guestAst.

Import extra.
Import Qz1ea2 Qz2039 Qz47e Qz47f Qzdf8 Qzf02 Qz2f9 Qzefc.
Local Opaque guestAst.
Lemma rollback_site_operand(fin x:state 64 HostMemory.HostMemory) child rec parent prev site args:
finish_entry_facts fin child rec parent prev ->
lreach Qz34d.finish_body fin site x ->calls_here site(strlit "rollback_child_access")args ->
extra.OPT_MMAP(eval x)args=Some[ValWord child] /\rollback_ready x child /\
active_child x parent /\(memory x=memory fin \/exists sn mid,
lreach Qz34d.finish_body fin creation_finish_prefix sn /\state_frame sn=state_frame fin /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\memory x=memory mid).
Proof.
intros Facts At Here.
destruct Facts as(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38).
rename H1 into M,H2 into Ev,H36 into ReadyFin,H37 into ReadyC.
destruct(finish_rollback_message_reach fin x site args At Here)as[Kind|(ds & Pds & Mem & EvF & Keys & -> & Hq)].
- destruct(finish_rollback_creation fin x site args At Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & -> & Hq).
rewrite Hq in Here;unfold rollback_child_call,unary_statement in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite F2;exact(proj1 M)).
assert(Rx:rollback_ready(set_var(strlit "empty")v ds)child).
{ apply(rollback_ready_frame mid _ child).
- exact F6.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(state_frame sn)=ordinaryDomain);rewrite F2;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(mapped_preserved _ _ _ _ F4 Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ F5)),(evaluated_byte_order _ _ _ _ F4).
change(be fin=be(state_frame sn));rewrite F2;reflexivity.
- exact(ReadyC sn mid F1 F2 F4). }
refine(conj Args(conj Rx(conj(F7 rec parent H3 H5)(or_intror _))));exists sn,mid;auto.
- rewrite Hq in Here;unfold rollback_child_call,unary_statement in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(dispatch_child fin ds Pds),Ev;reflexivity).
assert(Rd:rollback_ready ds child)by(apply(rollback_ready_frame fin ds child Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ Pds))|exact ReadyFin]).
exact(conj Args(conj Rd(conj(EvF rec parent H3 H5)(or_introl Mem)))).

Qed.

Lemma rollback_site_rows(fin x:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt:
finish_entry_facts fin child rec parent prev ->
lreach Qz34d.finish_body fin site x ->calls_here site(strlit "rollback_child_access")args ->
Qz7e.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
has_word call(strlit "child")child /\active_child x parent /\
exists hp ac sk,child_access_rows call hp child ac sk /\w2n hp<=w2n child.
Proof.
intros Facts At Here Enter call Diff.
destruct(rollback_site_operand fin x child rec parent prev site args Facts At Here)as(Args & Ready & Active & _).
destruct Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & _).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct Enter as(vs & A0 & Lk & _);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP guest_table(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & ->).
rewrite A0 in Args;injection Args as Hm;subst m.
assert(Ch:has_word call(strlit "child")child)by exact Lm.
refine(conj Ch(conj Active _)).
destruct(rollback_ready_frame x call child eq_refl eq_refl eq_refl Ready)as[Snap|Rows];[|exact Rows].
exfalso;apply Diff;exists child;exact(conj Ch Snap).
Qed.
End Qz326c.

Module Qz326d.
Import Qz1 Qze5 Qzefc Qzf0a Qz4b.
Import Qz30fd Qz3267 Qzd57.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz6b5 Qzdb Qz3 Qz2a5 Qz46 Qz11fa Qz17 Qz1c2f Qz10 Qzefa Qz202b Qz18a4 Qz170c Qz5 Qz67b Qz9fd Qzc Qz6b0 Qz162 Qz1175 Qzd66 Qz889 Qze55 Qze1d Qz189c.
Open Scope N_scope.

Import Qz30dc.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(lo ceiling:N).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Theorem frozen_access_rollback z rv ch h ac sk:
mapped call ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
has_word call(strlit "child")ch ->frame_record ch ->
child_access_rows call h ch ac sk ->child_message_links call ch msg ->
covered_reads dir lo ceiling owns call ->
evaluate(function_body guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->
reg call /\caller_table_links call ->reg z /\caller_table_links z.
Proof.
intros M Bs Tx Msg Ch Fr Access Links (p & parts & records & zones & ix & Ptr & Frozen & Span) Run ((Tables & Catalog) & Prev).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)call)as(k & Work).
destruct(owned_access_rollback call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)
as(_ & Post & Keep & _ & hp & old & fresh & Layout & Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall key,FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ call z _ (proj1 M) Run);vm_compute;reflexivity. }
split;[split;[exact Post|]|exact(payment_cold_links call z bs tx msg fence first hp old fresh [ac;sk] owns Layout Cold Keys Dom Byte Prev)].
pose proof(proj1 Layout)as HP;unfold heap_ptr_at in Ptr,HP;rewrite HP in Ptr;injection Ptr as <-.
refine(frozen_cold_catalog call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp hp old fresh [ac;sk]
ceiling parts records zones ix M Catalog Layout Cold _ (N.le_refl _) (Keys _) (Keys _) Dom Byte Frozen _).
- unfold heap_ptr_at;rewrite Keys;exact HP.
- intros b len P a;exact(Keep b len a(proj1(Span b len P))).
Qed.
End Rollback.
End Qz326d.

Module Qz326e.
Import Qz12c7.
Import Qz1f55 Qzf43 Qz1c6 Qz51.
Import Qzed7 Qz31f Qz45f Qzed4 Qz1960 Qz945.
Import Qz195b Qz17b9 Qz1c2b Qz1ea0 Qz100d Qz2020 Qz30df Qz30dd Qz1b3f Qz202b Qz30de Qz1709 Qz1964.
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
Import Qzd6b Qz18a0 Qz1a6b Qz2304 Qzd62 Qzdb Qz454 Qz455 Qz1 Qz18f8 Qz44f Qz34d Qz44c Qz150 Qz1c5 Qz1c6 Qz2e3 Qz45b Qzf Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz50 Qz30f6 Qz3241 Qz30fd Qz324a Qz2e8f Qz30e0 Qz2e8c Qz30e8 Qz2e8e Qz306d Qz30f2 Qz30ef Qz18a4 Qz1a3 Qz5 Qz67b Qz189c.
Import Qz3254 Qz3255 Qz1d Qz436 Qzd68.
Import Qz3256.
Import Qz3248 Qz2ea8 Qz1b90 Qz1b0a Qze5.
Import Qz2e8a Qz2463 Qz9ff Qz1a59 Qzf0b Qz4b Qzde9 Qzd8a Qz3.
Import Qz3253.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz326a Qz326b Qz204d Qz201a Qz201d Qz1c51 Qz195c Qz288c Qzf4e Qz2ff9 Qz4ac Qz60f Qz4b Qz22 Qzedb.
Local Opaque guestAst.

Import extra.
Import Qz1ea2 Qz2039 Qz47e Qz47f Qzdf8 Qzf02 Qz2f9 Qzefc.
Local Opaque guestAst.

Import Qz326c Qz326d Qzf0a Qzefc.
Section Rollback.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Theorem history_rollback_changed(fin x:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt r z:
finish_entry_facts fin child rec parent prev ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
child_message_links fin child msg ->
lreach Qz34d.finish_body fin site x ->calls_here site(strlit "rollback_child_access")args ->
Qz7e.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->G call ->
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
(forall sn mid,lreach Qz34d.finish_body fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
memory x=memory mid ->child_message_links mid child msg) ->
covered_reads dir (w2n arr+128) (w2n tx) owns call ->
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
exists kid h ac sk,has_word call(strlit "child")kid /\frame_record kid /\
child_access_rows call h kid ac sk /\child_message_links call kid msg /\G z.
Proof.
intros Facts Cover Links At Here Enter call Body End R Diff Creation Reads.
destruct(rollback_site_rows fin x child rec parent prev site args body ls rt Facts At Here Enter Diff)as(Ch & _ & h & ac & sk & Rows & _).
destruct(rollback_site_operand fin x child rec parent prev site args Facts At Here)as(_ & _ & _ & Source).
destruct Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & _ & _ & _ & _ & Fr & _).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;right;auto).
assert(Msg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(L:child_message_links call child msg).
{ destruct Source as[Same|(sn & mid & Path & Eq & Local & Run & Same)].
- exact(child_message_links_frame fin call child msg Same Links).
- exact(child_message_links_frame mid call child msg Same (Creation sn mid Path Eq Local Run Same)). }
split;[exact Bs|split;[exact Tx|split;[exact Msg|]]].
exists child,h,ac,sk;split;[exact Ch|split;[exact Fr|split;[exact Rows|split;[exact L|]]]].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "rollback_child_access") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;exact(frozen_access_rollback call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns (w2n arr+128) (w2n tx) z rv child h ac sk Mx Bs Tx Msg Ch Fr Rows L Reads Body R).
Qed.
End Rollback.
End Qz326e.

Module Qz326f.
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
Import Qz1e9e Qz1ea0 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz2be Qz487 Qz2bc Qz120d Qzdb Qzd9 Qze5 Qzd8a Qz31f Qzedb Qzed7 Qz17 Qzef9 Qz2b2 Qz162 Qz5 Qz3 Qz7e Qz324 Qz1 Qz2ff Qz1a3 Qz29f Qz843 Qz1197.
Import Qz1ea1 Qz1b Qz1c51 Qz1ea2 Qz50.


Import Qz201e Qz1e9f Qz201d Qz485 Qz47f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The only rollback_child_access calls in finish_child: the first call of the failed message / failed creation arm. *)
Lemma rollback_creation_failed {F}(e u:state 64 F) q args child:
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "rollback_child_access")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
gas_cell u child 160<>panSem.Word(n2w 0).
Proof.
intros Active R Here(ds0 & w0z & D0 & T0 & C0).
pose proof(Qz100d.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(dispatch_unique e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as <-;rewrite C0 in Rb,Pb.

lazymatch type of P with lreach _ _ _ ?d=>
assert(Kid:FLOOKUP(locals d)(strlit "child")=Some(ValWord child))by(rewrite(dispatch_child e d P);exact Active)
end.
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
lazymatch type of ATest with eval ?y _=_ =>
assert(K:has_word y(strlit "child")child)by
(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|exact Kid]);
change(eval y(Cmp asm.NotEqual(child_gas_load 160)(panLang.Const(n2w 0)))=Some(ValWord aw))in ATest;
cbn[eval]in ATest;
destruct(eval y(child_gas_load 160))as[[[err]| | ]|]eqn:E;try discriminate ATest;
pose proof(read_cell_word _ _ _ _ (Qz1.increment_eval y _ _ (n2w 160) K) E)as W
end.
intro Zero;unfold gas_cell in Zero;rewrite Zero in W;injection W as <-.
injection ATest as <-;vm_compute in Failed;discriminate.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
End Qz326f.

Module Qz3270.
Import Qz843.
Import Qz46.
Import Qz12c7.
Import Qz1f55 Qzf43 Qz1c6 Qz51.
Import Qzed7 Qz31f Qz45f Qzed4 Qz1960 Qz945.
Import Qz195b Qz17b9 Qz1c2b Qz1ea0 Qz100d Qz2020 Qz30df Qz30dd Qz1b3f Qz202b Qz30de Qz1709 Qz1964.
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
Import Qzd6b Qz18a0 Qz1a6b Qz2304 Qzd62 Qzdb Qz454 Qz455 Qz1 Qz18f8 Qz44f Qz34d Qz44c Qz150 Qz1c5 Qz1c6 Qz2e3 Qz45b Qzf Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz50 Qz30f6 Qz3241 Qz30fd Qz324a Qz2e8f Qz30e0 Qz2e8c Qz30e8 Qz2e8e Qz306d Qz30f2 Qz30ef Qz18a4 Qz1a3 Qz5 Qz67b Qz189c.
Import Qz3254 Qz3255 Qz1d Qz436 Qzd68.
Import Qz3256.
Import Qz3248 Qz2ea8 Qz1b90 Qz1b0a Qze5.
Import Qz2e8a Qz2463 Qz9ff Qz1a59 Qzf0b Qz4b Qzde9 Qzd8a Qz3.
Import Qz3253.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz326a Qz326b Qz204d Qz201a Qz201d Qz1c51 Qz195c Qz288c Qzf4e Qz2ff9 Qz4ac Qz60f Qz4b Qz22 Qzedb.
Local Opaque guestAst.

Import extra.
Import Qz1ea2 Qz2039 Qz47e Qz47f Qzdf8 Qzf02 Qz2f9 Qzefc.
Local Opaque guestAst.

Import Qz326c Qz326d Qzf0a Qzefc.

Import Qz326e Qz326f Qz3249 Qz1a68 Qz2463 Qz3248.
Section Rollback.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Theorem history_rollback_replay(fin x:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt r z:
finish_entry_facts fin child rec parent prev ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
child_message_links fin child msg ->
lreach Qz34d.finish_body fin site x ->calls_here site(strlit "rollback_child_access")args ->
Qz7e.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->G call ->
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
w2n rec<=w2n child ->beacon_reads fin bs tx msg ->
(forall sn mid,lreach Qz34d.finish_body fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
memory x=memory mid ->gas_cell mid child 160<>panSem.Word(n2w 0) ->
history_deposit_frame fin mid child rec parent prev [] bs tx msg fence first /\deposit_reads fin mid bs tx msg child) ->
covered_reads dir (w2n arr+128) (w2n tx) owns call ->
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
exists kid h ac sk,has_word call(strlit "child")kid /\frame_record kid /\
child_access_rows call h kid ac sk /\child_message_links call kid msg /\G z.

Proof.
intros Facts Cover Links At Here Enter call Body End R Diff Below Reads Effect Covered.
refine(history_rollback_changed bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
fin x child rec parent prev site args body ls rt r z Facts Cover Links At Here Enter Body End R Diff _ Covered).
intros sn mid Path Same Kid Run Mem.
destruct Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Active & _ & _ & _ & Fr & _).
destruct(finish_rollback_message_reach fin x site args At Here)as[Kind|(ds & _ & Eq & _ & _ & -> & _)].
2:{ exact(child_message_links_frame fin mid child msg (eq_trans(eq_sym Mem)Eq) Links). }
pose proof(rollback_creation_failed fin x site args child Active At Here Kind)as Fail.
unfold gas_cell in Fail;rewrite Mem in Fail.
destruct(Effect sn mid Path Same Kid Run Mem Fail)as((Keep & _) & [Replay|(Zero & _)]).
2:{ contradiction. }
destruct(Replay Reads)as(_ & Cells).
assert(Dim64:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Field:forall i,i=168 \/i=176 ->memory mid(child+n2w i)%w=memory fin(child+n2w i)%w).
{ intros i I;destruct Fr as(L & H & _).
apply Keep;[rewrite frame_slot_offset by lia;lia|].
intros j J Q;apply(f_equal w2n)in Q;cbn in J;rewrite !frame_slot_offset in Q by lia;lia. }
unfold child_message_links,load_table in Links|-*;unfold gas_cell in Cells.
rewrite(Field 168),(Field 176)by auto;rewrite !Cells by auto;exact Links.
Qed.
End Rollback.
End Qz3270.

Module Qz3271.
Import Qz1f55 Qzf43 Qz1c6 Qz51.
Import Qzed7 Qz31f Qz45f Qzed4 Qz1960 Qz945.
Import Qz195b Qz17b9 Qz1c2b Qz1ea0 Qz100d Qz2020 Qz30df Qz30dd Qz1b3f Qz202b Qz30de Qz1709 Qz1964.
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
Import Qzd6b Qz18a0 Qz1a6b Qz2304 Qzd62 Qzdb Qz454 Qz455 Qz1 Qz18f8 Qz44f Qz34d Qz44c Qz150 Qz1c5 Qz1c6 Qz2e3 Qz45b Qzf Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz50 Qz30f6 Qz3241 Qz30fd Qz324a Qz2e8f Qz30e0 Qz2e8c Qz30e8 Qz2e8e Qz306d Qz30f2 Qz30ef Qz18a4 Qz1a3 Qz5 Qz67b Qz189c.
Import Qz3254 Qz3255 Qz1d Qz436 Qzd68.
Import Qz3256.
Import Qz3248 Qz2ea8 Qz1b90 Qz1b0a Qze5.
Import Qz2e8a Qz2463 Qz9ff Qz1a59 Qzf0b Qz4b Qzde9 Qzd8a Qz3.
Import Qz3253.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz326a Qz326b Qz204d Qz201a Qz201d Qz1c51 Qz195c Qz288c Qzf4e Qz2ff9 Qz4ac Qz60f Qz4b Qz22 Qzedb.
Local Opaque guestAst.



Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Definition finish_rows(en:state 64 HostMemory.HostMemory) lower :=
forall site f args x body ls rt r z,
(f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success") ->
lreach Qz34d.finish_body en site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->G call ->
forall ev,active_child x ev ->
if bool_decide(f=strlit "rollback_child_access") then
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
payment_rollback_post bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns call z
else ~empty_merge_input call ev ->payment_merge_post bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call.



End Driver.
End Qz3271.

Module Qz3272.
Import Qz1c5 Qzf23 Qzf1e Qz1ace.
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
Import Qzd6b Qz18a0 Qz1cba Qz1924 Qz21b1 Qz1a59 Qz1a6b Qz26b5 Qzd62 Qz18f8 Qz1735 Qz1733 Qz1c6 Qz22 Qz13c1 Qzd57 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz7e Qz50 Qz2e71 Qz1a7e Qz2e8e Qz30f2 Qz30f4 Qz30ef Qz30f5 Qz2c3 Qz5 Qz1d Qz162 Qz189c.
Import Qz455 Qz1a83.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1a7f Qzf0a Qze5 Qz30e8 Qz2e8f Qz3040 Qzd8a Qzdb Qz326a Qz18a4 Qz1911.

Lemma history_epilogue_child {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor child:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->caller_table_links x ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Qz455.epilogue_call,x)=(None,ep) ->
frame_record child ->child_message_links x child msg ->child_message_links ep child msg.
Proof.
intros M Bounds Links H Run Fc Link.
destruct(epilogue_exit x ep (proj1 M) Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ exact(child_message_links_frame x ep child msg (f_equal memory Eq) Link). }
destruct H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
pose proof(rollback_live_frame x e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))as Live.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Fe Links) Bounds Live W)as(_ & _ & High & _ & Groups).
apply(child_message_links_frame last ep child msg (f_equal memory Fl)).
exact(journal_message_links e last bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first child
Live High Groups Fc (child_message_links_frame x e child msg (f_equal memory Fe) Link)).
Qed.

Lemma history_entry_child {F}(start head a ep en:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor child
(Live:state 64 F->Prop) lower:
mapped head ->reached driver head frame_finish_select a ->
creation_journal_bounds bs tx log bo arr floor ->caller_table_links a ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall u,payment_origin Live head u lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first u frames) ->
payment_origin Live head a lower ->(forall x,state_frame x=state_frame a ->Live x) ->
evaluate(Qz455.epilogue_call,a)=(None,ep) ->state_frame en=state_frame ep ->
epilogue_protected a ep ->active_child en child ->child_message_links en child msg.
Proof.
intros M Site Geo Links Heads Stored Origin Prev Epi Eq High Act.
destruct(Stored a Origin)as(frames & Data).
destruct Origin as(x & Past & On & Cut & Same & Hist).
destruct(Heads x Hist On Cut)as(_ & _ & _ & J).
destruct(J Past (Prev x(eq_sym Same)) a Same)as(_ & _ & _ & _ & Warm & _).
destruct Warm as(ev & rec & aa & ak & Fc & _ & _ & (Ev & _) & _ & _ & L).
unfold active_child in Act,Ev.
change(FLOOKUP(globals(state_frame en))(strlit "ev")=Some(ValWord child))in Act;rewrite Eq in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 High))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as <-.
exact(child_message_links_frame ep en ev msg (f_equal memory Eq)
(history_epilogue_child a ep bs pl rows n bo arr tx log buf msg fence first frames floor ev (path_mapped _ _ _ _ M Site)
Geo Links Data Epi Fc L)).
Qed.
End Qz3272.

Module Qz3273.
Import Qz25f Qz9ff.
Import Qz1e18.
Import Qz1f55 Qzf43 Qz1c6 Qz51.
Import Qzed7 Qz31f Qz45f Qzed4 Qz1960 Qz945.
Import Qz195b Qz17b9 Qz1c2b Qz1ea0 Qz100d Qz2020 Qz30df Qz30dd Qz1b3f Qz202b Qz30de Qz1709 Qz1964.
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
Import Qzd6b Qz18a0 Qz1a6b Qz2304 Qzd62 Qzdb Qz454 Qz455 Qz1 Qz18f8 Qz44f Qz34d Qz44c Qz150 Qz1c5 Qz1c6 Qz2e3 Qz45b Qzf Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz50 Qz30f6 Qz3241 Qz30fd Qz324a Qz2e8f Qz30e0 Qz2e8c Qz30e8 Qz2e8e Qz306d Qz30f2 Qz30ef Qz18a4 Qz1a3 Qz5 Qz67b Qz189c.
Import Qz3254 Qz3255 Qz1d Qz436 Qzd68.
Import Qz3256.
Import Qz3248 Qz2ea8 Qz1b90 Qz1b0a Qze5.
Import Qz2e8a Qz2463 Qz9ff Qz1a59 Qzf0b Qz4b Qzde9 Qzd8a Qz3.
Import Qz3253.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz326a Qz326b Qz204d Qz201a Qz201d Qz1c51 Qz195c Qz288c Qzf4e Qz2ff9 Qz4ac Qz60f Qz4b Qz22 Qzedb.
Local Opaque guestAst.

Import Qz3271 Qz453 Qz206f Qz326a Qz1c6 Qzf43.
Lemma actual_child_path {F}(mid ep:state 64 F):
has_word mid(strlit "done")(n2w 1) ->
evaluate(Qz455.epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select mid child_arm ep.
Proof.
intros Done Epi Kind.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(Phase:reached frame_finish_select mid finish_when_done mid).
{ change(reached(If finish_condition finish_when_done panLang.Skip)mid finish_when_done mid).
eapply reached_child;[apply reached_root|exact(branch_run finish_condition finish_when_done panLang.Skip mid (n2w 1) On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached frame_finish_select mid(Seq Qz455.epilogue_call choose_child)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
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
forall en r z,reached child_arm ep Qz34d.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) Qz34d.finish_body en ->state_frame en=state_frame ep ->
epilogue_protected pre en ->mapped en ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->lower+1<=clock z ->G en ->
forall child rec parent prev,finish_entry_facts en child rec parent prev ->
gas_cell en parent 216=panSem.Word(n2w 0) ->
finish_rows bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.



End Driver.
End Qz3273.

Module Qz3274.
Import Qz1c2a Qz1aa7 Qz1a6b Qz2922.
Import Qz3266 Qz3265.
Import Qz3269 Qz9ec.
Import Qz3270 Qz3249 Qz1a68 Qz3248 Qz44f.
Import Qz18a9.
Import Qzef9.
Import Qz25f Qz9ff.
Import Qz1e18.
Import Qz1f55 Qzf43 Qz1c6 Qz51.
Import Qzed7 Qz31f Qz45f Qzed4 Qz1960 Qz945.
Import Qz195b Qz17b9 Qz1c2b Qz1ea0 Qz100d Qz2020 Qz30df Qz30dd Qz1b3f Qz202b Qz30de Qz1709 Qz1964.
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
Import Qzd6b Qz18a0 Qz1a6b Qz2304 Qzd62 Qzdb Qz454 Qz455 Qz1 Qz18f8 Qz44f Qz34d Qz44c Qz150 Qz1c5 Qz1c6 Qz2e3 Qz45b Qzf Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz50 Qz30f6 Qz3241 Qz30fd Qz324a Qz2e8f Qz30e0 Qz2e8c Qz30e8 Qz2e8e Qz306d Qz30f2 Qz30ef Qz18a4 Qz1a3 Qz5 Qz67b Qz189c.
Import Qz3254 Qz3255 Qz1d Qz436 Qzd68.
Import Qz3256.
Import Qz3248 Qz2ea8 Qz1b90 Qz1b0a Qze5.
Import Qz2e8a Qz2463 Qz9ff Qz1a59 Qzf0b Qz4b Qzde9 Qzd8a Qz3.
Import Qz3253.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz326a Qz326b Qz204d Qz201a Qz201d Qz1c51 Qz195c Qz288c Qzf4e Qz2ff9 Qz4ac Qz60f Qz4b Qz22 Qzedb.
Local Opaque guestAst.

Import Qz3271 Qz453 Qz206f Qz326a Qz1c6 Qzf43.

Import Qz3272 Qz3273 Qz3241 Qz2e8d Qzf0a.
Import Qz2ea9 Qz2878 Qz1a68 Qz3245 Qz1a6a.
Lemma history_entry_reads {F}(start head a ep en:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor child slot
(Live:state 64 F->Prop) lower:
mapped head ->reached driver head frame_finish_select a ->
creation_journal_bounds bs tx log bo arr floor ->caller_table_links a ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall u,payment_origin Live head u lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first u frames) ->
payment_origin Live head a lower ->(forall x,state_frame x=state_frame a ->Live x) ->
evaluate(Qz455.epilogue_call,a)=(None,ep) ->state_frame en=state_frame ep ->
epilogue_protected a ep ->active_child en child ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord slot) ->
w2n slot<=w2n child /\beacon_reads en bs tx msg.
Proof.
intros M Site Geo Links Heads Stored Origin Prev Epi Eq High Act Cur.
destruct(Stored a Origin)as(frames & Data).
destruct Origin as(x & Past & On & Cut & Same & Hist).
destruct(Heads x Hist On Cut)as(_ & _ & _ & J).
destruct(J Past (Prev x(eq_sym Same)) a Same)as(Runtime & _ & _ & _ & Warm & Core & _).
pose proof(head_reads a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(conj(handles_from_core a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Runtime Core) Warm))as Read.
split.
2:{ refine(beacon_reads_frame ep en bs tx msg Eq _).
exact(proj1(history_epilogue_replay a ep bs pl rows n bo arr tx log buf msg fence first frames floor
(path_mapped _ _ _ _ M Site) Geo Links Data Epi Read)). }
destruct Warm as(ev & rec & aa & ak & Fc & _ & Gap & (Ev & Cont & _) & _ & _ & L).
unfold active_child in Act,Ev.
change(FLOOKUP(globals(state_frame en))(strlit "ev")=Some(ValWord child))in Act;rewrite Eq in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 High))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as <-.
change(FLOOKUP(globals(state_frame en))(strlit "cur_cont")=Some(ValWord slot))in Cur;rewrite Eq in Cur.
change(FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord slot))in Cur.
rewrite(proj1(proj2 High))in Cur by(cbn;tauto);rewrite Cont in Cur;injection Cur as <-;lia.
Qed.
Section Driver.


Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.


Let L:=fun s=>G s /\driver_stack_placed s.

(* A message return only switches globals. A creation may publish code
   or replay the journal before the same parent switch. *)
Definition replay_finish_rows (en:state 64 HostMemory.HostMemory) (lower:N) :=
forall sn mid,lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->lower+1<=clock mid ->
covered_reads dir (w2n arr+128) (w2n tx) owns mid.

Definition prepared_finish_inputs (start s ep:state 64 HostMemory.HostMemory) lower :=
forall pre,live_history L s pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached child_arm ep Qz34d.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) Qz34d.finish_body en ->state_frame en=state_frame ep ->
epilogue_protected pre en ->mapped en ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->lower+1<=clock z ->G en ->
forall child rec parent prev,finish_entry_facts en child rec parent prev ->
gas_cell en parent 216=panSem.Word(n2w 0) ->
child_message_links en child msg ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
(exists stop,bytes=w2n stop-w2n packet /\history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower) ->
replay_finish_rows en lower.


Lemma prepare_finish_inputs start head a b ep lower stop sel:
covered_reads dir (w2n arr+128) (w2n tx) owns a ->
w2n(block_key_address bs)+59<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
bytes=w2n stop-w2n packet ->
mapped head ->reached driver head frame_finish_select a ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall u,payment_origin L head u lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first u frames) ->
has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->lower+1<=clock b ->
payment_origin L head a lower ->L a ->evaluate(Qz455.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns head lower sel ->
(forall en z result child rec parent prev,
state_frame en=state_frame ep ->reached driver head Qz34d.finish_body en ->mapped en ->caller_table_links en ->
evaluate(Qz34d.finish_body,en)=(result,z) ->lower<=clock z ->finish_entry_facts en child rec parent prev ->
forall sn mid,lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->lower<=clock mid ->
history_deposit_frame en mid child rec parent prev [] bs tx msg fence first /\deposit_reads en mid bs tx msg child) ->
prepared_finish_inputs start head ep lower ->
finish_rows_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head ep lower.
Proof.
intros AtReads KeyGap Cover Len M At Geo Heads Stored Done E Cut Origin Live Epi Kind Arm Ge Body Event Provide
pre Hist On T Ready en r z Here Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero.
destruct(Stored a Origin)as(frames & Data);
pose proof(path_mapped _ _ _ _ M At)as Ma;
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Geo (proj2(proj1 Live)) Data Epi)as(_ & Protected & _).
assert(Stable:forall x,state_frame x=state_frame a ->L x).
{ intros x Same;destruct Live as((R & Links) & ev & slot & Fr & Small & Gap & Stack).
split;[split;[exact(registered_message_frame a x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same R)|exact(caller_table_links_frame a x Same Links)]|].
exists ev,slot;refine(conj Fr(conj Small(conj Gap _))).
change(startup_stack(state_frame x)ev slot);rewrite Same;exact Stack.
}
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & Cur & _).
pose proof(history_entry_child start head a ep en bs pl rows n bo arr tx log buf msg fence first floor child L lower
M At Geo (proj2(proj1 Live)) Heads Stored Origin Stable Epi Entry Protected Act)as Kid.
destruct(history_entry_reads start head a ep en bs pl rows n bo arr tx log buf msg fence first floor child rec L lower
M At Geo (proj2(proj1 Live)) Heads Stored Origin Stable Epi Entry Protected Act Cur)as(Rec & Read).
assert(ReadsEn:covered_reads dir (w2n arr+128) (w2n tx) owns en).
{ apply(covered_same _ _ _ _ ep en Entry).
refine(covered_epilogue dir tx (w2n arr+128) owns a ep bs pl rows n bo arr log buf msg fence first frames floor Ma
(proj2(proj1 Live)) Geo Data Epi _ AtReads).
destruct(proj1(proj1(proj1 Live)))as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low & Size & _);auto. }
assert(Packed:history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower).
{ destruct Origin as(x & Past & Enabled & Tick & Same & H).
pose proof(proj1(Heads x H Enabled Tick))as(Bank & Keys).
pose proof(payment_finish_head start x a ep en bs tx msg fence first (proj1 Ma) Same Bank
(payment_active_key bs tx msg fence first x Keys) Epi Kind Entry Protected)as Frames.

unfold L,G in Live,Ge,Gn,H;rewrite Len in Live,Ge,Gn,H.
exact(proj1(Body a b At Done E ltac:(lia)
(ex_intro _ x(conj Past(conj Enabled(conj Tick(conj Same H))))) Live ep Epi Kind
(actual_child_path a ep Done Epi Kind) Arm Ge en r z Here Edge Entry Run Flow ltac:(lia) Gn Frames)).
}
enough(Prep:replay_finish_rows en lower).
{ assert(Advance:forall sn mid,lreach Qz34d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->
covered_reads dir (w2n arr+128) (w2n tx) owns mid /\
(gas_cell mid child 160<>panSem.Word(n2w 0) ->
history_deposit_frame en mid child rec parent prev [] bs tx msg fence first /\deposit_reads en mid bs tx msg child)).
{ intros sn mid Lex E0 Ch R0.
destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[v|]eqn:K.
- exact(skip_branch sn mid v K ltac:(congruence) R0).
- rewrite (proj1 creation_shape),evaluate_eqn in R0;cbn[evaluate_body eval]in R0;rewrite K in R0;discriminate. }
subst mid;split;[exact(covered_same _ _ _ _ en sn E0 ReadsEn)|].
intro Nonzero;split;[|left;exact(replay_frame en sn bs tx msg E0)].
split;[intros a0 _ _;exact(f_equal(fun z0=>memory z0 a0)E0)|].
split;[intros key _;exact(f_equal(fun z0=>FLOOKUP(globals z0)key)E0)|].
split.
- intros O X;exists O;split;[exact(owning_state_frame en sn _ _ _ _ _ _ E0 X)|auto].
- intros p0 q0 _ b0 len _ addr _;exact(f_equal(fun z0=>memory z0 addr)E0). }
pose proof(reached_return_time _ _ _ _ (lreach_reached _ _ _ _ Lex))as Tm.
rewrite Run,R0 in Tm;cbn[snd]in Tm.
split;[exact(Prep sn mid Lex E0 K Ch R0 ltac:(lia))|].
intro Nonzero.
exact(Event en z r child rec parent prev Entry (reached_trans _ _ _ _ _ _ At
(reached_trans _ _ _ _ _ _ (actual_child_path a ep Done Epi Kind) Here)) Men (proj2 Gn)
Run ltac:(lia) Facts sn mid Lex E0 K R0 ltac:(lia)). }
assert(Switch:creation_coverage dir tx (w2n arr+128) owns en)
by(intros sn mid Lex E0 Ch R0;exact(proj1(Advance sn mid Lex E0 Ch R0))).
intros site f args x body ls rt o last [->| ->] Lex Named Enter call Eval End Cost Reg ev Ev.
- assert(B:bool_decide(strlit "rollback_child_access"=strlit "rollback_child_access")=true)by(apply bool_decide_spec;reflexivity).
rewrite B;intro Diff.

refine(history_rollback_replay bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
en x child rec parent prev site args body ls rt o last Facts Cover Kid Lex Named Enter Eval End Reg Diff Rec Read _ _).
+ intros sn mid Path E0 Ch R0 _;exact(proj2(Advance sn mid Path E0 Ch R0)).
+ exact(covered_same _ _ _ _ x call eq_refl (covered_finish_sites dir tx (w2n arr+128) owns en x site _ args Men ReadsEn Switch (or_introl eq_refl) Lex Named)).
- assert(B:bool_decide(strlit "incorporate_child_on_success"=strlit "rollback_child_access")=false)by(vm_compute;reflexivity).
rewrite B;intro Nonempty.
pose proof(covered_same _ _ _ _ x call eq_refl (covered_finish_sites dir tx (w2n arr+128) owns en x site _ args Men ReadsEn Switch (or_intror eq_refl) Lex Named))as ReadCover.
refine(nonempty_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
en x last child rec parent prev site args body ls rt o Facts Cover KeyGap Lex Named Enter Eval End Reg ReadCover ev Ev _).
intro Placed;unfold G in Reg;rewrite Len in Reg.
exact(Packed site args x body ls rt o last Lex Named Enter Eval End Cost Reg ev Ev Placed Nonempty). }
refine(Provide pre Hist On T Ready en r z Here Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero Kid ReadsEn (ex_intro _ stop(conj Len Packed))).
Qed.
End Driver.
End Qz3274.

Module Qz3275.
Import Qz3134 Qz3171.
Import Qz2640.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz1f46 Qz2094 Qz2095 Qz1f55 Qzd62 Qzf0a Qz454 Qz455 Qz1 Qz18f8 Qz44c Qz436 Qz1bf Qz1c5 Qz1c6 Qzd8a Qz190c Qzf Qz17 Qz2a3 Qz2c4 Qz60f Qz1911 Qz1fed Qz1ecd Qz1b2a Qz3113 Qz7e Qz51 Qz3041 Qz30e6 Qz30e4 Qz3024 Qz2e8f Qz30e0 Qz30e8 Qz2e8d Qz2e8e Qz2e97 Qz3021 Qz30c3 Qz316a Qz3170 Qz316f Qz3031 Qz3033 Qz2d9a Qz18a4 Qz1e18 Qz463 Qzf0b Qz5 Qzd2f Qz1d Qz2cd Qz9ec Qz189c.
Import Qz3218 Qz3001 Qz31ef.
Import Qz206f Qz3237.
Import Qz3238 Qz30f2 Qz30e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Lemma history_payment_heads input ctxt s0 k (s:state 64 HostMemory.HostMemory) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->code start=guest_table ->reached Qz1d.entry_call start driver s ->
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
(lower+1<=clock s ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames s)) ->
payment_meter_origin s lower L ->
receipt_creation_bindings start s (lower+1) bs tx msg fence first (payment_history L s) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
packet_writer_regions s (lower+1) bs tx msg fence first L /\
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Step Dispatch.
destruct(Seeds lower (N.le_refl _))as(Ready & Auth & Prologue & Seed & Light & LaunchReady & Layout & Clean).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
split.
- exact(payment_pass bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch).
- intros x Past On Time.
refine(payment_iteration_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
start s lower Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance (conj Fuel(conj _ Step)) Dispatch x Past On ltac:(lia)).
refine(payment_protected_sites_timed_exited bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower
(fun high H=>proj1(proj2(proj2(proj2(Seeds (high+1) ltac:(lia)))))) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal
Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step Dispatch input ctxt s0 k D eq_refl Up Sp (setter_tables_next _ _ Ready) Auth (timed_transfer_sites_up start lower (lower+1) ltac:(lia) Prologue)
ltac:(lia) (proj1 Geo) _ _ _).
+ destruct Geo as(_ & A & B & C & _);lia.
+ intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))).
+ intros high H Pair Heads Pass.
refine(dispatch_storage input ctxt s0 k s lower high bs pl rows n bo arr tx log buf msg fence first floor owns _
D At H Up Sp Bound Geo (N.le_trans _ _ _ Sponge Low) Query0 Journal _ Heads Light LaunchReady Pass
(storage_from_cleanup input ctxt s0 k lower high s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At H Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))).
intros z ((R & Link) & _).
exact(conj(proj1 R)(conj(runtime_subset z bs tx msg fence first _ owns (proj1 R) Sub)Link)).
Qed.
End Driver.
End Qz3275.

Module Qz3276.
Import Qz1a81 Qz3080 Qz2ffd.
Import Qz3081 Qz21c2 Qz30e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206f Qz1b12 Qz1c53 Qz21c2 Qz289c Qz2830 Qz2920 Qz284c Qz2922 Qz1f55 Qzdb Qz437 Qz13d2 Qz13cd Qz46 Qz250 Qz1c5 Qz1c6 Qze5 Qz1b09 Qz2e3 Qz22 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz2ff Qz1c41 Qz60f Qzef9 Qz7e Qz2ea4 Qz2ea6 Qz3048 Qz3045 Qz2ea3 Qz1b0a Qz1840 Qz1a3 Qz5 Qz1d Qz2db Qz162 Qz1b08.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qz305f.
Import Qz3063.
Import Qz2ffa Qz100d Qz44f Qz1ea2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206f Qz1f55 Qzdb Qz455 Qz13d2 Qz34d Qzf47 Qz1c1 Qz250 Qz1c5 Qz1c6 Qze5 Qz1b09 Qz2e3 Qzd8a Qz39b Qz13c1 Qz45b Qz4be Qzf43 Qzf Qz2a3 Qz2c4 Qz1c41 Qz60f Qzef9 Qz7e Qz50 Qz2ea4 Qz2ea6 Qz306c Qz3049 Qz304b Qz2ea3 Qz1a3 Qz5 Qz1d Qz1217 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

(* Return the region frame already established by the pop analysis.
   The output packet and its key stack are not induction hypotheses. *)
Lemma cleanup_packet_regions input ctxt s0 k cut head bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1d.entry_call start(cut+1) ->
saved_pair_words Qz1d.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1d.entry_call start driver head ->
forall x y j,Qzf43.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
(publication_getters start (clock y) ->publication_clears start ->receipt_saved_output x ->receipt_exit_support start x y ->cleanup_packet_sites start x y bs tx msg fence first) ->
preserves_regions x y bs tx msg fence first.
Proof.
intros D start Layout U P Res H x y j Pre On Run Ony Low Bx Step Full Floor Own Order Sites.
assert(Effect:forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
frame_record parent ->w2n child+280<=w2n parent ->
startup_stack y parent prev ->observed_equal x y parent prev ->
gas_cell y msg 32=gas_cell x msg 32 /\receipt_pop_effect x y bs tx msg fence first parent prev rest).
{
intros child rec parent prev rest C Fr Gap St Obs.
destruct(proj2 Full _ _ _ C)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent prev (or_introl eq_refl))as Before.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved & _ & Callbacks).
pose proof(timed_support input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
destruct(Sites (getters_from_start input ctxt s0 k (cut+1) (clock y) D U P Low) (clears_from_start input ctxt s0 k D) Saved Support child rec parent prev rest C Fr Gap St Obs Before)as(Target & Paths).
split;[exact Target|]. destruct Paths as[(Span & Pass)|
(u & z & pl & rows & n & bo & arr & log & builder & M & Ch & I & Call & Prefix & Suffix & Pass & End)].
- exact(pop_without_merge x y parent prev rest bs tx msg fence first Fr Before Span Pass).
- exact(pop_with_merge x u z y child rec parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Order Fr Gap Before M Ch I Call Prefix Suffix Pass End).
}
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(timed_clean_bank_watch input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:observed_equal x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:current_chain x child rec ((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(nested_records_above _ _ _ _ _ N parent prev (or_introl eq_refl))as(Above & Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(nested_frame_geometry _ _ _ Sub)as((_ & Gap & _) & _).
assert(St:startup_stack y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia) St Obs)as(_ & _ & _ & Pass & _).
exact Pass.
Qed.
End Qz3276.

Module Qz3277.
Import Qz3134 Qz3171.
Import Qz2ff Qz1a3.
Import Qz22 Qz31c.
Import Qz3275 Qz3276 Qz3083 Qz437 Qz13c1 Qz113c Qz50 Qz1c41 Qz2ea6 Qz2ea4 Qz3081 Qzf43 Qz3049 Qz2fff.
Import Qz2640.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz1f46 Qz2094 Qz2095 Qz1f55 Qzd62 Qzf0a Qz454 Qz455 Qz1 Qz18f8 Qz44c Qz436 Qz1bf Qz1c5 Qz1c6 Qzd8a Qz190c Qzf Qz17 Qz2a3 Qz2c4 Qz60f Qz1911 Qz1fed Qz1ecd Qz1b2a Qz3113 Qz7e Qz51 Qz3041 Qz30e6 Qz30e4 Qz3024 Qz2e8f Qz30e0 Qz30e8 Qz2e8d Qz2e8e Qz2e97 Qz3021 Qz30c3 Qz316a Qz3170 Qz316f Qz3031 Qz3033 Qz2d9a Qz18a4 Qz1e18 Qz463 Qzf0b Qz5 Qzd2f Qz1d Qz2cd Qz9ec Qz189c.
Import Qz3218 Qz3001 Qz31ef.
Import Qz206f Qz3237.
Import Qz3238 Qz30f2 Qz30e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Lemma history_creation_bindings input ctxt s0 k (s:state 64 HostMemory.HostMemory) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
payment_seeds start lower ->code start=guest_table ->reached Qz1d.entry_call start driver s ->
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
(lower+1<=clock s ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames s)) ->
payment_meter_origin s lower L ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
receipt_creation_bindings start s (lower+1) bs tx msg fence first (payment_history L s).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch.
assert(Map:mapped start)by exact(conj Code(declaration_domain _ _ _ D)).
pose proof(payment_pass bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
(* A continuing iteration spends at least one tick. To prove its output
    frame we only use the payment invariant through its input head. *)
enough(All:forall (budget:nat) high,lower<=high ->clock s<high+1+N.of_nat budget ->
unpaired_releases_from Qz1d.entry_call start high ->saved_pair_words Qz1d.entry_call start high ->
receipt_creation_bindings start s (high+1) bs tx msg fence first (payment_history L s))
by exact(All (N.to_nat(clock s)) lower ltac:(lia) ltac:(lia) U P).
induction budget as[|budget IH];intros high H Size Uh Ph.
- intros x y j Past On Run Next Lx Ly Time.
pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached s x Past)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia.
- destruct(raised_transaction_cut _ _ _ Uh Ph)as(Up & Sp).
pose proof(IH (high+1) ltac:(lia) ltac:(lia) Up Sp)as Earlier.
destruct(Seeds high H)as(Ready & Auth & Prologue & Seed & Light & LaunchReady & Layout & Clean).
assert(Heads:forall x,live_history L s x ->enters_loop frame_guard x=true ->high+1+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(proj2(history_payment_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s (high+1) D Up Sp (fun h B=>Seeds h ltac:(lia)) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _ _ _ Earlier _)).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intro T;exact(Entry ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time (pre & Past & On & Cut & Same & Hist) Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(EarlierTime:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)
(ex_intro _ pre (conj Past(conj On(conj EarlierTime(conj Same Hist))))) Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
assert(Cases:receipt_packet_cases start s (high+1) bs tx msg fence first L pl rows n bo arr log buf).
{ refine(proj1(storage_sites_writers_timed_exited input ctxt s0 k s high bs pl rows n bo arr tx log buf msg fence first L
D At Up Sp (setter_tables_next _ _ Ready) Auth (timed_transfer_sites_up start high (high+1) ltac:(lia) Prologue) ltac:(lia) (proj1 Geo) _ _ _ _ _ _)).
- destruct Geo as(_ & A & B & C & _);lia.
- intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry ltac:(lia)))))).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros x Hist On Time;exact(proj1(proj2(Heads x Hist On Time))).
- intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e & r & tail & root & stack & Exec & _ & _ & _ & _ & Buf & _).
change(placed_frame_buffer(state_frame a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold active_child in E,Active.
rewrite(f_equal (@globals 64 _) Same:globals a=globals x),E in Active;injection Active as <-;exact Buf.
- refine(dispatch_storage input ctxt s0 k s high high bs pl rows n bo arr tx log buf msg fence first floor owns _
D At (N.le_refl _) Up Sp Bound Geo (N.le_trans _ _ _ Sponge Low) Query0 Journal _ Heads Light LaunchReady _
(storage_from_cleanup input ctxt s0 k high high s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At (N.le_refl _) Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))).
+ intros z ((R & Link) & _).
exact(conj(proj1 R)(conj(runtime_subset z bs tx msg fence first _ owns (proj1 R) Sub)Link)).
+ intros x Past On Time X Hx a u op Same Path Fetch No W Call T.
exact(Pass x Past On ltac:(lia) X Hx a u op Same Path Fetch No W Call ltac:(lia)). }
intros x y j Past On Run Next (Lx & Hist) (Ly & _) Time Work Bank Keys Done _.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Heads x Hist On ltac:(lia))as(_ & (Full & FloorX & Owner & Order) & _ & JournalX).
destruct(packet_owner_reserved start x bs tx msg fence first Full FloorX Owner)as(Res & Logs).
refine(cleanup_packet_regions input ctxt s0 k high s bs tx msg fence first D Layout Up Sp Clean At
x y j Past On Run Next Time Bank Done Full FloorX Owner Order _).
refine(cleanup_from_exit start x y j bs pl rows n bo arr tx log buf msg fence first floor
Map (Qz437.declaration_base _ _ _ D) (N.le_trans _ _ _ Sponge Low) (Journal x (buffer_prefix_reached s x Past))
(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ At(buffer_prefix_reached s x Past))) Bank Full Owner FloorX
(proj1(proj2(proj2(proj2(proj2(JournalX Past Lx x eq_refl)))))) _
(proj2(proj1 Lx)) Geo Run Next Done Keys
(Cases x y j Past On Run Next Lx Hist Ly Time Work Bank Full FloorX Owner Order Res Logs Done)).
destruct Geo as(_ & _ & _ & Limit & _);lia.
Qed.
End Driver.
End Qz3277.

Module Qz3278.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2098 Qz209c Qz20fe Qz2097 Qz20d0 Qz1f55 Qzdb Qz1c5 Qz1c6 Qzd8a Qz22 Qz13c1 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz60f Qz10 Qz7e Qz2e8e Qz3024 Qz3019 Qz5 Qz1d Qzc Qz2f2 Qz5f Qz3 Qz437 Qz3258 Qz31c Qz62f Qz1a3 Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The history call gets the same 30M allowance as the beacon. Use its
   meter only on completed edges of the live prefix. A writer may consult
   the meter on its input, never on its own result. *)
Definition history_meter_edges {F}(start head:state 64 F) lower (Live Extra:state 64 F->Prop):=
forall x y,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->live_history Live head x ->Live x ->Live y ->
past_meter head (clock y) ->Extra x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
funded_pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.

Lemma history_meter_sites {F}(head:state 64 F) lower Live:
past_meter head lower ->payment_meter_origin head lower Live.
Proof.
intros Past x Prefix On Time _ a b _ _ _ _.
destruct(Past x Prefix On ltac:(lia))as(base & n & (G & ev & rec & E & _ & Al & _) & Cap).
split;[exists n;split;[exact G|unfold spill_row_cap;lia]|].
intros child H;unfold active_child in H,E;rewrite E in H;injection H as <-;exact Al.
Qed.

Theorem history_meter_cut input ctxt s0 k head lower Live limit:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
metered_head(initial_frames head) ->lower<=limit ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->limit<clock x ->
live_history Live head x /\local_block x) ->
(forall cut,lower<=cut ->payment_meter_origin head cut Live ->
forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut<clock x ->banked_buffer_head start x) ->
history_meter_edges start head lower Live (banked_buffer_head start) ->past_meter head limit.
Proof.
intros D start M Root U P Seed Low Earlier Banks Due.
assert(Go:forall n cut,clock head<=cut+n ->limit<=cut ->meter_steps head cut).
{ induction n as[|n IH]using N.peano_ind;intros cut Bound Le.
- intros x y Past On Run Next Time.
pose proof(path_clock_bound _ _ _ _ (buffer_prefix_reached head y
(Qzf43.prefix_next head x y Past On Run)));lia.
- pose proof(IH (cut+1) ltac:(lia) ltac:(lia))as Older.
pose proof(meter_past head (cut+1) Seed Older)as Prev.
assert(LocalSteps:local_meter_steps start head cut).
{ apply(writer_meter_sound input ctxt s0 k head cut D M Root
(fun x Pr On Time=>proj2(Earlier x Pr On ltac:(lia)))).
intros x y Pr On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
+ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(proj1(Earlier y (Qzf43.prefix_next head x y Pr On Run) Next ltac:(lia)))as H.
destruct(history_live_edge Live head x y Pr On Run Next H)as(A & B).
refine(Due x y Pr On Run Next ltac:(lia) (proj1(Earlier x Pr On ltac:(lia))) A B
_ Bank Arena base credit Meter Cap j Work Pending).
rewrite Eq;exact Prev.
+ destruct(Older x y Pr On Run Next ltac:(lia) base credit Meter Cap)as(m & (Gas & Al) & Max).
split;[exact Al|intros e _ _ _ _;exists m;auto]. }
intros x y Pr On Run Next Time base credit Meter Cap.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(Banks (cut+1) ltac:(lia) (history_meter_sites head _ Live Prev) x
(proj1(Earlier x Pr On ltac:(lia))) On ltac:(lia))as Bank.
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Pr))as At.
pose proof(consumer_arenas start x frame_loop lower M (declaration_base _ _ _ D) U P eq_refl At ltac:(lia))as Ar.
destruct(LocalSteps x y Pr On Run Next Time Bank Ar base credit Meter Cap)as(Al & Other).
destruct(banked_debit start x y credit (path_mapped _ _ _ _ M At) Ar Bank Run (proj1 Meter) Other)as(m & Gas & Max).
exists m;exact(conj(conj Gas Al)Max). }
exact(meter_past head limit Seed (Go (clock head) limit ltac:(lia) (N.le_refl _))).
Qed.
End Qz3278.

Module Qz3279.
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
Import Qz14be Qz1cba Qz13e7 Qz14e7 Qz154f Qzefa Qz50 Qz14e3 Qz5 Qz67b Qz9fd Qz162 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2692 Qz26f2 Qz2b65 Qz14e9 Qzc2d Qzc31.


Import Qz2b8a Qz2b73 Qz2ba7 Qz1550 Qz2b67 Qz2b72.

Import Qz2b96 Qz2b66 Qz1430 Qz19e4 Qz1431.

Import Qz2ba8 Qz2b95 Qz17.

(* The directory witness used by a writer can contain unrelated entries.
   Restrict the earlier witness to actual records before applying the
   writer frame, so the two witnesses need not agree on unused slots. *)
Lemma prior_reads_step {F}(s t:state 64 F)dir bound hp top parts records zones ix:
history_reads_within s dir (heap_reads bound) ->
catalog_directory s hp dir parts records zones ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->mapped s ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall c l,directory_read_piece s hp dir parts records zones c l \/instance_segments ix c l ->
forall a,contained_word c l a ->memory t a=memory s a) ->
history_reads_within t dir (heap_reads bound).
Proof.
intros(h & ps & rs & zs & Old & Read & Idx & Lists) D Name Ready M Ptr Grow Dom Byte A I Keep.
assert(h=hp)by(pose proof(proj1 D)as P;pose proof(proj1 Old)as H;unfold heap_ptr_at in H,P;rewrite H in P;now injection P).
subst h.
set(req:=necessary_record s hp dir).
pose proof(minimize_directory _ _ _ _ _ _ Old)as Mini.
assert(Seen:history_frozen s dir (w2n bound) ps req zs ix).
{ exists hp;split;[exact Mini|split;[split;[|exact Idx]|auto]].
intros c l J;exact(Read c l (necessary_piece _ _ _ _ _ _ _ _ _ _ Old J)). }
assert(W:forall c l,directory_read_piece s hp dir ps req zs c l ->
forall a,contained_word c l a ->memory t a=memory s a).
{ intros c l J;exact(Keep c l (or_introl(necessary_piece _ _ _ _ _ _ _ _ _ _ D J))). }
destruct(history_frozen_step s t dir _ ps req zs ix hp top Seen M (proj1 D) Ptr Grow Dom Byte A I
ltac:(intros c l [J|J];[exact(W c l J)|exact(Keep c l(or_intror J))]))
as(stop & New & (R & Ix) & _).
exists stop,ps,req,zs;refine(conj New(conj R(conj Ix _))).
refine(resident_reads_frame s t hp dir ps req zs _ _ W).
intros ad J;exact(Lists ad (J _ _ _ Old)).
Qed.

Lemma prior_reads_seed (s:S)dir bound:
history_reads_within s dir (heap_reads bound) ->
(forall hp,heap_ptr_at s hp ->w2n bound<=w2n hp) ->
history_read_seed s (bounded_reads (heap_reads bound)).
Proof.
intros(h & ps & rs & zs & D & Read & Idx & Lists) Low hp name Ptr G.
rewrite(proj1(proj2 D))in G;injection G as <-.
specialize(Low hp Ptr).
assert(Ext:forall p k,heap_reads bound p k ->bounded_reads(heap_reads bound)hp p k).
{ unfold bounded_reads,heap_reads;intros;split;lia. }
exists h,ps,rs,zs;refine(conj D(conj _ (conj _ _))).
- intros p k J;exact(Ext p k(Read p k J)).
- intros ix N R p k J;exact(Ext p k(Idx ix N R p k J)).
- intros ad J k;exact(resident_list_enlarge s _ _ ad _ _ Ext (Lists ad J k)).
Qed.

Lemma prior_reads_limits (s:S)dir bound:
history_reads_within s dir (heap_reads bound) ->
history_read_limit s dir (w2n bound) /\history_zone_gap s dir bound (dimword 64).
Proof.
intros(h & ps & rs & zs & D & Read & Idx & Lists).
split;[exists h,ps,rs,zs;exact(conj D(conj Read Idx))|].
exists h,ps,rs,(common_list_zones zs (fun _ _=>heap_reads bound)).
split;[exact(resident_directory s h dir ps rs zs _ D Lists)|].
intros ad j b n Known [_ (p & len & Bound & Lo & Hi)].
unfold heap_reads in Bound;left;lia.
Qed.
End Qz3279.

Module Qz327a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzdb Qz1 Qze83 Qz183 Qz17 Qz50 Qzd77 Qz1a61 Qz5 Qz67b Qz9fd Qzd66 Qz1444 Qze84.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem warm_earlier_segment {F}(s t:state 64 F) child tab key bs tx msg fence first owns:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
message_tables_owning s bs tx msg fence first owns ->
evaluate(delegated_warm,s)=(None,t) ->
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->contained_word b len x ->
memory t x=memory s x.
Proof.
intros M K Ev Frame Slot G Run b len x Low Size Fit Cell.
destruct(warm_message_setter_view s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
assert(Ms:mapped setter)by(change(mapped(state_frame setter));rewrite Input;exact M).
assert(Gs:message_tables_owning setter bs tx msg fence first owns)
by(change(message_tables_owning(state_frame setter)bs tx msg fence first owns);rewrite Input;exact G).
destruct Gs as(hp & old & fresh & ws & H & _ & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Gr & _).
destruct(row_binding_member _ _ _ _ _ Warm (or_introl eq_refl))as(pre & selected & post & Where & ((_ & Field) & _)).
change(gas_cell setter msg 152=Word(table_address selected))in Field.
assert(Name:gas_cell setter msg 152=Word tab)
by(change(gas_cell(state_frame setter)msg 152=Word tab);rewrite Input;exact Slot).
rewrite Field in Name;injection Name as <-.
assert(I:List.In selected((old++fresh)++ws))by(apply in_or_app;right;rewrite Where;apply in_or_app;right;now left).
pose proof(fresh_instance_is_reusable setter hp selected(proj1(proj1 Gr selected I)))as Ready.
change(memory(state_frame t)x=memory(state_frame s)x);rewrite Output,<-Input.
exact(reusable_set_earlier_segment setter last hp selected key (n2w 1) rv b len x Ready H Cap Ms T Key V SetRun Low Size Fit Cell).
Qed.
End Qz327a.

Module Qz327b.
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
Import Qzd6a Qz6b5 Qzdb Qz1443 Qz46 Qzc30 Qz3150 Qz314f Qzdea Qz67b Qz9fd Qz162 Qz1444.
Open Scope N_scope.
Import ListNotations.

Lemma older_account_rows {F}(s t:state 64 F)bs tx hp old:
88<=w2n bs ->w2n bs+80<=w2n hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready s hp r) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros Low Fit Bl Ready D B Keep.
refine(kept_account_snapshot s t bs tx hp old D B Bl _ _).
- intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r I;pose proof(fresh_instance_is_reusable s hp r (Ready r I))as R.
split;[exact R|];intros b size x Seg Cell.
destruct R as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b size Seg)as(L & _ & End).
unfold contained_word in Cell;apply Keep;lia.
Qed.

Lemma fresh_account_rows {F}(s t:state 64 F)bs pl rows n bo arr tx:
indexed_block_tables s bs pl rows n bo arr ->
heap_ptr_at s tx ->88<=w2n bs ->w2n bs+80<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(hp & log & buf & old & r & H & _ & _ & _ & _ & _ & Bl & Gr & _) Ptr Low Fit.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exact(older_account_rows s t bs tx tx old Low Fit Bl(fun q I=>proj1(proj1 Gr q I))).
Qed.

Lemma active_account_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
heap_ptr_at s hp ->88<=w2n bs ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(top & old & fresh & H & _ & _ & BT & Th & _ & _ & Bl & _ & _ & Gr & _) Ptr Low.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exact(older_account_rows s t bs tx hp old Low ltac:(lia) Bl
(fun q I=>proj1(proj1 Gr q(in_or_app _ _ _(or_introl I))))).
Qed.

Lemma active_account_band {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
heap_ptr_at s hp ->88<=w2n bs ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(top & old & fresh & H & _ & _ & BT & Th & _ & _ & Bl & _ & _ & Gr & _) Ptr Low D B Keep.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(kept_account_snapshot s t bs tx hp old D B Bl _ _).
- intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r I;destruct(proj1 Gr r(in_or_app _ _ _(or_introl I)))as(Fresh & Apart).
pose proof(fresh_instance_is_reusable s hp r Fresh)as R.
split;[exact R|];intros b size x Seg Cell.
destruct R as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b size Seg)as(L & _ & End).
destruct(Apart (n2w 88)(w2n bs+80-88)b size ltac:(left;do 5 right;split;reflexivity) Seg)as[A|A];
change(w2n(n2w 88:word 64))with 88 in A;unfold contained_word in Cell;apply Keep;lia.
Qed.
End Qz327b.

Module Qz327c.
Import Qz314f Qz3150 Qz46.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz66d Qzdb Qz1 Qze83 Qz183 Qz17 Qz50 Qz30dc Qz40a Qzd77 Qz170c Qzd6c Qz5 Qz67b Qz9fd Qz657 Qz162 Qzd66 Qz1444 Qze84 Qz1580 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem history_warm_links {F}(s t:state 64 F) child tab key bs tx msg fence first owns:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
message_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
caller_table_links s ->caller_table_links t /\account_snapshot s t bs tx.
Proof.
intros M K Ev Frame Slot G BsO TxO MsgO Fit Query Run.
pose proof G as(hp & o & f & w & Hp & Al & Cap & B0 & T0 & F0 & F1 & F2 & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(warm_message_table s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_ & Updated & Kept).
destruct(warm_message_setter_view s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
assert(Ms:mapped setter)by(change(mapped(state_frame setter));rewrite Input;exact M).
assert(Front:allocated_through(w2n hp)(globals setter)).
{ pose proof G as(h & os & fs & ws & H & A & Limit & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists hp;split;[change(heap_ptr_at(state_frame setter)hp);rewrite Input;exact Hp|lia]. }
destruct(setter_keeps_frontier (w2n hp) setter last _ Ms Front SetRun Logic.I)as(top & Pt & Span).
assert(Top:heap_ptr_at t top)by(change(heap_ptr_at(state_frame t)top);rewrite Output;exact Pt).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
destruct(warm_message_retains_peers s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)
as(h & old & fresh & ws & H & Bl & Tr & Warm & Full & Unique & Peers).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(OldPeers:forall r,List.In r(old++fresh) ->table_address r<>tab).
{ destruct(row_binding_member _ _ _ _ _ Warm (or_introl eq_refl))as(pre & selected & post & Where & ((_ & Field) & _)).
change(gas_cell s msg 152=Word(table_address selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite (map_app table_address pre) in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2 (map table_address(old++fresh)++map table_address pre)
(map table_address post)(table_address selected)).
- now rewrite <-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite <-Addr,<-Eq;apply in_map;exact In. }
assert(Reusable:reusable_instance_group s hp owns((old++fresh)++ws)).
{ split;[|exact(proj2 Full)]. intros r I;destruct(proj1 Full r I)as(R & A).
exact(conj(fresh_instance_is_reusable s hp r R)A). }
pose proof Updated as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BG & TG & _).
intro Links;split.
2:{ refine(kept_account_snapshot s t bs tx hp old Domain Byte Bl _ _).
- intros i J;unfold gas_cell;apply(Kept bs 80 _ BsO);unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
- intros r I;assert(R:List.In r(old++fresh))by(apply in_or_app;auto).
assert(A:List.In r((old++fresh)++ws))by(apply in_or_app;auto).
split;[exact(proj1(proj1 Reusable r A))|].
intros b len x Seg Cell;exact(Peers r b len x A (OldPeers r R)Seg Cell). }
refine(payment_cold_growth s t bs tx msg fence first hp top old fresh ws owns _ _ Top (proj1 Span) BG TG Domain Byte Links).
- unfold owned_rollback_layout;repeat first[assumption|split].
- intros a [B|[T0'|[W|(r & b & len & I & Seg & C)]]].
+ exact(Kept bs 80 a BsO B).
+ exact(Kept tx 72 a TxO T0').
+ apply(Kept fence (w2n first-w2n fence) a MsgO);unfold contained_word in *;lia.
+ exact(Peers r b len a (in_or_app _ _ _ (or_introl I))(OldPeers r I)Seg C).
Qed.
End Qz327c.

Module Qz327d.
Import Qz327a.
Import Qz327b Qz314f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qze96 Qz46 Qz49 Qz4b Qz327c Qz3055 Qz189c.
Import Qze99 Qz157f Qz1581 Qz1551 Qz1557 Qzd6b Qzd77 Qzeb7 Qzd62 Qze5 Qz183 Qze83 Qz5e6 Qz154e Qz162 Qz66d Qz67b Qzdb Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz1 Qz50 Qz1a3 Qz2ff.

Open Scope N_scope.
Local Opaque evaluate.

Definition prior_segment_frame {F}(s t:state 64 F)(tx:word 64):=
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->contained_word b len x ->memory t x=memory s x.

Theorem history_warming_links {F}(copied last:state 64 F) child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 first ->leaf_table_slot copied msg 152 first ->
message_tables_owning copied bs tx msg fence first owns ->
withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
caller_table_links copied ->evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
withdrawal_catalog_before warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\caller_table_links warmed /\account_snapshot copied warmed bs tx /\prior_segment_frame copied warmed tx.
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Links Run.
pose proof(message_group_block_rows copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Low:88<=w2n bs).
{ destruct Warm as(h0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
exact(proj1(Bounds bs 80 BsO)). }
refine(finished_warming_tables_observer copied last child first key bs tx msg fence first owns
(fun s=>withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\caller_table_links s /\account_snapshot copied s bs tx /\prior_segment_frame copied s tx)
(fun s=>withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\caller_table_links s /\account_snapshot copied s bs tx /\prior_segment_frame copied s tx)
M Fr K Ev Slot (proj2 Msg) Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:heap_ptr_at mid h)by(unfold heap_ptr_at;now rewrite Globals).
destruct(active_catalog_older_frame_before copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Bound Hp TopPtr Align (conj(N.le_refl _)High) Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))as(G & C).
split;[exact C|split].
2:{ split;[|intros b len x _ _ _ _;exact(f_equal(fun m=>m x)Mem)]. exact(active_account_rows copied mid bs pl rows n bo arr tx log builder h Group Hp Low Domain Byte (fun a _ _=>f_equal(fun m=>m a)Mem)). }
exact(older_caller_links copied mid bs pl rows n bo arr tx log builder Group G h h Hp TopPtr
(N.le_refl _) Domain Byte (fun _ a _ _ _=>f_equal(fun m=>m a)Mem) Links).
- intros s t fee Ms Es Tables Charge (Before & Live & Snap & Hold).
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
destruct(returning_delegation_fee_catalog_before s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Ms Fr Es G Before Charge)as(Gt & C).
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_ & Globals & Words).
pose proof G as(hp & os & fs & Ptr & A & Limit & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Charge)as(Domain & _ & Byte & _).
split;[exact C|split].
2:{ split.
2:{ intros b len x L Size Fit0 Cell.
refine(eq_trans _ (Hold b len x L Size Fit0 Cell)).
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
pose proof Tables as(hh & _ & _ & _ & _ & _ & Upper & _ & _ & _ & _ & HH & _);change(w2n hh<=scratchStart)in Upper;unfold contained_word in Cell;
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(account_snapshot_trans copied s t bs tx Snap
(active_account_rows s t bs pl rows n bo arr tx log builder hp G Ptr Low Domain Byte _)).
intros a _ End;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(older_caller_links s t bs pl rows n bo arr tx log builder G Gt hp hp Ptr Stop
(N.le_refl _) Domain Byte _ Live).
intros p a P _ End;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros s t Ms Name Es Ss Field Tables Write (Before & Live & Snap & Hold).
split;[exact(proj2(warm_message_retains_fenced_catalog s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory (w2n fence) Cover Tables Before ltac:(lia) Ms Name Es Ss Field Fit Query Write))|].
destruct(history_warm_links s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write Live)as(Lt & Step).
split;[exact Lt|split;[exact(account_snapshot_trans copied s t bs tx Snap Step)|]].
intros b len x L Size End Cell.
exact(eq_trans(warm_earlier_segment s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write
b len x L Size ltac:(lia) Cell)(Hold b len x L Size End Cell)).
- intros s Before;exact Before.
Qed.
End Qz327d.

Module Qz327e.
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
Import Qzde7 Qzdf9 Qze6f Qz9ec.
Import Qze70.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzf76 Qzf81 Qzf78 Qze55.
Import Qz6b5.
Import Qz1159.
Import Qzd82 Qzefd Qzc30.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.

Import Qzd6a Qzd64 Qzd63 Qz1444 Qz1175 Qz1173 Qz189b Qz436 Qz1158 Qz14f7.

Import Qz189c Qz1823 Qz1822.
Lemma admission_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop (blk:bool) spec item:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
active_receipt_gap s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds) Ptr Gap BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh & Apart).
pose proof(fresh_instance_is_reusable s hp q Fresh)as Ready.
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| | |]];
unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg [L End];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(Low & Len & Roof).
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(Gap hp old fresh Block Tx Group q I b len Seg)as Outside.
unfold segment_apart,receipt_region_size in Outside;apply Keep;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma admission_caller_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_receipt_gap s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->
(exists hp stop,heap_ptr_at s hp /\heap_ptr_at t stop /\w2n hp<=w2n stop) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall h a,heap_ptr_at s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group Gap BoLo ArrLo (hp & stop & H & P & Le) Dom Byte GB GT Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as <-;rewrite Tg in U;injection U as <-.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(Older hp _ H);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(admission_index_field s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H Gap BoLo ArrLo I (transaction_field_fits spec I) (conj(proj1 Sl) Sr) Tr Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(admission_index_field s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H Gap BoLo ArrLo Bin ltac:(change(72+8<=80);lia) Sb Rb Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End Qz327e.

Module Qz327f.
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
Definition region_key (env:bool):=if env then strlit "te" else strlit "m".
Definition region_factory (env:bool):=if env then transaction_environment else fresh_message.
Definition region_store env (p:prog 64):=match p with
|Store(Op asm.Add[Var Local k;Const off])_=>bool_decide(k=region_key env) && (w2n off<=?192)
|_=>false end.
Definition region_cut env:=binding_before_sites(bind_key(region_key env))(region_store env)descriptor_tail.
Definition region_tail env:=match region_cut env with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Local Example region_bindings:forall env,region_cut env=Some(DecCall(region_key env)One(descriptor_factory_name(region_factory env))[](region_tail env)) /\
keeps_local(region_key env)(region_tail env)&&nobind(region_key env)(region_tail env)=true.
Proof. destruct env;split;reflexivity. Qed.
Local Lemma region_store_location env p:region_store env p=true ->exists off e,
p=Store(Op asm.Add[Var Local(region_key env);Const off])e /\w2n off<=192.
Proof.
destruct p;try discriminate;unfold region_store;repeat match goal with
| |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply andb_true_iff in B as(K & N);apply bool_decide_spec in K;subst;apply N.leb_le in N;eauto.
Qed.
Theorem constructor_field_frame {F}(rows v:state 64 F)top frame env p:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows descriptor_tail v ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->region_store env p=true ->
lexical_frame descriptor_tail v(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u z r Visit E Good Held.
destruct(region_bindings env)as(Cut & Keep).
destruct(binding_before_sites_sound _ _ _ _ v u p Cut Visit Mark)as(mid & Before & Rest).
pose proof(reached_trans _ _ _ _ _ _ Path(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before)))as At.
destruct(region_store_location env p Mark)as(off & value & -> & Small).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _ At (bound_run _ _ _ _ _ _ _ _ _ Enter))as To.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Enter as(vs & _ & Look & _).
destruct(ProofBatch0081.Qz1b4a.factory_entries(region_factory env))as(Selected & ps & Fn).
assert(Eq:pc=descriptor_factory_body(region_factory env))by(eapply(mapped_body mid _ _ _ _ _ _ _ _ C Fn);exact Look);subst pc.
destruct(observed_output_floor ProofBatch0081.Qz1b4a.factory_start receipt_tail rows _ _ (w2n top)
ProofBatch0081.Qz1b4a.factory_floor_check (proj1 M) ltac:(pose proof receipt_array_cuts;tauto)
ltac:(exists top;split;[exact H|lia]) To Selected)as(hp & Heap & Old & Limit).
assert(Return:val=ValWord hp).
{ destruct env.
- destruct(new_environment_heap_prefix (set_locals ls(dec_clock mid)) last val C Run)as(ptr & P & -> & _);unfold heap_ptr_at in Heap,P;congruence.
- destruct(new_message_heap_prefix (set_locals ls(dec_clock mid)) last val C Run)as(ptr & P & -> & _);unfold heap_ptr_at in Heap,P;congruence. }
subst val.
pose proof(lreach_lkeep _ _ _ _ _ Keep Tail)as Slot.
assert(A:eval u (Op asm.Add[Var Local(region_key env);Const off])=Some(ValWord(hp+off)%w)).
{ apply increment_eval;unfold has_word;rewrite Slot;apply bind_same. }
assert(Low:w2n top<=w2n(hp+off)%w).
{ rewrite <-(n2w_w2n off),frame_slot_offset by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia);lia. }
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;cbn[ValWord]in E.
destruct(eval u value);[|injection E as _ <-;reflexivity];destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- exact(store_above u z _ _ _ (w2n top)(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Path (lreach_reached _ _ _ _ Visit))) A Low E a ltac:(lia)).
Qed.
End Qz327f.
