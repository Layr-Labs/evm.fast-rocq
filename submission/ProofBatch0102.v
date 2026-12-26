From Candidate Require Import ProofBatch0101 ProofBatch0095 ProofBatch0094 ProofBatch0006 ProofBatch0000 ProofBatch0089 ProofBatch0002 ProofBatch0007 ProofBatch0081 ProofBatch0054 ProofBatch0080 ProofBatch0060 ProofBatch0003 ProofBatch0039 ProofBatch0046 ProofBatch0011 ProofBatch0084 ProofBatch0093 ProofBatch0092 ProofBatch0079 ProofBatch0053 ProofBatch0062 ProofBatch0082 ProofBatch0073 ProofBatch0072 ProofBatch0019 ProofBatch0100 ProofBatch0023 ProofBatch0021 ProofBatch0085 ProofBatch0099 ProofBatch0026 ProofBatch0033 ProofBatch0013 ProofBatch0001 ProofBatch0066 ProofBatch0024 ProofBatch0059 ProofBatch0057 ProofBatch0083 ProofBatch0010 ProofBatch0091 ProofBatch0004 ProofBatch0038 ProofBatch0063 ProofBatch0042 ProofBatch0012 ProofBatch0098 ProofBatch0076 ProofBatch0078 ProofBatch0096 ProofBatch0088 ProofBatch0035 ProofBatch0034 ProofBatch0077 ProofBatch0045 ProofBatch0036 ProofBatch0022 ProofBatch0056 ProofBatch0097 ProofBatch0075 ProofBatch0014 ProofBatch0018 ProofBatch0069 ProofBatch0032 ProofBatch0043 ProofBatch0058 ProofBatch0061 ProofBatch0040 ProofBatch0044 ProofBatch0074 ProofBatch0064 ProofBatch0051 ProofBatch0048 ProofBatch0067 ProofBatch0071 ProofBatch0028 ProofBatch0086 ProofBatch0055 ProofBatch0009 ProofBatch0025 ProofBatch0070 ProofBatch0087 ProofBatch0047 ProofBatch0068 ProofBatch0029 ProofBatch0049 ProofBatch0005 ProofBatch0037 ProofBatch0008 ProofBatch0065.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.

Module Qz2580.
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
Import Qz2565 Qz221b Qz21e7 Qzdb Qz3 Qz1f52 Qz46 Qze5 Qz1b09 Qzd8a Qz17 Qz1adc Qz10a8 Qz7e Qz5 Qz67b Qz9fd Qz1d Qz162 Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

(* Account writes before emit_transfer_log can move the heap cursor.
   Only the vector header and the separation of the protected word
   from the original allocation need to survive that prefix. *)
Lemma separated_vector_frame {F}(s x:state 64 F)ev rec l a:
full_packet s ev rec ->frame_record ev ->gas_cell s ev 88=panSem.Word l ->
log_header_frame s x ev ->w2n a+8<=scratchStart ->
(forall data cap,gas_cell s l 0=panSem.Word data ->gas_cell s l 16=panSem.Word(n2w cap) ->
cap<dimword 64 ->w2n data<scratchStart ->
w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->
owned_merge_log x ev (fun p=>p=a \/p=(ev+n2w 88)%w).
Proof.
intros (tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(q & data & n & cap & Slot & (Ptr & Len & Cap) & Floor & Gap & Pos & Fit & Top & _) & _)
(_ & Roof & _) Name (Pub & Head) Low Away.
rewrite Name in Slot;injection Slot as <-.
change scratchEnd with 2965299200 in Roof.
specialize(Head l Name).
exists l,data,n,cap;split;[exact(eq_trans Pub Name)|].
split;[unfold vector_words;repeat split;rewrite Head by(cbn;auto);assumption|].
refine(conj Floor(conj Gap(conj Pos(conj Fit(conj Top _))))).
intros p Choice Cell.
destruct Cell as[(i & I & ->)|Range].
- assert(Bd:i<=16)by(cbn in I;lia).
destruct Choice as[E|E];apply(f_equal w2n)in E;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct Choice as[->| ->].
+ destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
specialize(Away data cap Ptr Cap ltac:(pose proof(w2n_lt l);lia) D);lia.
+ rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem emitter_row_word input ctxt s0 k s x t ev rec l hp ret a bs pl bo tx log msg fence L item r b len:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_emit_transfer_log)x ->
frame_record ev ->active_child s ev ->active_child x ev ->full_packet s ev rec ->
gas_cell s ev 88=panSem.Word l ->log_header_frame s x ev ->
heap_ptr_at x hp ->w2n hp<=w2n heap_limit ->w2n a+8<=w2n hp ->
destruct_gap s bs pl bo tx log msg fence L item ->
List.In r L ->instance_segments r b len ->contained_word b len a ->
evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
memory t a=memory x a.
Proof.
intros D start M Visit Fr E Ex Live Slot Head H Limit Low (_ & Apart) I Seg Cell Run.
refine(emitter_older_word input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Limit Low _ Run).
refine(separated_vector_frame s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Limit;lia.
- intros data cap Data Size Small Heap.
assert(Alloc:packet_allocations s ev data (8*cap)).
{ right;exists l,cap;auto 8. }
specialize(Apart ev E r I data _ b len Alloc Seg).
unfold segment_apart in Apart;unfold contained_word in Cell;lia.
Qed.
End Qz2580.

Module Qz2581.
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
Import Qz1cba Qz221b Qz2580 Qz21e7 Qz21b1 Qz21b3 Qz1f41 Qz2157 Qzdb Qz3 Qze5 Qz1b09 Qzd8a Qz17 Qz7e Qz5 Qz67b Qz1d Qz162 Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Theorem emitter_cache_word input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log buf address msg fence first lo kb ws item b len:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_emit_transfer_log)x ->
frame_record ev ->active_child s ev ->active_child x ev ->full_packet s ev rec ->
gas_cell s ev 88=panSem.Word l ->log_header_frame s x ev ->
heap_ptr_at x hp ->w2n hp<=w2n heap_limit ->w2n bs<=w2n msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
live_cache s ws item ->live_cache x ws item ->cache_regions ws item b len ->contained_word b len a ->
evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
memory t a=memory x a.
Proof.
intros D start M Visit Fr E Ex Live Slot Head H Limit BM
(w & row & L & _ & _ & Placed & Loc & Prefix & _) ((Res & _) & Clear & _) Seed
(h & Ptr & _ & _ & Ws & Cache) Seg Cell Run.
destruct(live_cache_unique s ws item w row Seed (proj1 Prefix))as(-> & ->).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(cache_regions_fit x hp ws item Ws Cache b len Seg)as(_ & _ & End).
unfold contained_word in Cell.
refine(emitter_older_word input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Limit ltac:(lia) _ Run).
refine(separated_vector_frame s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Limit;lia.
- intros data cap Data Size Small Heap.
destruct(Res ev E l data cap Slot Data Size Small Heap)as(Above & _).
destruct Seg as[(-> & ->)|Seg].
+ destruct(cache_slot_below_block s ws bs item Seed Placed);lia.
+ destruct(Loc b len Seg)as[Before|After];[lia|].
assert(Apart:segment_apart data (8*cap) b len).
{ apply NNPP;intro Bad;apply(Clear ev E).
exists ws,item,data,(8*cap),b,len;split;[exact Seed|split;[right;exists l,cap;auto 8|auto 8]]. }
unfold segment_apart in Apart;lia.
Qed.
End Qz2581.

Module Qz2582.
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
Import Qz221b Qz2580 Qz21e7 Qz20b9 Qz1a59 Qz1f4f Qzdb Qz3 Qze5 Qz1b09 Qzd8a Qzd57 Qz11fa Qz17 Qz7e Qz1b90 Qzd6c Qz5 Qz67b Qz1d.
Open Scope N_scope.

Import ListNotations.

Local Opaque guest_table evaluate.

Lemma emitter_lookup_word input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_emit_transfer_log)x ->
frame_record ev ->active_child s ev ->active_child x ev ->full_packet s ev rec ->
gas_cell s ev 88=panSem.Word l ->log_header_frame s x ev ->
w2n log+journal_bytes<=w2n tx ->reserved_log s bs tx msg fence first ev ->
preserves_reservations s x bs tx msg fence first ->
runtime_lookup_layout x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
log_row_cell bs tx msg log ((old++fresh)++warm)a ->
evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
memory t a=memory x a.
Proof.
intros D start M Visit Fr E Ex Live L Head After Res Pres Lay A Run.
pose proof(lookup_layout_below x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
pose proof Lay as(Hp & Al & Hi & F1 & F2 & F3 & F4 & F5 & Bs & Ts & L1 & L2 & L3 & Gr & Nd & Bd).
assert(Low:w2n a+8<=w2n hp)by(destruct A as[Cell|J];[now apply Below|unfold contained_word in J;lia]).
refine(emitter_older_word input ctxt s0 k x t ev hp ret a D M Visit Fr Ex Hp Hi Low _ Run).
refine(separated_vector_frame s x ev rec l a Live Fr L Head _ _).
- change(w2n hp<=scratchStart)in Hi;lia.
- intros data cap Data Size Small Heap.
destruct(Res l data cap L Data Size Small Heap)as(Above & owns & Rt & O).
destruct A as[A|J];[|unfold contained_word in J;lia].
destruct(reserved_lookup_apart x bs tx msg fence first owns data _ (Pres owns Rt) O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(equal_memory_rows x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(equal_memory_rows x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
End Qz2582.

Module Qz2583.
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
Import Qzd6b Qz20b9 Qz1714 Qz16f4 Qz1a85 Qzd57 Qz260 Qz11fa Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz162.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma emitter_rows_post {F}(s t:state 64 F) stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,log_row_cell bs tx msg log (L++(old++fresh)++warm)a ->memory t a=memory s a) ->
heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=scratchStart ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters Bs Ts Keep Pt At Span.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r & b & len & I & Seg & Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r (in_or_app _ _ _(or_intror I)) b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(cold_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:reusable_instance_group t stop(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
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
End Qz2583.

Module Qz2584.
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
Import Qz1cb6 Qz1cba Qz2565 Qz2581 Qz221b Qz21e5 Qz2582 Qz2583 Qz2580 Qz20b9 Qz21b3 Qz24a3 Qz1f41 Qzd62 Qzdb Qz3 Qz2f5 Qz2a5 Qze5 Qz1b09 Qzd8a Qzd57 Qz11fa Qz17 Qz2ff Qz7e Qz1a51 Qz5 Qz67b Qz1d Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Theorem emitter_layout input ctxt s0 k s x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_emit_transfer_log)x ->
frame_record ev ->active_child s ev ->active_child x ev ->full_packet s ev rec ->
gas_cell s ev 88=panSem.Word l ->log_header_frame s x ev ->
w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
pending_reservations s x bs pl rows n bo arr tx log builder msg fence first ->
Step x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Layout Packet Pres Old Run ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & Align & Lim & BT & TF & FM & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(transfer_log_frontier x t _ hp ret (or_introl eq_refl) Mx H Align Lim Run)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
assert(Keep:forall a,log_row_cell bs tx msg log ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(emitter_lookup_word input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After (proj1(proj1 Packet) ev E) (Pres (ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))) Lay Cell Run). }
split.
- refine(emitter_rows_post x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+ intros key I;destruct I as[<-|[<-|[<-|[]]]].
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "journal_n") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "journal") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "journal_cap") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
+ intros a [[B|[T|[Msg|(r & b & len & I & Seg & Cell)]]]|J];try solve[apply Keep;unfold log_row_cell,lookup_layout_cell;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(ready_segments_below x hp r b len (proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I)))) Seg)as End.
exact(emitter_row_word input ctxt s0 k s x t ev rec l hp ret a bs pl bo tx log msg fence L item r b len
D M Visit Fr E Ex Live Slot Head H Lim ltac:(unfold contained_word in Cell;lia) Gap I Seg Cell Run).
- split.
+ pose proof Cx as(h & H0 & _ & _ & Low & C0).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(cache_regions_frame x t hp top ws item C0 (proj1 Span) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_emit_transfer_log,x)(proj1 Mx) eq_refl _ _ Run).
* intros base len a R W.
exact(emitter_cache_word input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log buf address msg fence first lo kb ws item base len
D M Visit Fr E Ex Live Slot Head H Lim ltac:(lia) Layout Packet (proj1 Prefix) Cx R W Run).
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(runtime_lookup_layout_frame x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte (fun a K=>Keep a(or_introl K))).
Qed.
End Qz2584.

Module Qz2585.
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
Import Qz1d6c Qz2565 Qz2226 Qz2566 Qz2260 Qz257f Qz2584 Qz222b Qz21b3 Qz24c5 Qz242d Qz1a59 Qz1f41 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1bf Qz1b09 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz100d Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_emit_layout input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
Qz7e.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Step z.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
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

pose proof(emit_relocation_step input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.
refine(emitter_layout input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb
D M0 (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ev Ex Packet Slot Header After Layout Good _
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old) Call).
intros _ owns Rt;exact(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns Rt))).
Qed.
End Qz2585.

Module Qz2586.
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
Import Qz1cba Qz2565 Qz2583 Qz21b1 Qz20b9 Qz21b3 Qz1f4f Qz1f41 Qz2157 Qzd62 Qz1f52 Qzd8a Qzd57 Qz260 Qz11fa Qz1b90 Qzd6c Qz1a51 Qzf0b Qz5 Qz67b Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

(* A call summary names the writable parts of the old packet.
   Fresh heap allocations need no individual frame lemmas. *)
Theorem packet_write_layout {F}(start s x t:state 64 F) ev bs pl rows n bo arr tx log buf address msg fence first lo kb
(X:word 64->N->Prop) cursor top:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
active_child s ev ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
Step x ->heap_ptr_at x cursor ->heap_ptr_at t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts";strlit "ws"] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
(forall base len,X base len ->packet_allocations s ev base len /\w2n msg+176<=w2n base /\
exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns base len) ->
(forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a) ->Step t.
Proof.
intros builder Step E After Layout Packet Old Ptr Pt Al Span Dom Byte Keys Owned Frame ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(Hp & Align & Lim & BT & TF & FM & F4 & F5 & BG & TG & L1 & L2 & L3 & Gr & _).
assert(cursor=hp)by(unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs") ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts") ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,log_row_cell bs tx msg log ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(lookup_layout_below x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold contained_word in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_ & Above & owns & Rt & O).
destruct A as[A|J];[|unfold contained_word in J;lia].
destruct(reserved_lookup_apart x bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(equal_memory_rows x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(equal_memory_rows x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
split.
- refine(emitter_rows_post x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+ intros key I;apply Keys;cbn in I|-*;tauto.
+ intros a [[B|[T|[Msg|(r & b & len & I & Seg & Cell)]]]|J];try solve[apply Keep;unfold log_row_cell,lookup_layout_cell;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(ready_segments_below x hp r b len (proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I)))) Seg)as End.
apply Frame;[unfold contained_word in Cell;lia|].
intros d size Hit.
pose proof(proj2 Gap ev E r I d size b len (proj1(Owned d size Hit)) Seg)as Clear.
unfold segment_apart in Clear;unfold contained_word in Cell;lia.
- split.
+ destruct Layout as(w & row & L0 & _ & _ & _ & Loc & C & _).
destruct(live_cache_unique s ws item w row (proj1 Prefix)(proj1 C))as(-> & ->).
pose proof Cx as(h & H0 & _ & _ & Low & C0).
unfold heap_ptr_at in Hp,H0;rewrite Hp in H0;injection H0 as <-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(cache_regions_frame x t hp top ws item C0 (proj1 Span) _ Dom Byte _).
* apply Keys;cbn;tauto.
* intros base len a R W.
destruct(cache_regions_fit x hp ws item Low C0 base len R)as(_ & _ & End).
unfold contained_word in W;apply Frame;[lia|].
intros d size Hit;destruct(Owned d size Hit)as(Alloc & Above & _).
destruct R as[(-> & ->)|Seg].
-- destruct(cache_slot_below_block s ws bs item (proj1 Prefix) Placed);lia.
-- destruct(Loc base len Seg)as[Before|High];[lia|].
assert(Off:segment_apart d size base len).
{ apply NNPP;intro Bad;apply(proj1(proj2 Packet) ev E).
exists ws,item,d,size,base,len;exact(conj(proj1 Prefix)(conj Alloc(conj Seg(conj Above(conj High Bad))))). }
unfold segment_apart in Off;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(runtime_lookup_layout_frame x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte (fun a K=>Keep a(or_introl K))).
Qed.
End Qz2586.

Module Qz2587.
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
Import Qz221e Qz2264 Qz2563 Qz2565 Qz2226 Qz2566 Qz21b3 Qz2586 Qz1a59 Qz1f41 Qz101c Qz319 Qzdb Qz3 Qz2a5 Qz1afd Qz352 Qze5 Qz1b09 Qzd8a Qzd57 Qz1c2b Qz17 Qz654 Qz2ff Qz2e4 Qz31f Qz7e Qz1b90 Qz1b0a Qz5 Qz657 Qz100d Qz152 Qzda Qz162 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem deletion_call_layout {F}(start s h x t:state 64 F) pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=fun u=>destruct_layout_step s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->preserves_reservations s x bs tx msg fence first ->Q x ->
mapped h ->active_child h ev ->frame_record ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
Q t.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz101c.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(setter_keeps_frontier (w2n cursor)y t _ My (ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(setter_keeps_heap_alignment y t _ My (ex_intro _ cursor(conj Py A))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(packet_write_layout start s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb (relocated_segment s ev) cursor top
Es After Layout Packet (layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
Py Pt Al (conj More Cap) D Byte _ _ _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "journal_n") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "journal") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "journal_cap") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "ws") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
- intros base len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec (or_introl eq_refl) base len Seg)as(Own & Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (Pres owns Rt))Own).
- intros a Low Clear.
exact(deletion_protected_word s y t ev tx msg hp a tab ok on oo oc size stride key (Word val) ret
H Pub Order R Sy Dom (fun p B=>Keep tab Pub p (or_intror(or_intror B))) My Heap T K V Run
(ex_intro _ cursor(conj Py Low)) Clear).
Qed.
End Qz2587.

Module Qz2588.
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
Import Qz1d6c Qz2587 Qz2261 Qz2565 Qz2226 Qz2260 Qz257f Qz222b Qz1a44 Qz21b3 Qz24c9 Qz24c5 Qz24c7 Qz242d Qz1a59 Qz24cd Qz1f41 Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1bf Qz1b09 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz1a51 Qz5 Qz1181 Qz100d Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_deletion_layout input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
head_orders msg tx s ->remaining_links s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Step z.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(proj1(proj1 Good) ev Ev)as Log.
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
destruct(readable_destruct_deletion_input input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(deletion_call_layout boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call).
Qed.
End Qz2588.

Module Qz2589.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz2564 Qz2567 Qz2568 Qz2566 Qz2569 Qz242d Qz1f41 Qzd62 Qz3 Qz13d6 Qz436 Qz1bf Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz5 Qz100d Qz1d.
Import Qz257e Qz1f42 Qz1a44.
Import Qz2565.
Import Qz2585 Qz21b3.
Import Qz2588.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Section Sites.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem destruct_layout_preserved input ctxt s0 k sys t lower root stack ev rec tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
head_orders msg tx s ->remaining_links s tx ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
Step t.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
refine(destruct_layout s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After main sys t lower ev rec
M (proj1 St) Site Fetch Fr Gap (executing_stack_floor s ev rec St) Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(destruct_warm_layout s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(destruct_alive_layout input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(destruct_getter_layout input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(destruct_move_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(destruct_emit_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(destruct_deletion_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qz2589.

Module Qz258a.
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
Import Qz1cba Qz2564 Qz1f53 Qz21b1 Qz21b3 Qz2089 Qz1f4f Qz1f58 Qz1f1f Qz1f41 Qzd62 Qz2016 Qz1f52 Qzd8a Qz90 Qz1a51 Qz5 Qz162.
Import Qz2565.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

(* The log vector and deletion table may both grow during SELFDESTRUCT.
   Their old allocations need separation, but new ones are above every
   segment of the original cache and every row in the common list. *)
Lemma destruct_packet_join {F}(start s t:state 64 F) ev hp bs pl rows n bo arr tx log buf address msg fence first lo kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->active_child t ev ->heap_ptr_at s hp ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/w2n hp<=w2n b) ->
reserved_log t bs tx msg fence first ev ->log_capacity_ok t ->
destruct_layout_step s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Layout Old E Et Hp Origin Log Capacity Step.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Old E)
as(ws & item & L & Placed & Gap & Common & Prefix).
destruct(Step ws item L Placed Gap Common Prefix)as(Preserved & Cached).
pose proof(proj2 Gap ev E)as Apart.
pose proof(proj1(proj2 Old))as Clear.
split;[split|split;[|exact Capacity]].
- intros e Ae;rewrite(Id e Ae);exact Log.
- intros e Ae;rewrite(Id e Ae).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Preserved _).
intros r I b len c k Alloc Seg.
destruct(Origin b len Alloc)as[Prev|Fresh];[exact(Apart r I b len c k Prev Seg)|].
destruct Common as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct Prefix as(_ & _ & _ & h & old & fresh & warm & Lay & _).
pose proof(proj1 Lay)as H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
right;refine(N.le_trans _ _ _ _ Fresh).
exact(ready_segments_below s hp r c k (proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I)))) Seg).
- intros e Ae (w & q & b & len & c & k & Cache & Alloc & Seg & Low & Above & Bad);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q (proj1 Cached) Cache)as(-> & ->).
destruct(Origin b len Alloc)as[Prev|Fresh].
+ apply(Clear ev E);exists ws,item,b,len,c,k;exact(conj(proj1 Prefix)(conj Prev(conj Seg(conj Low(conj Above Bad))))).
+ destruct(proj1 Prefix)as(h & H & _ & _ & Ws & C0).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(cache_regions_fit s hp ws item Ws C0 c k (or_intror Seg))as(_ & _ & End).
apply Bad;right;lia.
Qed.
End Qz258a.

Module Qz258b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d6c Qz2564 Qz2589 Qz258a Qz1a44 Qz21b3 Qz24cf Qz2430 Qz24a3 Qz1f41 Qzd62 Qzdb Qz3 Qz436 Qz1bf Qzd8a Qz22 Qz1ba9 Qzd57 Qz17 Qz90 Qz2ff Qz60f Qz7e Qz1b0a Qz1a3 Qzd6c Qzf0b Qz5 Qz1d Qz162.
Import Qz2565.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Section Loss.
Context (s t:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(destruct_layout_step s t bs pl rows n bo arr tx log buf address msg fence first lo kb).

Definition destruct_headers ev (hp:word 64):Prop:=
(forall b len,relocated_segment t ev b len ->relocated_segment s ev b len \/w2n hp<=w2n b) /\
forall l data cap,gas_cell t ev 88=panSem.Word l ->gas_cell t l 0=panSem.Word data ->
gas_cell t l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->
(gas_cell s ev 88=panSem.Word l /\gas_cell s l 0=panSem.Word data /\gas_cell s l 16=panSem.Word(n2w cap)) \/
(w2n hp<=w2n data /\2<=cap /\
exists owns,runtime_tables_owning t bs tx msg fence first owns /\owns data (8*cap)).

Lemma headers_post start ev hp:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->active_child t ev ->heap_ptr_at s hp ->w2n msg+176<=w2n hp ->
pending_reservations s t bs pl rows n bo arr tx log builder msg fence first ->
destruct_headers ev hp ->Step ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Layout Old Act Et Hp Low Pres (Del & Vector) Keep.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Old Act)
as(ws & item & L & Placed & Gap & Rows & Prefix).
destruct(Keep ws item L Placed Gap Rows Prefix)as(_ & _ & _ & _ & top & prev & fresh & warm & Lay & _).
assert(Tables:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first)
by(exists top,prev,fresh,warm;exact Lay).
specialize(Pres Tables).
refine(destruct_packet_join start s t ev hp bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout Old Act Et Hp _ _ _ Keep).
- intros b len [D|(l & c & S0 & Data & Size & Small & Heap & Len)].
+ destruct(Del b len D);[left;now left|now right].
+ destruct(Vector l b c S0 Data Size Small)as[(A & B & C)|(Above & _)];[left;right;exists l,c;auto 8|now right].
- intros l data cap Slot Data Size Small Heap.
destruct(Vector l data cap Slot Data Size Small)as[(A & B & C)|(Above & _ & Own)].
+ destruct(proj1(proj1 Old) ev Act l data cap A B C Small Heap)as(Floor & owns & T & O).
split;[exact Floor|exists owns;exact(conj(Pres owns T)O)].
+ split;[lia|exact Own].
- intros e E l data Slot Data Tiny.
assert(e=ev)by(unfold active_child in E,Et;rewrite Et in E;now injection E).
subst e;destruct(Vector l data 1 Slot Data Tiny ltac:(change(dimword 64)with 18446744073709551616;lia))
as[(A & B & C)|(_ & Impossible & _)];[exact(proj2(proj2 Old) ev Act l data A B C)|lia].
Qed.






End Loss.
End Qz258b.

Module Qz258c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b62 Qz20ad Qz5dc Qz1250 Qzdb Qz3 Qz2f5 Qz1b64 Qz1b63 Qz2f4 Qz352 Qz46 Qze5 Qzd8a Qz17 Qz1adc Qz2ff Qz78e Qz10a8 Qz19d Qz31f Qz7e Qz5 Qz1d Qz162 Qz4b.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Local Opaque evaluate guest_table guestAst.

Lemma emitter_vector_origin input ctxt s0 k en t ev l hp top rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->heap_ptr_at t top ->
gas_cell en ev 88=panSem.Word l ->
owned_merge_log en ev (fun p=>p=(ev+n2w 88)%w) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
gas_cell t ev 88=panSem.Word l /\vector_origin en t l (w2n hp) top.
Proof.
intros D start M Enter Fr Ev H Hi Pt Slot Layout Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append_mg en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- unfold gas_cell,vector_origin;unfold gas_cell;rewrite(f_equal fst Same:memory t=memory en).
split;[exact Slot|intros;now left].
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(ProofBatch0081.Qz1b64.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) ProofBatch0081.Qz1b64.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ProofBatch0081.Qz1b64.ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.

assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(emitter_prefix_scratch input ctxt s0 k en x ProofBatch0081.Qz1b64.log_site ProofBatch0081.Qz1b64.log_args p D(proj1 M)Enter High At(conj eq_refl eq_refl)). }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct Layout as(q & data & n & cap & Pub & (Data & Len & Size) & Above & Gap & Rest).
rewrite Slot in Pub;injection Pub as <-.
assert(Sx:gas_cell x ev 88=panSem.Word l).
{ unfold gas_cell;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot. }
assert(Vx:vector_words x l data n cap).
{ unfold vector_words,gas_cell;repeat split;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0081.Qz1b64.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0081.Qz1b64.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).

set(y:=set_locals ls(dec_clock x)).
assert(Pz:heap_ptr_at z top)by(unfold heap_ptr_at in *;rewrite(f_equal snd Same:globals t=globals z)in Pt;exact Pt).
assert(Owned:owned_merge_log y ev (fun p=>p=(ev+n2w 88)%w)).
{ exists l,data,n,cap;exact(conj Sx(conj Vx(conj Above(conj Gap Rest)))). }
split.
+ unfold gas_cell;rewrite(f_equal fst Same:memory t=memory z).
rewrite(proj2(append_owned_log y z ev entry h v (fun p=>p=(ev+n2w 88)%w) Mx Fr Ptr (proj2 Bound)
ltac:(intros p Eq;right;rewrite Eq,Off;lia) eq_refl Owned Name Log Ex) _ eq_refl);exact Sx.
+ refine(vector_origin_frame en z t l (w2n hp) top top _ (N.le_refl _) _).
2:{ intros;unfold gas_cell;now rewrite(f_equal fst Same:memory t=memory z). }
refine(vector_origin_append en y z ev l (w2n hp) h top (fun _=>False) entry v
Mx Fr Name Log Sx (proj1 Bound) _ _ Pz Ex).
* exists data,n,cap;refine(conj Ptr(conj(proj2 Bound)(conj Vx _))).
destruct Rest as(Pos & Fit & End & _);repeat split;try assumption;contradiction.
* refine(vector_origin_frame en en y l (w2n hp) hp h (vector_origin_start _ _ _ _) (proj1 Bound) _).
intros i I;change(gas_cell x l i=gas_cell en l i);unfold gas_cell.
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia);reflexivity.
Qed.
End Qz258c.

Module Qz258d.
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
Import Qz221b Qz21e5 Qz2582 Qz258c Qz2381 Qz20b9 Qz1a59 Qz1f4f Qzdb Qz3 Qz2a5 Qze5 Qz1b09 Qzd8a Qzd57 Qz11fa Qz17 Qz1adc Qz2ff Qz10a8 Qz7e Qzd6c Qzf0b Qz5 Qz1d Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Definition vector_post {F}(s t:state 64 F) ev l (hp:word 64) bs tx msg fence first:Prop:=
gas_cell t ev 88=panSem.Word l /\
forall data cap,gas_cell t l 0=panSem.Word data ->gas_cell t l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->
(gas_cell s l 0=panSem.Word data /\gas_cell s l 16=panSem.Word(n2w cap)) \/
(w2n hp<=w2n data /\2<=cap /\
exists owns,runtime_tables_owning t bs tx msg fence first owns /\owns data (8*cap)).

Lemma vector_post_keep {F}(s x t:state 64 F)ev l hp bs tx msg fence first:
vector_post s x ev l hp bs tx msg fence first ->log_header_frame x t ev ->
preserves_reservations x t bs tx msg fence first ->vector_post s t ev l hp bs tx msg fence first.
Proof.
intros (Slot & Post) (Pub & Head) Keep.
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Head l Slot)in Data,Size by(cbn;auto).
destruct(Post data cap Data Size Small)as[Prev|(Above & Big & owns & Rt & O)];[now left|right].
exact(conj Above(conj Big(ex_intro _ owns(conj(Keep owns Rt)O)))).
Qed.

Theorem emitter_vector_post input ctxt s0 k s x t ev rec l ret bs pl rows n bo arr tx log builder msg fence first cursor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_emit_transfer_log)x ->
frame_record ev ->active_child s ev ->active_child x ev ->full_packet s ev rec ->
gas_cell s ev 88=panSem.Word l ->log_header_frame s x ev ->
w2n log+journal_bytes<=w2n tx ->
Qz1f4f.reserved_log s bs tx msg fence first ev ->
gas_cell s l 16<>panSem.Word(n2w 1) ->
preserves_reservations s x bs tx msg fence first ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at x cursor ->
evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
vector_post s t ev l cursor bs tx msg fence first.
Proof.
intros D start M Visit Fr E Ex Live Slot Head After Res Big Pres (hp & old & fresh & warm & Lay) Ptr Run.
assert(cursor=hp)by(unfold heap_ptr_at in Ptr;rewrite(proj1 Lay)in Ptr;now injection Ptr).
subst cursor.
pose proof Lay as(H & Align & Lim & BT & TF & FM & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(transfer_log_frontier x t _ hp ret (or_introl eq_refl) Mx H Align Lim Run)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
assert(Keep:forall a,log_row_cell bs tx msg log ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(emitter_lookup_word input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After Res Pres Lay Cell Run). }

pose proof(runtime_lookup_layout_frame x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte (fun a K=>Keep a(or_introl K)))as Post.
destruct Head as(Pub & Fields).
assert(Owned:owned_merge_log x ev(fun p=>p=(ev+n2w 88)%w)).
{ destruct Live as(tab & keys & nodes & ord & oc & size & stride & _ & _ & _ &
(q & data & count & cap & S & (V0 & V8 & V16) & Low & Gap & Pos & Fit & End & Clear) & _).
rewrite Slot in S;injection S as <-.
exists l,data,count,cap;split;[exact(eq_trans Pub Slot)|].
split;[unfold vector_words;repeat split;rewrite(Fields l Slot)by(cbn;auto);assumption|].
refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
intros p Eq;apply Clear;now left. }
destruct(emitter_vector_origin input ctxt s0 k x t ev l hp top ret D M Visit Fr Ex H Lim Pt (eq_trans Pub Slot) Owned Run)as(SlotT & Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[(D0 & C0)|(Floor & End & Wide & BigCap)].
- left;rewrite(Fields l Slot)in D0,C0 by(cbn;auto);auto.
- right;split;[exact Floor|split;[exact Wide|]].
destruct BigCap as[Large|Tiny];[|rewrite(Fields l Slot)in Tiny by(cbn;auto);contradiction].
exact(proj2(reserve_after_layout x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm data (8*cap)
Lay Post Floor ltac:(lia) End)).
Qed.
End Qz258d.

Module Qz258e.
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
Import Qz1d6c Qz2226 Qz258b Qz2260 Qz257f Qz258d Qz222b Qz21b3 Qz24c5 Qz242d Qz1a59 Qz1f41 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1bf Qz1b09 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1b0a Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_emit_vector input ctxt initial k address lo kb hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
Qz7e.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_ptr_at s hp ->vector_post s z ev l hp bs tx msg fence first.
Proof.
intros D boot main builder Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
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

pose proof(emit_relocation_step input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.

destruct(Prefix _ (or_introl(or_introl eq_refl)))as(Tables & Cov & _).
destruct(Cov hp Hp)as(cursor & Ptr & Grow & _).
assert(Big:gas_cell s l 16<>panSem.Word(n2w 1)).
{ pose proof Packet as(tab & keys & nodes & ord & oc & size & stride & _ & _ & _ &
(q & data & count & cap & S & (V0 & V8 & V16) & _) & _).
rewrite Slot in S;injection S as <-;exact(proj2(proj2 Good) ev Ev l data Slot V0). }
destruct(emitter_vector_post input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log builder msg fence first cursor
D M0 (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ev Ex Packet Slot Header After
(proj1(proj1 Good)ev Ev) Big
(fun owns Rt=>preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns Rt)))
(proj1(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))
Ptr Call)as(SlotT & Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[Prev|(Above & Rest)];[now left|right;split;[lia|exact Rest]].
Qed.

Lemma headers_from_vector s t ev l hp bs tx msg fence first:
gas_cell s ev 88=panSem.Word l ->
(forall b len,relocated_segment t ev b len ->relocated_segment s ev b len \/w2n hp<=w2n b) ->
vector_post s t ev l hp bs tx msg fence first ->
destruct_headers s t bs tx msg fence first ev hp.
Proof.
intros Slot Back (End & Post);split;[exact Back|].
intros q data cap Q Data Size Small;rewrite End in Q;injection Q as <-.
destruct(Post data cap Data Size Small)as[Old|New];[left;auto|now right].
Qed.
End Qz258e.

Module Qz258f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz258e Qz258b Qz258d Qz222b Qz1a59 Qzdb Qz46 Qz1b09 Qz90 Qz1b0a Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Section Headers.
Context (s:S)(ev l hp bs tx msg fence first:word 64).
Definition header_post (x:S):Prop:=
gas_cell x ev 136=gas_cell s ev 136 /\
(forall b len,relocated_segment x ev b len ->relocated_segment s ev b len \/w2n hp<=w2n b) /\
vector_post s x ev l hp bs tx msg fence first.

Lemma header_post_initial:gas_cell s ev 88=panSem.Word l ->header_post s.
Proof.
intros Slot;split;[reflexivity|split;[auto|]].
split;[exact Slot|intros;now left].
Qed.

Lemma header_post_result x:gas_cell s ev 88=panSem.Word l ->header_post x ->
destruct_headers s x bs tx msg fence first ev hp.
Proof. intros Slot (_ & Back & Post);exact(headers_from_vector s x ev l hp bs tx msg fence first Slot Back Post). Qed.

Lemma header_post_frame x y rec:
full_packet s ev rec ->header_post x ->
(forall p,prefix_watch ev rec l p ->memory y p=memory x p) ->
preserves_reservations x y bs tx msg fence first ->header_post y.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & Init & _ &
(Lo & ON & NK & KT & TE) & _ & Rec & _) (Slot & Back & Post) Keep Own.
assert(Pub:gas_cell y ev 136=gas_cell x ev 136)by(apply Keep;right;now left).
split;[exact(eq_trans Pub Slot)|split].
2:{ refine(vector_post_keep s x y ev l hp bs tx msg fence first Post _ Own).
apply(watch_header x y ev l(proj1 Post));intros p I;apply Keep;now left. }
intros b len (d & k & n & o & c & S0 & K & N & O & C & Rest).
rewrite Pub,Slot,Init in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->gas_cell y tab i=gas_cell x tab i).
{ intros i Small;apply Keep;right;right;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
apply Back;exists tab,k,n,o,c;rewrite Slot;auto 8.
Qed.
End Headers.
End Qz258f.

Module Qz2590.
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
Import Qz221e Qz2264 Qz2562 Qz2563 Qz258e Qz2226 Qz258b Qz258d Qz1a59 Qz24cd Qz18ac Qz101c Qz319 Qzdb Qz3 Qz1afd Qz352 Qze5 Qz1b09 Qzd8a Qz1c2b Qz1c14 Qz17 Qz654 Qz2ff Qz2e4 Qz31f Qz7e Qz1b90 Qz19b7 Qz5 Qz657 Qz100d Qz152 Qzda Qz162 Qz1a2.
Import Qz258f Qz24ce Qz46.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem deletion_vector_headers (s h x t:state 64 HostMemory.HostMemory) l ev rec tail bs tx msg fence first hp site args body ls rt ret:
mapped h ->active_child h ev ->frame_record ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
gas_cell s ev 88=Word l ->preserves_reservations s x bs tx msg fence first ->
vector_post s x ev l hp bs tx msg fence first ->
header_post s ev l hp bs tx msg fence first t.
Proof.
intros M Ev Fr Res H Msg Tx Packet Step Dom Keep Heap At Here En Run SlotL Pres Old.
destruct(deletion_call_headers s h x t ev rec tx msg hp site args body ls rt ret
M Ev Fr H Packet Step Dom Keep Heap At Here En Run)as(Header & Back).
split.
{ destruct(deletion_call_reserved s h x t ev rec tail bs tx msg fence first hp site args body ls rt ret
M Ev Fr Res H Msg Tx Packet Step Dom Keep Heap At Here En Run)as(_ & Words).
destruct Packet as(tab & keys & nodes & ord & cap & size & stride & Pub & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 136)%w=w2n ev+136)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
unfold gas_cell;rewrite Words by (rewrite Off;change(scratchStart<=w2n ev)in Pf;lia).
exact(Keep tab Pub _ (or_intror(or_introl eq_refl))). }
split;[exact Back|refine(vector_post_keep s x t ev l hp bs tx msg fence first Old Header _)].
destruct Packet as(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _).
destruct En as(vs & Args & Look & Tick).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz101c.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(setter_keeps_frontier (w2n cursor)y t _ My (ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(setter_keeps_heap_alignment y t _ My (ex_intro _ cursor(conj Py A))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
pose proof(block_set_names y t ret My Run)as Keys.
intros owns Rt.
pose proof(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns Rt)as Tables.
refine(reserved_tables_across_layout_frame y t bs tx msg fence first cursor top owns Tables Py Pt Al (conj More Cap)
(Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) D Byte _).
intros old fresh warm Bl Tr W G a A0.
assert(Fz:frozen_lookup y cursor bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(frozen_lookup_below y cursor bs tx msg fence first owns Tables Py a Fz)as Bound.
refine(deletion_protected_word s y t ev tx msg hp a tab ok on oo oc size stride key (Word val) ret
H Pub Order R Sy Dom (fun p B=>Keep tab Pub p (or_intror(or_intror B))) My Heap T K V Run
(ex_intro _ cursor(conj Py Bound)) _).
intros base len Seg;destruct Res as(more & R0 & Reg).
destruct(Reg ev rec (or_introl eq_refl)base len Seg)as(Own & Above).
exact(saved_frozen_apart s y bs tx msg fence first cursor owns more base len a
(preserve_reservations_trans s x y _ _ _ _ _ Pres (preserve_reservations_frame x y _ _ _ _ _ eq_refl))
R0 Own Above Fz).
Qed.
End Qz2590.

Module Qz2591.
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
Import Qz1d6c Qz2261 Qz2590 Qz258e Qz2226 Qz258b Qz221b Qz2260 Qz257f Qz258d Qz222b Qz1a44 Qz21b3 Qz24c9 Qz24c5 Qz24c7 Qz242d Qz1a59 Qz24cd Qz1f41 Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1bf Qz1b09 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz50 Qz1a3 Qz1a51 Qz5 Qz1181 Qz100d Qz1d Qz162.
Import Qz258f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_deletion_headers input ctxt initial k address lo kb cursor start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
head_orders msg tx s ->remaining_links s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_ptr_at s cursor ->header_post s ev l cursor bs tx msg fence first z.
Proof.
intros D boot main builder Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(proj1(proj1 Good) ev Ev)as Log.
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
destruct(readable_destruct_deletion_input input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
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
refine(destruct_emit_vector input ctxt initial k address lo kb hp start s h q argv u p ls0 rt0 val w root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq A C Ent R _ Ptr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ A) C Ent)as Into.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Path))as Cut;rewrite R in Cut;exact Cut.
Qed.
End Qz2591.

Module Qz2592.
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
Import Qz1d6c Qz2229 Qz222c Qz258e Qz221a Qz2260 Qz258f Qz222b Qz21b3 Qz24c5 Qz24c7 Qz242d Qz1f41 Qzd62 Qzdb Qz3 Qz436 Qz1bf Qz46 Qz1b09 Qzd8a Qzd57 Qz17 Qzdfe Qz13a3 Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_emit_headers input ctxt initial k address lo kb hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
Qz7e.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_ptr_at s hp ->header_post s ev l hp bs tx msg fence first z.
Proof.
intros D boot main builder Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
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
pose proof(reserved_emit_layout s ev rec bs tx msg fence first hp Fr Packet (proj1(proj1 Good)ev Ev) Hp Hi ltac:(lia) ltac:(lia))as Seed.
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
- exact(destruct_emit_vector input ctxt initial k address lo kb hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
End Qz2592.

Module Qz2593.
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
Import Qz1cb5 Qz1d6c Qz2233 Qz24c3 Qz2437 Qz24bb Qz2282 Qz222b Qz225b Qz24c4 Qz242d Qz2281 Qz1a59 Qz109f Qz3 Qz1 Qz436 Qz1bf Qz46 Qz1ebf Qz1192 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_prefix_watch input ctxt initial k main start (o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f (List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"]) ->lreach opcode h site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,prefix_watch ev rec l p ->memory z p=memory x p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal.
destruct(nested_frame_geometry _ _ _ (proj1 Bo))as((Fr & Gap & _) & _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(header_witness input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High & Place & Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(bal_inv_frame o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|[]]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(frozen_destruct_warm y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx (bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)as(_ & Frame & Keep).
exact(Keep addr High).
- destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:separated_block_account_key bs (ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:lookup_key y bs tx (ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(paid_low_key y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(key_facts_of_lookup y bs tx _ (proj2(proj2 Ty)) Mode)as(Tx & Bl).
exact(header_alive y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx (proj1 Ty) Tx eq_refl High Safe Call).
- destruct(readable_getter_inputs input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(lookup_indexes_data x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
exact(readable_getter_watch input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) Mx Tc key
(readable_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) Key)
eq_refl High Safe Call).
- destruct(readable_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(Keep addr High Safe).
Qed.
End Qz2593.

Module Qz2594.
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
Import Qz1cb5 Qz1d6c Qz2233 Qz2593 Qz24c3 Qz24bb Qz258f Qz225b Qz242d Qz2286 Qz2222 Qz2287 Qz109f Qz3 Qz1 Qz436 Qz1bf Qz46 Qz1b09 Qz1ebf Qz1192 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_prefix_headers input ctxt initial k main start hp (o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f (List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"]) ->lreach opcode h site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
header_post o ev l hp bs tx msg fence first x ->header_post o ev l hp bs tx msg fence first z.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound Old.
destruct(nested_frame_geometry _ _ _ (proj1 Bo))as((Fr & Gap & _) & _).
assert(Packet:full_packet o ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 Bo)))))).
refine(header_post_frame o ev l hp bs tx msg fence first x z rec Packet Old _ _).
{ exact(destruct_prefix_watch input ctxt initial k main start o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound). }
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(bal_inv_frame o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct Name as[<-|[<-|[<-|[<-|[]]]]].
3:{ destruct(readable_getter_sites input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(Pass & _).
intros owns Rt;exact(Pass owns Rt). }
all:enough(Rel:relocation_step x z bs tx msg fence first)by
(intros owns Rt;exact(proj1(Rel owns Rt))).
+ destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
refine(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl) _).
exact(warm_relocation y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx (bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call).
+ destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:separated_block_account_key bs (ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:lookup_key y bs tx (ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(paid_low_key y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(key_facts_of_lookup y bs tx _ (proj2(proj2 Ty)) Mode)as(Tx & Bl).
refine(relocation_trans x y z _ _ _ _ _ (relocation_frame x y _ _ _ _ _ eq_refl) _).
exact(alive_relocation input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Tx Bl eq_refl (proj1 Ty)).
+ destruct(readable_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(proj2 Cov).
Qed.
End Qz2594.

Module Qz2595.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz1be Qz2226 Qz1d6f Qz228a Qz2149 Qz109f Qz3 Qz352 Qze5 Qz4c Qz2bf Qz45b Qz1c2b Qz195d Qz17 Qz946 Qz2ff Qz945 Qz31f Qz7e Qz50 Qz51 Qz484 Qz1233 Qz5 Qz100d Qz1a2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_header_flow {F}(h t:state 64 F) ev (P:state 64 F->Prop) r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,mapped x ->operand_heap x y ->
(forall a,sstore_word ev a ->w2n a+8<=w2n ev+240 ->memory y a=memory x a) ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->P t.
Proof.
intros M Ev Fr Move Write Init Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active L))Ev). }
refine(mapped_lexical_check opcode h P destruct_leaf destruct_calls M _ _ _ destruct_checked r t Init Run _).
- intros x y Mx Eq D B;apply(Move x y Mx);[|intros;now rewrite(f_equal fst Eq:memory y=memory x)].
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(Move x z(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))
(destruct_leaf_heap h x z ev q o (proj1 M)(Active q x L)Fr Check L Body Flow)_ Px).
intros a Slots MaskRange.
pose proof(proj1 M)as C.
specialize(Active q x L).
apply orb_true_iff in Check as[Check|Sq].
+ assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz51.read_only Qz50.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z o (lreach_code _ _ _ _ C L) Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+ destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Active A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body)));destruct In as[<-|[]];apply Slots;cbn;tauto.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold destruct_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))_ Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ refine(Move x z Mx(sstore_frame_call x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow)_ Px).
intros a Slots _;exact(sstore_frame_word x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow a Slots).
+ apply bool_decide_spec in Mask;subst f.
refine(Move x z Mx(binding_heap x ev (strlit "to_address_masked") args 0 body ls rt o z eq_refl Mx Fr (Active site x L) En Body Flow)_ Px).
intros a Slots MaskRange.
destruct En as(vs & _ & Look & _);set(en:=set_locals ls(dec_clock x))in *.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs body ls rt Look en z ex (proj1 Mx) Body). }
assert(D:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(proj2(to_address_masked_writes en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));lia.
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))destruct_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qz2595.

Module Qz2596.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz258d Qz258f Qz222b Qz1a59 Qz228a Qzdb Qz2da Qz46 Qze5 Qz1b09 Qz90 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Section Headers.
Context (s:S)(ev l hp bs tx msg fence first:word 64).

Lemma header_move x y rec:
frame_record ev ->gas_cell s ev 88=panSem.Word l ->
full_packet s ev rec ->header_post s ev l hp bs tx msg fence first x ->
(forall p,sstore_word ev p ->w2n p+8<=w2n ev+240 ->handler_outside ev rec p ->memory y p=memory x p) ->
preserves_reservations x y bs tx msg fence first ->header_post s ev l hp bs tx msg fence first y.
Proof.
intros (_ & Roof & _) Read (tab & keys & nodes & ord & cap & size & stride & Init & _ &
(Lo & ON & NK & KT & TE) & (l0 & data & n0 & count & Read0 & _ & High & Gap & _) & Rec & Head & _) (Slot & Back & Post) Keep Own.
rewrite Read in Read0;injection Read0 as <-;specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall p, (w2n rec+104<=w2n p /\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/ w2n p=w2n ev+136) ->memory y p=memory x p).
{ intros p H;apply Keep;[|lia|split;[|intro E;apply(f_equal w2n)in E;lia]];
intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia. }
assert(Pub:gas_cell y ev 136=gas_cell x ev 136)by(apply Kp;rewrite Off by lia;lia).
split;[exact(eq_trans Pub Slot)|split].
2:{ refine(vector_post_keep s x y ev l hp bs tx msg fence first Post _ Own).
apply(watch_header x y ev l(proj1 Post));intros p [->|(i & I & ->)];apply Kp.
- rewrite Off by lia;lia.
- assert(Bd:i<=16)by(cbn in I;intuition lia).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros b len (d & k & n & o & c & S0 & K & N & O & C & Rest).
rewrite Pub,Slot,Init in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->gas_cell y tab i=gas_cell x tab i).
{ intros i Small;apply Kp;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
apply Back;exists tab,k,n,o,c;rewrite Slot;auto 8.
Qed.
End Headers.
End Qz2596.

Module Qz2597.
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
Import Qz2226 Qz2595 Qz2596 Qz258f Qz1a59 Qzdb Qz3 Qz2f5 Qz1 Qz13c6 Qz2df Qz352 Qz1bf Qz2b2 Qze5 Qz1b09 Qzd8a Qz45b Qz17 Qz90 Qz2ff Qz10 Qzef9 Qz31f Qz7e Qz9ff Qz50 Qz13e8 Qz1919 Qz1a51 Qz5 Qz1cd2 Qz1cd3 Qz100d Qzc Qzed0.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Context (s:S)(ev rec l hp bs tx msg fence first:word 64).
Local Abbreviation Step:=(header_post s ev l hp bs tx msg fence first).

Theorem header_dispatch main (start t:S) lower:
mapped start ->startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
gas_cell s ev 88=panSem.Word l ->full_packet s ev rec ->
lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->Step x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z) ->
evaluate(frame_dispatch_call,s)=(None,t) ->Step t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Slot Packet Time Writers Call.
assert(Same:forall x y,state_frame y=state_frame x ->Step x ->Step y).
{ intros x y Eq Pre;refine(header_move s ev l hp bs tx msg fence first x y rec Fe Slot Packet Pre _
(preserve_reservations_frame x y _ _ _ _ _ Eq));intros;now rewrite(f_equal (@memory 64 _) Eq:memory y=memory x). }
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,y) ->finish_or_error r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1 Live)).
refine(destruct_header_flow h y ev Step r lower (path_mapped _ _ _ _ Map Hit) Ev Fe _ _ _ Run Good End).
- intros x z _ (G & D & B & W) H Pre.
refine(header_move s ev l hp bs tx msg fence first x z rec Fe Slot Packet Pre _ _).
+ intros p I J _;exact(H p I J).
+ intros owns Rt;exact(runtime_tables_heap_frame x z bs tx msg fence first owns Rt D B (fun key _=>f_equal (fun gs=>FLOOKUP gs key) G) W).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- exact(Same s h Eq(header_post_initial s ev l hp bs tx msg fence first Slot)). }
set(op:=255)in Fetch.
assert(Kind:List.In op simple2_ops)by(right;now left).
set(Q:=fun y:S=>Step y /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[exact(Same x y SF W)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code s);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(Same z (set_locals(locals s)z) eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & Fin).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).

apply(Same last t Fin).
refine(header_move s ev l hp bs tx msg fence first z last rec Fe Slot Packet Qz _ _).
+ destruct(exception_frame_keys entry last ev rec err v [strlit "ev"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(_ & Foot).
intros p _ _ Hand;exact(Foot p Hand).
+ intros owns Rt;refine(runtime_tables_heap_frame z last bs tx msg fence first owns Rt Dom Be Keys _).
intros p H0;apply Words;lia.
Qed.
End Dispatch.
End Qz2597.

Module Qz2598.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d6c Qz2591 Qz2592 Qz2589 Qz258b Qz2594 Qz2597 Qz258f Qz1a44 Qz21b3 Qz24cf Qz2430 Qz1f41 Qz1f42 Qzd62 Qz3 Qz13d6 Qz436 Qz1bf Qz22 Qz1ba9 Qzd57 Qz17 Qz13a3 Qz90 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Section Loss.
Context (s t:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Theorem destruct_packet_closed input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
head_orders msg tx s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
forall root stack ev rec tail l aa ak,
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->
~log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo ->
False.
Proof.
intros D start main Root Site U P Time Floor Orders Before After Old Layout
root stack ev rec tail l aa ak B Fetch Call Saved Bad.
pose proof(proj1(proj1 Old))as Res.
pose proof Saved as(Loc & Marks & _).
pose proof B as(_ & _ & ((Ev & _) & L) & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(readable_destruct_reserved input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch B (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as(Pres & Et & Ct & SavedCells).
pose proof(destruct_layout_preserved s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Old Layout
B (Loc ev Ev) Order Fetch Call)as Keep.

apply Bad;refine(headers_post s t bs pl rows n bo arr tx log buf address msg fence first lo kb start ev hp Layout Old Ev Et Hp ltac:(lia) Pres _ Keep).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj2 B)))as(St & (Packet & _) & _ & Slot).
refine(header_post_result s ev l hp bs tx msg fence first t Slot _).
refine(header_dispatch s ev rec l hp bs tx msg fence first main sys t lower
Ms (proj1 St) Site Fetch Fr Gap (executing_stack_floor s ev rec St) Slot Packet Time _ Call).
intros h site f args x body ls rt v z Hit Eq Name At Here Pre En Run Bound.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
change(List.In f (List.map strlit ["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(destruct_prefix_headers input ctxt s0 k main sys hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak lower
D Root U P Ms Site Fetch B (Loc ev Ev) Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq Prefix At Here En Run Bound Pre).
- exact(destruct_emit_headers input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Old Root U P Before After Ms Site Fetch B (Loc ev Ev) Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
- exact(destruct_deletion_headers input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Orders Marks Layout Old Root U P Before After Ms Site Fetch B (Loc ev Ev) Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
Qed.
End Loss.
End Qz2598.

Module Qz2599.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2534 Qz2327 Qz2324 Qz235d Qz21b3 Qz2447 Qz2435 Qz2430 Qz2248 Qz1f41 Qz1843 Qz1cb0 Qz1cad Qz1b19 Qz1bf Qz1c5 Qz2b2 Qzd8a Qzd57 Qz1cab Qz191 Qz17 Qz13a3 Qz2ff Qz7e Qz50 Qz1b90 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

(* The allocation prefix preserves the log packet even on an EVM exception.
   If a loss did occur, execution must have reached the sender getter. *)
Lemma creation_packet_sender (s d h t y:S) second r start kb root stack parent cont tail l:
readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
reached frame_dispatch_call d(creation_body second)h ->state_frame h=state_frame s ->
mapped h ->evaluate(creation_body second,h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
reserved_chain s bs tx msg fence first ((parent,cont)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
~log_packet_head y bs pl rows n bo arr tx log buf address msg fence first lo ->
readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call End Before After Nest X Chain Layout Old Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->
state_frame t=state_frame pre ->
readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back (ev & rec & _ & _ & Stack & _ & _ & _ & Ok & _).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold active_child in Act,Parent;rewrite Parent in Act;injection Act as <-.
destruct End as[(v & V & _)|(exn & z & u & _ & Ez & Err & Catch & Ey)];[congruence|].
assert(Mp:mapped pre)by(change(mapped(state_frame pre));rewrite <-Back;exact(mapped_preserved _ _ _ _ Call M)).
apply Lost.
exact(protected_log_step s pre parent bs pl rows n bo arr tx log buf address msg fence first lo
start y root stack cont tail l kb Before After Nest X Chain Layout Old
(caught_packet_tail s pre y z u parent bs pl rows n bo arr tx log buf address msg fence first lo exn
Before After Mp (eq_trans Ez Back) Err Catch Ey) Ok). }
assert(Result:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v & Eq & _)|(ex & z & q & Eq & _)];[left;now exists v|right;now exists ex]. }
destruct(creation_run h t second r M Result Call)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path & Entry & Site & Out)].
{ destruct Result as[(v & V)|(e & E)].
- subst r.
assert(Cut:prefix_target create_mark [] (creation_body second)=Some(creation_binding second))
by(destruct second;[exact create2_cut|exact create_cut]).
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u & last & Path & _).
destruct(before_mark_frame _ _ _ _ _ Path)as(z & Z & _).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl (Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path)as(z & E & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof Setup as(ev & rec & Fr & _ & _ & ((Ev & _ & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail0 & root0 & stack0 & _ & _ & hp & _ & _ & Room & Cap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Good)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame t=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Failed)|Run].
- exfalso;refine(Fail pre ex _ (eq_trans (Throw ex Failed)(eq_trans Back(eq_sym Eq))) Setup).
destruct Out as[(e & E0 & Run0 & _)|(v & w & Run0 & _)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold active_child in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Run). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.


End Loss.
End Qz2599.

Module Qz259a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235d Qz22b1 Qz23fb Qz23f9 Qz23f8 Qz21b6 Qz2450 Qz2453 Qz2451 Qz2430 Qz1a59 Qz21bd Qz1f41 Qzd62 Qzdb Qz2b9 Qz1 Qz436 Qz1bf Qzd57 Qz17 Qzdfe Qz60f Qz7e Qz50 Qz51 Qz5 Qz67b Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Theorem creation_loss_guard (y:S) input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
packet_loss_shape y ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
exists en ca z last o m,
readable_creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
creation_locals en z /\creation_keys en z /\has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
has_word z(strlit "contract_address")ca /\scalar_locals z(strlit "csnap"::resume_args) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\gas_cell z m 32=panSem.Word ca /\
reached frame_dispatch_call d create_guard z /\
Tables z /\Key z ca /\preserves_reservations en z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory en a) /\
state_frame t=state_frame last /\
(exists x,r=Some(Exception(strlit "EvmErr")x) /\state_frame t=state_frame z /\readable_launcher bs tx msg fence first t).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss Shape End.
destruct(readable_creation_dispatch_start s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & m & Init & Loc & Keys & Cm & Kind & Addr & Args & Ptr & Low & High &
Keep & Target & Reach & Tb & K & Preserve & Msg & Back & [Thrown|
(v & depth & w & ev & rec & sp & R & _ & _ & _ & _ & _ & _ &
open_en & opened & child & cr & entry & final & out &
(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Safe) & _)]).
- exists en,ca,z,last,o,m;repeat first [assumption|split].
- destruct End as[(val & _ & Same)|(ex & E)];[|congruence].
exfalso;exact(Safe(packet_loss_data y t (f_equal (@memory_globals _) Same) Shape)).
Qed.
End Entry.
End Qz259a.

Module Qz259b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz21c5 Qz232c Qz232b Qz235d Qz21c6 Qz223e Qzdff Qz1cad Qz1c39 Qz45f Qz17 Qzed6 Qz50 Qz5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Lemma packet_reject_frame (s t:S) ev:
state_frame t=state_frame s ->rejection_tail s t ev.
Proof.
intros E orig bs tx msg fence first rec a Fr Gap Cls Away W.
exact(conj(watch_frame orig s t _ _ _ _ _ _ _ _ E W)(refund_same s t E)).
Qed.

Lemma packet_reject_join (s t u:S) ev:
rejection_tail s t ev ->rejection_tail t u ev ->rejection_tail s u ev.
Proof.
intros A B orig bs tx msg fence first rec a Fr Gap Cls Away W.
destruct(A orig bs tx msg fence first rec a Fr Gap Cls Away W)as(Wt & Path).
destruct(B orig bs tx msg fence first rec a Fr Gap Cls Away Wt)as(Wu & Rest).
exact(conj Wu(refund_trans _ _ _ Path Rest)).
Qed.

Lemma packet_reject_stack (s t:S) ev stmt fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->rejection_tail s t ev.
Proof.
intros Check M Run Flow orig bs tx msg fence first rec a Fr Gap Cls Away W.
exact(conj(watch_stack stmt orig s t ev rec fuel r bs tx msg fence first a Check M Fr Gap Cls Run Flow W)
(refund_stack _ s t ev rec fuel _ Check M Fr (proj1(proj1(proj2 W))) Run Flow)).
Qed.

Lemma insufficient_packet (s t:S) ev r:
mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) ->rejection_tail s t ev \/creation_warming s t r.
Proof.
intros M Flow Run.
destruct(split_comparison _ _ _ M Flow Run)as[(u & last & Eq & Rej & Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s),
(f_equal (@memaddrs 64 _) Eq:memaddrs u=memaddrs s);exact M).
assert(Check:checked_effects(effect_function stack_effect 1)gc_rej1=true)by(vm_compute;reflexivity).
assert(Fl:launch_flow r)by(destruct Flow as[(v & ->)|(v & ->)];[exact I|reflexivity]).
exact(packet_reject_join s u t ev(packet_reject_frame _ _ _ Eq)
(packet_reject_join u last t ev(packet_reject_stack _ _ ev _ 1 _ Check Mu Rej Fl)
(packet_reject_frame _ _ _ Exit))).
Qed.

Lemma creation_packet_exit (u en mid t post last:S) ev r:
mapped en ->launch_flow r ->
creation_outcome u en mid t r ->state_frame mid=state_frame last ->
rejection_tail post last ev ->rejection_tail post t ev.
Proof.
intros M Flow [(ex & _ & Run & Exit)|(val & w & Run & Tail & Exit)] E A.
- exact(packet_reject_join post last t ev A(packet_reject_frame _ _ _ (eq_trans Exit E))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in *.
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Run M).
exact(packet_reject_join post last t ev A(packet_reject_join last v t ev(packet_reject_frame last v ev E)
(packet_reject_join v w t ev(packet_reject_stack _ _ ev _ 1 _ started_tail_checked Mv Tail Flow)
(packet_reject_frame _ _ _ Exit)))).
Qed.
End Qz259b.

Module Qz259c.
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
Import Qz2331 Qz2341 Qz2344 Qz2342 Qz232b Qz259b Qz2343 Qz225a Qz21c6 Qz223e Qzd62 Qzdb Qz1 Qze5 Qz1c32 Qzd57 Qz17 Qz2ff Qz7e Qz1a3 Qz5.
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





End Loss.
End Qz259c.

Module Qz259d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2a0 Qz21c4 Qz23f4 Qz259b Qz23ef Qz1d6f Qz21c6 Qz223e Qzdb Qz253 Qz4d Qz4c Qz2bf Qz7f Qz1c35 Qz17 Qz944 Qzed4 Qz47f Qz5 Qz1c3c Qz64.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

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


Lemma collision_packet_store (s t:S) ev:
evaluate(refund_slot 184 "create_gas",s)=(None,t) ->rejection_tail s t ev.
Proof.
intros Run orig bs tx msg fence first rec a Fr Gap Cls Away (R & X & Apart & Old).
pose proof(proj1(proj1 X))as Ev.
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

pose proof(collision_store s t ev rec Fr Gap X Run)as((Live & _) & _).
assert(Heap:operand_heap s t).
{ refine(conj Gl(conj D(conj B _)));intros q Low;apply Keep.
apply scratch_frame_slot_disjoint;[exact Fr|lia|lia]. }
refine(conj(conj(regions_operand orig s t _ _ _ _ _ Heap R)(conj Live (conj _ _)))(refund_memory s t Heap)).
- intros b c L8 L232;unfold gas_cell in L8,L232.
rewrite Keep in L8,L232 by(intro H;apply offset_equal in H;change(dimword 64)with 18446744073709551616 in *;lia).
exact(Apart b c L8 L232).
- rewrite Keep;[exact Old|apply(proj2(proj1 Cls));cbn;auto 8].
Qed.

Theorem collision_packet (s t:S) ev r:
mapped s ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_tail true,s)=(r,t) ->rejection_tail s t ev.
Proof.
intros M Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(refund_slot 184 "create_gas",s)=(None,u) /\
evaluate(refund_if_charged,u)=(None,v) /\evaluate(reject_push_tail,v)=(r,t)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(returning_sequence (refund_slot 184 "create_gas") _ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl Rest)as(w & B & C);exists u,w;auto.
- destruct(quiet_before_throw (refund_slot 184 "create_gas") _ s t ex(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw _ _ u t ex(proj1(mapped_preserved _ _ _ _ A M)) credit_safe Rest)as(w & B & C);exists u,w;auto. }
destruct Split as(u & v & A & B & C).
pose proof(mapped_preserved _ _ _ _ A M)as Mu.

refine(packet_reject_join s u t ev(collision_packet_store _ _ ev A)(packet_reject_join u v t ev _ _)).
- intros orig bs tx msg fence first rec a Fr Gap Cls Away W.
exact(watch_optional orig u bs tx msg fence first ev rec a Fr Gap Away u v Mu
(conj W(refund_same u u eq_refl)) B).
- refine(packet_reject_stack v t ev _ 2 _ reject_push_effect(mapped_preserved _ _ _ _ B Mu) C _).
destruct Flow as[(val & ->)|(ex & ->)];[exact I|reflexivity].
Qed.
End Qz259d.

Module Qz259e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2534 Qz21c5 Qz23a1 Qz232a Qz22b1 Qz259b Qz21b3 Qz225b Qz225a Qz232e Qz242d Qz2248 Qz21c6 Qz223e Qz234b Qz1f41 Qzd62 Qz3 Qz1 Qz1cad Qz2da Qz13ce Qz1b19 Qz436 Qz1bf Qze5 Qzd8a Qz1c32 Qzd57 Qz1192 Qz1bed Qz17 Qzdfe Qz13a3 Qzed4 Qz60f Qz7e Qz50 Qz1b90 Qz1a3 Qz1a51 Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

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



Theorem creation_post_watch input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached Qz1d.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
state_frame pre=state_frame en ->Live ev rec a pre ->clear_step en x ev ->
reached gc_body en(function_body guestFn_get_account)g ->
has_word g(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
forall q,copy_clear ev rec q ->(forall i,List.In i refund_frame_fields ->q<>(ev+n2w i)%w) ->
Qz2da.handler_outside ev rec q ->cellP s ev rec q(memory s q) ->
Live ev rec q post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post
(Watch & _) q Cls Away Hand Cell.
assert(Frame:clear_step pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold clear_step;rewrite(f_equal globals E:globals pre=globals en),(f_equal (@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal (@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(clear_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).

pose proof(Watch rec q Fr Gap Cls Hand Cell)as W.
destruct Frame as(G & Dom & Byte & Words).
assert(Wxq:copy_watch s x bs tx msg fence first ev rec q).
{ refine(proj1(watch_refund s pre bs tx msg fence first ev rec q Fr Gap Away pre x G Dom Byte _
(conj W(refund_same pre pre eq_refl)))).
intros b Free;apply Words;intros i I;apply Free;cbn[refund_frame_fields List.In]in *;tauto. }
destruct Lx as((_ & Rest) & X).
assert(Cx:Live ev rec q x)by exact(conj(conj Wxq Rest)X).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec q x g
Fr Gap Cls Before After eq_refl eq_refl eq_refl Cx)as Le.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
refine(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec q z post
Fr Gap Cls Before After eq_refl eq_refl eq_refl _).
destruct Mode as[Mode|Mode].
{ assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
exact(paid_getter input ctxt s0 k sys g z val lower s ev rec q kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Cls Layout Order Addr KeyArg Le Run). }
assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros loc B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec q kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Cls Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Run)as(_ & Lz & High).
exact Lz.
Qed.

Lemma creation_rejected_log start kb root stack ev rec tail l (post t y:S) (r:option(result 64)):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
(forall q,copy_clear ev rec q ->(forall i,List.In i refund_frame_fields ->q<>(ev+n2w i)%w) ->
handler_outside ev rec q ->cellP s ev rec q(memory s q) ->Live ev rec q post) ->
rejection_tail post t ev ->mapped t ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)) ->
log_packet_head y bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C Layout Old LivePost Reject M End.
refine(protected_log_step s s ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb
Before After N X C Layout Old _ _).
2:{ split;[|split;auto].
intros a q Fr Gap Cls Hand Cell;split;[intros owns R;exists owns;auto|exact Cell]. }
intros other q Fr Gap Cls Away Hand (_ & Cell).
pose proof(proj1(proj2(proj1(proj1 X))))as Cur.
pose proof(proj1(proj2(proj1(proj1 Cell))))as Cur'.
rewrite Cur in Cur';injection Cur' as <-.
destruct(LivePost q Cls Away Hand Cell)as((Watch & ((Rows & Cache) & _) & _) & _).
assert(Tail:packet_tail_ok s post ev bs pl rows n bo arr tx log buf address msg fence first lo y).
{ destruct End as[(v & _ & Y)|(ex & z & u & _ & Z & Err & Catch & Y)].
- intros cont a Fr0 Gap0 Cls0 Away0 _ W.
destruct(packet_reject_join post t y ev Reject(packet_reject_frame t y ev Y) s bs tx msg fence first cont a
Fr0 Gap0 Cls0 Away0 W)as((Regions & ((Et & _) & _) & _ & Eq) & Path).
refine(conj Regions(conj Eq(conj Et(conj _ _)))).
+ intro L;exact(refund_rows post y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path).
+ intros ws item key;exact(refund_cache post y ws item key bs pl rows n bo arr tx log builder msg fence first Path).
- exact(after_refund_packet s post t y ev bs pl rows n bo arr tx log buf address msg fence first lo Before After Reject
(caught_packet_tail s t y z u ev bs pl rows n bo arr tx log buf address msg fence first lo ex Before After M Z Err Catch Y)). }
destruct(Tail rec q Fr Gap Cls Away Hand Watch)as(Reg & Eq & Act & R & K).
exact(conj Reg(conj Eq(conj Act(conj(fun L H=>R L(Rows L H))(fun w i k H=>K w i k(Cache w i k H)))))).
Qed.

Definition creation_watched ev rec (post:S):Prop:=
forall q,copy_clear ev rec q ->(forall i,List.In i refund_frame_fields ->q<>(ev+n2w i)%w) ->
handler_outside ev rec q ->cellP s ev rec q(memory s q) ->Live ev rec q post.

Definition creation_refunds_safe (t:S):Prop:=
forall ev rec post,executing_stack_state s ev rec ->creation_watched ev rec post ->rejection_tail post t ev ->False.

Lemma creation_refunds_at start kb root stack parent cont tail l (t y:S) (r:option(result 64)):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
reserved_chain s bs tx msg fence first ((parent,cont)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
~log_packet_head y bs pl rows n bo arr tx log buf address msg fence first lo ->
mapped t ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)) ->
creation_refunds_safe t.
Proof.
intros Before After N X C Layout Old Bad M End ev rec post St Watch Refund.
pose proof(proj1 St)as(E & R & _).
pose proof(proj1(proj1 X))as(E0 & R0 & _).
unfold active_child in E,E0;rewrite E in E0;injection E0 as <-.
rewrite R in R0;injection R0 as <-.
exact(Bad(creation_rejected_log start kb root stack ev rec tail l post t y r Before After N X C Layout Old Watch Refund M End)).
Qed.
End Loss.
End Qz259e.

Module Qz259f.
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
Import Qz2342 Qz259e Qz225a Qz2435 Qz2430 Qz244e Qz242d Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz13ce Qz436 Qz46 Qze5 Qz1c32 Qzd57 Qz17 Qzdfe Qz60f Qz7e Qz50 Qzf0b Qz5 Qz1d Qz64.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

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




Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).


Local Abbreviation Watch:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).


Lemma creation_watch_high (post v:S) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->Watch ev rec post ->
Live ev rec (ev+n2w 112)%w v ->
(forall q,w2n rec<=w2n q ->memory v q=memory post q) ->Watch ev rec v.
Proof.
intros Fr Gap Old (((Reg & St & _) & Rest) & Data) Keep q Clear Away Hand Cell.
destruct(Old q Clear Away Hand Cell)as(((_ & _ & Apart & Eq) & _) & _).
refine(conj(conj (conj Reg(conj St(conj _ _))) Rest)Data).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold gas_cell in *.
+ rewrite <-Keep;[exact L8|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Keep;[exact L232|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))].
Qed.

Lemma creation_watch_gas (post v:S) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->Watch ev rec post ->
Live ev rec (ev+n2w 112)%w v ->
gas_step post v ev ->Watch ev rec v.
Proof.
intros Fr Gap Old (((Reg & St & _) & Rest) & Data) (_ & _ & _ & Keep) q Clear Away Hand Cell.
destruct(Old q Clear Away Hand Cell)as(((_ & _ & Apart & Eq) & _) & _).
refine(conj(conj (conj Reg(conj St(conj _ _))) Rest)Data).
- intros b c L8 L232;apply(Apart b c);unfold gas_cell in *;
rewrite <-Keep;try assumption;intros i I E;apply Qz64.offset_equal in E;
change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
- rewrite Keep;[exact Eq|intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto].
Qed.

Theorem creation_watched_nonce_read input ctxt s0 k sys lower kb ev rec (x t:S) rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=function_body guestFn_increment_nonce in
reached Qz1d.entry_call start main sys ->reached main sys nonce x ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
mapped x ->has_word x(strlit "addr")addr ->readable_key bs tx msg fence first x addr ->
Watch ev rec x ->Live ev rec a x ->(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(function_body guestFn_modify_state_commit)u /\has_word u(strlit "addr")addr /\
readable_key bs tx msg fence first u addr /\Watch ev rec u /\Live ev rec a u /\(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode Old L Own Run.
destruct(readable_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x t rv addr ca
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode L Own Run)
as(u & last & v & Reach & A & Key & Lu & Held & High & Commit & Exit).
exists u,last,v.
refine(conj Reach(conj A(conj Key(conj _ (conj Lu(conj Held(conj High(conj Commit Exit)))))))).
exact(creation_watch_high x u ev rec Fr Gap Old Lu High).
Qed.
End Loss.
End Qz259f.

Module Qz25a0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz464 Qz21c2 Qz2365 Qz21c5 Qz236b Qz225b Qz225a Qz232e Qz21c1 Qz2432 Qz243f Qz242d Qz2322 Qz234b Qz2257 Qz224f Qz1f41 Qzd62 Qz1ca3 Qzdb Qz3 Qz1 Qz1569 Qz436 Qz46 Qze5 Qz1cb3 Qz248 Qzd8a Qz473 Qz22 Qzd57 Qz1192 Qz1bed Qzf42 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1d6a Qz1d Qz1a2 Qz5f Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Section Slot.
Context (off:N)(Small:off<=232).
Theorem getter_slot input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev off=gas_cell en ev off.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(key_facts_of_lookup en bs tx target Read Mode)as(Kp & Kb).
destruct(account_region_frame input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T (proj1 Cell) RM Sponge target Kp Kb Addr)as(R & High).
split.
2:{ unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold gas_cell;apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem optional_slot input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev off=gas_cell en ev off.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(key_facts_of_lookup en bs tx target Read Mode)as(Kp & Kb).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(optional_high_ga input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia) ltac:(lia) U P Run T). }
split.
2:{ unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold gas_cell;apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem alive_slot input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev off=gas_cell en ev off.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(optional_slot input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl (or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live) B)as(Mid & Len).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ transitivity(gas_cell y ev off);[exact(f_equal (fun m=>m (ev+n2w off)%w)(f_equal fst Data))|exact Len]. }
intros i I;unfold gas_cell.
transitivity(memory y (rec+n2w i)%w);[exact(f_equal (fun m=>m (rec+n2w i)%w)(f_equal fst Data))|exact(Mid i I)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem paid_account_slot input ctxt s0 k sys h op ev rec a lower kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->active_child h ev ->state_frame h=state_frame s ->
guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->Live ev rec a x ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z /\record_words x z rec /\gas_cell z ev off=gas_cell x ev off.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- destruct(readable_argument bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At (Sender eq_refl) Here Enter
(located_readable_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al & _ & owns & R & Own)].
2:{ destruct(resident_account input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)) Le Run)as(_ & New & High).
split;[exact New|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:lookup_key en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(paid_getter input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(getter_slot input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Addr:has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(funds_alive_operand op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga (proj1 Cell) Root)
site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
split.
+ exact(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(alive_slot input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Slot.
End Qz25a0.

Module Qz25a1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz23a1 Qz2342 Qz232a Qz22b1 Qz2316 Qz225b Qz225a Qz232e Qz242d Qz234b Qz25a0 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qz436 Qz46 Qze5 Qzd57 Qz1192 Qzdfe Qzed4 Qz60f Qz7e Qz50 Qz1a3 Qz1a51 Qz5 Qz1d Qz64.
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

Theorem post_getter_room input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached Qz1d.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
state_frame pre=state_frame en ->Live ev rec a pre ->clear_step en x ev ->
reached gc_body en(function_body guestFn_get_account)g ->
has_word g(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
forall i,i=16 \/i=232 ->gas_cell post ev i=gas_cell pre ev i.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:clear_step pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold clear_step;rewrite(f_equal globals E:globals pre=globals en),(f_equal (@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal (@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(clear_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
intros i J;unfold gas_cell;transitivity(memory x (ev+n2w i)%w).
2:{ apply(proj2(proj2(proj2 Frame)));intros j Small Eq.
apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in Small;lia. }
change(gas_cell z ev i=gas_cell g ev i).
destruct Mode as[Mode|Mode].
{
assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
exact(proj2(getter_slot i ltac:(lia) input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run)). }
assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros j I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Run)as(_ & Lz & High).
apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma gas_room_positions (post v t:S) ev (rec:word 64):
frame_record ev ->w2n rec+104<=w2n ev ->
(forall q,w2n rec<=w2n q ->memory v q=memory post q) ->gas_step v t ev ->
(forall q,w2n rec<=w2n q<w2n ev ->memory t q=memory post q) /\(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->gas_cell t ev i=gas_cell post ev i).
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
+ intros j J Eq;apply Qz64.offset_equal in Eq;cbn in J;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

End Loss.
End Qz25a1.

Module Qz25a2.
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
Import Qz23ee Qz21c5 Qz2331 Qz2341 Qz2344 Qz2342 Qz232b Qz22b0 Qz259e Qz259b Qz259f Qz234c Qz2354 Qz234d Qz2343 Qz2316 Qz23ef Qz225a Qz232e Qz242d Qz21c6 Qz223e Qz2358 Qz1f41 Qz235b Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qz436 Qze5 Qz1c32 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d Qz64.
Import Qz25a1.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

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



Local Abbreviation Watched:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition watched_deploy_run (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post deploy_site v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
Watched ev rec v /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->gas_cell v ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_site,v)=(o,final) /\state_frame last=state_frame final.

Theorem watched_deploy post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Watched ev rec post ->
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\reached after_sender post after_alive v /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\rejection_tail v last ev) \/
watched_deploy_run post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Old (v & final & At & Key & L & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(gas_cut ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self (fun _ _=>eq_refl) F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(gas_positions post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Rec(conj Fields(conj At(conj High _))))).
refine(packet_reject_join v final last ev _ (packet_reject_frame _ _ _ Exit)).
intros orig b t m f i cont a Frame Space Cls Away Watch.
refine(watch_refund orig v b t m f i ev cont a Frame Space Away v final G D B _
(conj Watch(refund_same v v eq_refl))).
intros x Free;apply W;intros j J;apply Free;cbn[refund_frame_fields List.In]in *;tauto.
- right;exists u,stop.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(gas_room_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exact(creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo v u ev rec Fr Gap
(creation_watch_high s bs pl rows n bo arr tx log buf address msg fence first lo post v ev rec Fr Gap Old L High) Lu Move).
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
Definition watched_checked_run (post last:S) ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\has_word x(strlit "addr")ca /\
Live ev rec (ev+n2w 112)%w x /\
Watched ev rec x /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->gas_cell x ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
state_frame z=state_frame exit /\reached after_sender post gc_t2 z /\
has_word z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem watched_checks input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
watched_deploy_run post last ev rec ca o ->
watched_checked_run post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & Watch & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(deploy_account input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & Keep & Rest & Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(gas_room_positions w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj (creation_watch_high s bs pl rows n bo arr tx log buf address msg fence first lo w x ev rec Fr Gap Watch Lx Keep)(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition watched_collision_run (post last:S) ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\has_word z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec (ev+n2w 112)%w z /\
Watched ev rec z /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->gas_cell z ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem watched_collision input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
watched_checked_run post last ev rec ca o ->
watched_collision_run post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & Watch & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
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
destruct(gas_room_positions x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj (creation_watch_high s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec Fr Gap Watch Lz Keep)(conj _(conj _(conj (ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
Definition watched_readable_nonce_entry (post last:S) ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\
Watched ev rec en /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->gas_cell en ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem watched_nonce (x z last:S) ls rt val addr ev rec ca o:
code x=guest_table ->
Qz7e.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
watched_collision_run post last ev rec ca o ->
watched_readable_nonce_entry post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Watch & Rec & Fields & (owns & R & Own) & Run & End).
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
destruct(gas_room_positions p p en ev rec Fr Gap (fun _ _=>eq_refl) G)as(Re & Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj (creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo p en ev rec Fr Gap Watch Le G)(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
End Loss.
End Qz25a2.

Module Qz25a3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e4 Qz239f Qz232b Qz259e Qz25a2 Qz259f Qz2437 Qz23ef Qz225a Qz244e Qz244f Qz242d Qz1a59 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qze5 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d6a Qz1181 Qz1d.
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



(* Name the actual commit and its return so a later heap preservation proof
   can be applied to this same execution. *)
Definition watched_commit (post u after:S) ev rec addr:Prop:=
creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec u /\
reached after_sender post (function_body guestFn_modify_state_commit)u /\
has_word u(strlit "addr")addr /\readable_key bs tx msg fence first u addr /\
exists v t,evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) /\
state_frame after=state_frame t.

Definition watched_nonce_exit (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,
watched_commit post u after ev rec addr /\
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_watched_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
watched_readable_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
exists hit,watched_nonce_exit post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Watch & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(creation_watched_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key Watch L R Run)
as(u & t & v & At & A & KeyU & Wu & Lu & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After Layout
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split.
{ refine(conj Wu(conj (reached_trans _ _ _ _ _ _ Site At)(conj A(conj KeyU _)))).
exists v,t;exact(conj Edit E). }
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
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.


Lemma watched_exit_readable post last ev rec ca o hit:
watched_nonce_exit post last ev rec ca o hit ->
readable_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o hit.
Proof.
intros(u & after & stop & addr & _ & L & R & W & Run);exists u,after,stop,addr.
split;[exact L|split;[exact R|split;[intros i I;apply W;tauto|exact Run]]].
Qed.
End Loss.
End Qz25a3.

Module Qz25a4.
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
Import Qz2341 Qz234e Qz235c Qz232c Qz2344 Qz232b Qz2327 Qz2361 Qz2324 Qz2362 Qz2382 Qz235d Qz232a Qz2326 Qz2384 Qz2330 Qz2386 Qz2318 Qz225a Qz235f Qz2447 Qz244d Qz2435 Qz2430 Qz244f Qz242d Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz437 Qz13ce Qz16f4 Qz436 Qz1bf Qz46 Qz1c5 Qz2b2 Qze5 Qz1c2 Qzd8a Qz22 Qzd57 Qz1c94 Qz400 Qz1cab Qz191 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz843 Qzf83 Qz1a3 Qz5 Qz1d Qz162 Qz4b.
Import Qz223e Qz259b Qz259c Qz259d Qz2331 Qz23ef Qz45f.
Import Qz259e Qz25a2 Qz25a3.
Import Qz25a1.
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




Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).

Definition creation_sender_cases (h t:S) second r:Prop:=
exists pre u ls rt mid o ev rec x ls' z val last,
let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\state_frame pre=state_frame en /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body en /\creation_outcome u en mid t r /\
Ready s h pre second /\evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
active_child pre ev /\frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state pre ev rec /\
caller_path account_mark Qz2327.sender_site x gc_body en /\
reached gc_body en(function_body guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(function_body guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached gc_body en after_sender post /\evaluate(after_sender,post)=(o,last) /\state_frame mid=state_frame last /\
(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec post /\
((Live ev rec (ev+n2w 112)%w post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post /\creation_warming post last o /\
(forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->gas_cell post ev i=gas_cell pre ev i) /\gas_cell post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec (ev+n2w 112)%w prior /\heap_ptr_at prior ca /\aligned 3 ca /\
w2n ca+24<=w2n(heap_next ca(n2w 24)) /\w2n(heap_next ca(n2w 24))<=w2n heap_limit /\
has_word post(strlit "contract_address")ca /\clear_step en x ev /\
heap_ptr_at pre(heap_next ca(n2w 24)) /\warm_relative_key post(load_table(memory post)ev 168)ca /\
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o /\
((exists v,Live ev rec (ev+n2w 112)%w v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\reached after_sender post after_alive v /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\rejection_tail v t ev) \/
exists hit,watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o hit /\
(hit=true ->forall after stop,reached after_sender post (nonce_tail true)after ->
evaluate(nonce_tail true,after)=(o,stop) ->state_frame last=state_frame stop ->rejection_tail after t ev))))).

Theorem creation_sender_cases_at pc h t second r input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached frame_iteration s frame_dispatch_call (frame_call_state(before_selection s)pc) ->
reached frame_dispatch_call (frame_call_state(before_selection s)pc)(creation_body second)h ->
state_frame h=state_frame s -> Launch h ->launch_flow r ->
creation_refunds_safe s bs pl rows n bo arr tx log buf address msg fence first lo t ->
readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->
creation_sender_cases h t second r.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Site Via E Good Result SafeRefund.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Iter Site) Via)as Handler.
intros (pre & u & ls & rt & mid & o & Exec & Eq & Origin & Entry & At & Out & Setup & Body & Flow & Get).
pose proof Setup as(ev & rec & Fr & Gap & Stack & PreStack & Slot & _ & Quiet & _ & (Current & _) & _ & _ & LivePre & Early & Resume & Commit & _).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & (Key & pm & Ptr & MsgAt) & Read & Post & Tail & Exit).
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ pose proof(readable_same bs tx msg fence first h s (eq_sym E) Good)as Initial.
destruct(proj1 Initial ev (proj1(proj1 Stack)))as(pm0 & addr0 & P0 & A0 & K0 & _).
destruct Current as(pm1 & addr1 & P1 & _ & A1 & B1 & _).
unfold gas_cell in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite <-(f_equal memory Eq:memory pre=memory(set_locals ls(dec_clock u)))in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
rewrite P0 in P1;injection P1 as <-.
rewrite A0 in A1;injection A1 as <-.
rewrite B1 in MsgAt;now injection MsgAt as <-. }
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
pose proof(post_getter_room s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as Slots.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L & Record & Fields & Zero & Preserve & Transfer).
assert(AllSlots:forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->
gas_cell (set_var(strlit "sender")val(set_locals(locals x)z)) ev i=gas_cell pre ev i).
{ intros i [old|[logslot|roomslot]];[apply Fields;tauto|apply Fields;tauto|apply Slots;assumption]. }
assert(Rpre:forall i,i<=96 ->gas_cell (set_var(strlit "sender")val(set_locals(locals x)z)) rec i=gas_cell pre rec i).
{ intros i I;apply Record;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre (fun i I=>Fields i (or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
pose proof(creation_post_watch s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read Quiet)as WatchPost.
split;[exact WatchPost|].
destruct(insufficient_packet _ _ ev o Mp Flow Tail)as[Reject|Warm].
{ exfalso;exact(SafeRefund ev rec _ Stack WatchPost (creation_packet_exit u _ mid t _ last ev r Me Result Out Exit Reject)). }
assert(Cap:gas_cell x ev 216=panSem.Word(n2w 0)).
{ refine(creation_sender_zero _ _ _ (proj1 Me) _ _ Caller).
- unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals (set_locals ls(dec_clock u)));exact Act.
- unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals (set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj (conj L(conj Record(conj Go(conj Warm(conj AllSlots(eq_trans Zero Cap)))))) _).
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
split;[exact Alive|].
destruct(watched_deploy s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Before After Flow WatchPost Alive)as[(v & Lv & RecV & FieldsV & PathV & HiV & Reject)|Done].
{ left;exists v;exact(conj Lv(conj RecV(conj FieldsV(conj PathV(conj HiV
(creation_packet_exit u _ mid t v last ev r Me Result Out Exit Reject)))))). }
right.
enough(exists hit,watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo
(set_var(strlit "sender")val(set_locals(locals x)z)) last ev rec ca o hit)as(hit & Nonce).
{ exists hit;split;[exact Nonce|intros ->].
intros after stop Reach Eval Stop.
exact(creation_packet_exit u _ mid t after last ev r Me Result Out Exit
(packet_reject_join after stop last ev(collision_packet after stop ev o(path_mapped _ _ _ _ Mp Reach) Flow Eval)
(packet_reject_frame _ _ _ Stop))). }
refine(reach_watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o
D Sys (reached_trans _ _ _ _ _ _ Iter Site)
(reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At Post))
U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(watched_nonce s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Gap Before After Flow _).
refine(watched_collision s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Before After
Layout Mp Fr Gap Stack Align _).
exact(watched_checks s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow Done).
Qed.
End Loss.
End Qz25a4.

Module Qz25a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz235d Qz22b1 Qz23fb Qz23f9 Qz2599 Qz259a Qz23f8 Qz21b6 Qz21b3 Qz2450 Qz2447 Qz2451 Qz2435 Qz2430 Qz1a59 Qz1f41 Qzd62 Qzdb Qz2b9 Qz3 Qz1 Qz1caf Qz1b19 Qz436 Qz1bf Qz1c5 Qz473 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz10 Qz7e Qz50 Qz1b90 Qz1919 Qz5 Qz67b Qz1181 Qz1d Qzc.
Import Qz25a4 Qz1c2 Qz259e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).


Definition creation_log_branch (s d y:S) op:Prop:=
exists second h t r,op=(if second:bool then 245 else 240) /\
reached frame_dispatch_call d(creation_body second)h /\state_frame h=state_frame s /\
evaluate(creation_body second,h)=(r,t) /\
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)) /\
readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r /\
creation_sender_cases s bs pl rows n bo arr tx log buf address msg fence first lo h t second r /\
(readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o m,
readable_creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
creation_locals en z /\creation_keys en z /\has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
has_word z(strlit "contract_address")ca /\scalar_locals z(strlit "csnap"::resume_args) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\gas_cell z m 32=panSem.Word ca /\
reached frame_dispatch_call d create_guard z /\
indexed_transfer_tables z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\created_key z bs tx msg fence first ca /\preserves_reservations en z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory en a) /\
state_frame t=state_frame last /\
(exists x,r=Some(Exception(strlit "EvmErr")x) /\state_frame t=state_frame z /\readable_launcher bs tx msg fence first t)).

Lemma creation_log_dispatch (s d u y:S) (b:word 8) pc sys input ctxt s0 k lower kb root stack parent cont tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys frame_iteration s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
d=frame_call_state(before_selection s)pc ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
storage_key_order bs tx ->readable_launcher bs tx msg fence first s ->mapped d ->(w2n b=240 \/w2n b=245) ->
eval d frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,d)=(None,u) ->state_frame y=state_frame u ->
readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
reserved_chain s bs tx msg fence first ((parent,cont)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
~log_packet_head y bs pl rows n bo arr tx log buf address msg fence first lo ->
packet_loss_shape y ->creation_log_branch s d y (w2n b).
Proof.
intros D start Site Sys Iter TimeSys Disp U P Time Floor SK Fresh M Kind Fetch Call End Prepare Local Frame Before After Nest X Chain Layout Old Lost Shape.
set(op:=w2n b)in *.
assert(Use:forall h t r,reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame d ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)) ->creation_log_branch s d y op).
{ intros h t r Via Eq Run Out.
assert(Which:exists second,op=(if second:bool then 245 else 240) /\function_body(opcode_decl op)=creation_body second).
{ destruct Kind as[->| ->];[exists false|exists true];split;reflexivity. }
destruct Which as(second & Num & Body);rewrite Body in Via,Run.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof(creation_packet_sender bs pl rows n bo arr tx log buf address msg fence first lo s d h t y second r start kb root stack parent cont tail l
Prepare Local Frame Via (eq_trans Eq Frame) Mh Run Out Before After Nest X Chain Layout Old Lost)as Sender.
exists second,h,t,r;refine(conj Num(conj Via(conj(eq_trans Eq Frame)(conj Run(conj Out(conj Sender(conj _ _))))))).
- assert(Fl:Qz45f.launch_flow r)by(destruct Out as[(val & -> & _)|(ex & w & q & -> & _)];[exact I|reflexivity]).
subst d;exact(creation_sender_cases_at s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb
D Sys Iter U P TimeSys Floor SK Before After Layout Local Via (eq_trans Eq Frame)
(readable_same bs tx msg fence first s h (eq_trans Eq Frame) Fresh) Fl
(creation_refunds_at s bs pl rows n bo arr tx log buf address msg fence first lo start kb root stack parent cont tail l
t y r Before After Nest X Chain Layout Old Lost (mapped_preserved _ _ _ _ Run Mh) Out) Sender).
- intro Loss;refine(creation_loss_guard s bs pl rows n bo arr tx log buf address msg fence first lo y input ctxt s0 k d kb h t second r lower
D Site Via U P Time Floor Frame Layout SK Before After Mh Loss Shape _).
destruct Out as[V|(ex & z & w & E & _)];[now left|right;now exists ex]. }
destruct(source_work_total statement_steps frame_dispatch_call d)as(j & W).
pose proof(reached_dispatch_entry _ d d u(n2w op)(proj1 M)(reached_root _ _) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry d(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(dispatch_entry d(n2w op))=guest_table)by exact(proj1 M).
destruct(frame_call_execution d u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- destruct(create_handler_return _ d _ z op rv Kind Cen Hop DL Run)as(h & t & v & At & En & Hr & Fin).
refine(Use h t _ At En Hr _);left;exists v;split;[reflexivity|now rewrite End].
- destruct(create_handler_exception _ d _ z op exn Kind Cen Hop DL Run)as(h & t & At & En & Hr & Fin).
refine(Use h t _ At En Hr _);right;exists exn,(set_var(strlit "err")exn(set_locals(locals d)z)),u.
exact(conj eq_refl(conj Fin(conj eq_refl(conj Handler End)))).
Qed.
End Loss.
End Qz25a5.

Module Qz25a6.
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
Import Qz2341 Qz232c Qz232b Qz2327 Qz2324 Qz235d Qz232a Qz2326 Qz25a4 Qz259f Qz25a3 Qz259e Qz23ef Qz225a Qz235f Qz2450 Qz2435 Qz2430 Qz244f Qz223e Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qz46 Qze5 Qzd8a Qz1cab Qz191 Qz7e Qz50 Qz843 Qzf83 Qz5 Qz162 Qz4b.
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




Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).


Local Abbreviation Watch:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition creation_collision_case (h t:S) second r:Prop:=
exists pre u ls rt mid o ev rec x ls' z val last,
let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\state_frame pre=state_frame en /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body en /\creation_outcome u en mid t r /\
Ready s h pre second /\evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
active_child pre ev /\frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state pre ev rec /\
caller_path account_mark Qz2327.sender_site x gc_body en /\
reached gc_body en(function_body guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(function_body guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached gc_body en after_sender post /\evaluate(after_sender,post)=(o,last) /\state_frame mid=state_frame last /\
(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec post /\
((Live ev rec (ev+n2w 112)%w post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post /\creation_warming post last o /\
(forall i,(i=168 \/i=176) \/i=88 ->gas_cell post ev i=gas_cell pre ev i) /\gas_cell post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec (ev+n2w 112)%w prior /\heap_ptr_at prior ca /\aligned 3 ca /\
w2n ca+24<=w2n(heap_next ca(n2w 24)) /\w2n(heap_next ca(n2w 24))<=w2n heap_limit /\
has_word post(strlit "contract_address")ca /\clear_step en x ev /\
heap_ptr_at pre(heap_next ca(n2w 24)) /\warm_relative_key post(load_table(memory post)ev 168)ca /\
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o /\
watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true /\
(forall after stop,reached after_sender post (nonce_tail true)after ->
evaluate(nonce_tail true,after)=(o,stop) ->state_frame last=state_frame stop ->rejection_tail after t ev)))).



End Loss.
End Qz25a6.

Module Qz25a7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1ef2 Qz1cc4 Qz232b Qz2573 Qz25a3 Qz1f40 Qz225a Qz1d6e Qz1f1f Qz1f42 Qz2157 Qzd62 Qz3 Qz1a85 Qz1bf Qz22 Qz1baa Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz115a Qz1a3 Qzd6c Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1175 Qz1173 Qz889.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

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




Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L (x:S)=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb (x:S)=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).

(* The only remaining writer is the optional storage clear between
   the two account journal writes. Record the reached call and result. *)
Definition creation_clear_loss (en:S) L ws item kb:Prop:=
exists u v value,reached commit en clear_storage u /\
indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\
Rows L u /\Cache ws item kb u /\evaluate(clear_storage,u)=(Some(panSem.Return value),v) /\
~(Rows L v /\Cache ws item kb v).

Theorem watched_commit_layout input ctxt s0 k d post u after ev rec addr L ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Rows L s ->Cache ws item kb s ->cache_placed s ws bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
watched_commit s bs pl rows n bo arr tx log buf address msg fence first lo post u after ev rec addr ->
Live ev rec (ev+n2w 112)%w u ->
(Rows L after /\Cache ws item kb after) \/creation_clear_loss u L ws item kb.
Proof.
intros D start Site Body Order Before After Seed Prefix Placed Gap
(_ & At & Arg & Read & v & t & Run & E)
((_ & ((Keep & CacheKeep) & _) & ((Ix & _) & Fields & Links) & _) & _).
destruct(classic(creation_clear_loss u L ws item kb))as[Lost|Safe];[now right|left].
pose proof(reached_trans _ _ _ _ _ _ Body At)as Path.
pose proof(reached_trans _ _ _ _ _ _ Site Path)as Visit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(cache_slot_below_block s ws bs item(proj1 Prefix)Placed)as(Base & Span).
pose proof(Keep L Seed)as Ru.
pose proof(CacheKeep ws item kb Prefix)as Cu.
destruct(row_transfer_tables u bs pl rows n bo arr tx log buf address msg fence first lo L Ru Ix Fields Links)
as((RM & Index & Floor & All) & J).
pose proof Ru as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Clear:forall x y value,reached commit u clear_storage x ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
read_indexes x bs tx ->transaction_fields_after_record x tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field x tx spec) ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Rows L x ->Cache ws item kb x ->evaluate(clear_storage,x)=(Some(panSem.Return value),y) ->
Rows L y /\Cache ws item kb y).
{ intros x y value A R I F LinksX Sk Rx Cx Eval.
apply NNPP;intros Bad;apply Safe;exists x,y,value.
exact(conj A(conj(conj R(conj I(conj F LinksX)))(conj Sk(conj Rx(conj Cx(conj Eval Bad)))))). }
destruct(commit_journal_layout start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first v addr
M0 Visit ltac:(lia) Base Span Gap Ru Cu Clear (path_mapped _ _ _ _ M0 Visit) RM Index Floor All Order K Before After J Cap Arg Read Run)as(Rt & Ct).
split.
- exact(rows_frame_step t after bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After E Rt).
- exact(cache_frame_eq t after ws item kb bs pl rows n bo arr tx log builder msg fence first E Ct).
Qed.
End Loss.
End Qz25a7.

Module Qz25a8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cc4 Qz2534 Qz232b Qz25a3 Qz259b Qz2564 Qz25a7 Qz1f40 Qz21b3 Qz23ef Qz225a Qz21c6 Qz223e Qz1f1f Qz1f41 Qzd62 Qzdb Qz1b19 Qz1a85 Qz1bf Qz46 Qzd57 Qz17 Qzdfe Qz13a3 Qz7e Qz50 Qz1b90 Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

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




Definition collision_clear (post:S) ev rec kb:Prop:=
exists u after addr ws item L,
watched_commit s bs pl rows n bo arr tx log buf address msg fence first lo post u after ev rec addr /\
Live ev rec (ev+n2w 112)%w u /\
cache_placed s ws bs /\storage_cache_gap bs pl bo tx log msg fence L item /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
creation_clear_loss bs pl rows n bo arr tx log buf address msg fence first lo u L ws item kb.

Theorem collision_refund_loss input ctxt s0 k d kb root stack ev rec tail l (post last t y:S) ca o (r:option(result 64)):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true ->
(forall after stop,reached after_sender post (nonce_tail true)after ->
evaluate(nonce_tail true,after)=(o,stop) ->state_frame last=state_frame stop ->rejection_tail after t ev) ->
mapped t ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)) ->
~log_packet_head y bs pl rows n bo arr tx log buf address msg fence first lo ->
collision_clear post ev rec kb.
Proof.
intros D start Site Body Order Before After N X C Layout Old
(en & post' & stop & addr & Witness & Lu & _ & _ & _ & _ & St & Keep & (Pass & _) & _ & _ & _ & Next & Run & Finish)
Refund M End Bad.
pose proof(Refund post' stop Next Run Finish)as Reject.
apply NNPP;intro Safe;apply Bad.
refine(common_packet_step s post' ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb
Before After N X C Layout Old _ _ _).
{ destruct End as[(v & _ & Y)|(ex & z & u & _ & Z & Err & Catch & Y)].
- intros cont a Fr0 Gap0 Cls0 Away0 _ W.
destruct(packet_reject_join post' t y ev Reject(packet_reject_frame t y ev Y) s bs tx msg fence first cont a
Fr0 Gap0 Cls0 Away0 W)as((Regions & ((Et & _) & _) & _ & Eq) & Path).
refine(conj Regions(conj Eq(conj Et(conj _ _)))).
+ intro L;exact(refund_rows post' y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path).
+ intros ws item key;exact(refund_cache post' y ws item key bs pl rows n bo arr tx log builder msg fence first Path).
- exact(after_refund_packet s post' t y ev bs pl rows n bo arr tx log buf address msg fence first lo Before After Reject
(caught_packet_tail s t y z u ev bs pl rows n bo arr tx log buf address msg fence first lo ex Before After M Z Err Catch Y)). }
{ intros q Clear Away Hand Cell.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg & _ & Apart & Eq) & _) & _).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more & T & Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold gas_cell in *.
+ rewrite <-Keep;[exact L8|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Keep;[exact L232|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
intros ws item L Placed Gap Seed Prefix.
destruct(watched_commit_layout s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d post en post' ev rec addr L ws item kb
D Site Body Order Before After Seed Prefix Placed Gap Witness Lu)as[Good|Loss];[exact Good|].
exfalso;apply Safe;exists en,post',addr,ws,item,L.
exact(conj Witness(conj Lu(conj Placed(conj Gap(conj Seed(conj Prefix Loss)))))).
Qed.
End Loss.
End Qz25a8.

Module Qz25a9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1ef1 Qz1cc4 Qz25a7 Qz1d6e Qzd62 Qzdb Qz3 Qz1ead Qz1a85 Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz50 Qz51 Qz5 Qz1181 Qz9ec Qz1eb3 Qz6b7 Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L (x:S)=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb (x:S)=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation jdel:=(function_body guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).

Lemma clear_loss_cut en L ws item kb:
mapped en ->storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_clear_loss bs pl rows n bo arr tx log buf address msg fence first lo en L ws item kb ->
exists u caller z last value,
reached commit en clear_storage u /\Tables u /\
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\
Rows L u /\Cache ws item kb u /\
reached clear_storage u storage_clear_delete_call caller /\
reached clear_storage u jdel z /\state_frame z=state_frame caller /\
Tables z /\gas_cell z tx 32=gas_cell u tx 32 /\
evaluate(jdel,z)=(Some(panSem.Return value),last) /\
(~(Rows L caller /\Cache ws item kb caller) \/
(Rows L z /\Cache ws item kb z /\~(Rows L last /\Cache ws item kb last))).
Proof.
intros M Order Before After (u & t & ret & Site & Init & Key & Ru & Cu & Run & Bad).
pose proof(path_mapped _ _ _ _ M Site)as Map.
set(P:=fun x:S=>Rows L x /\Cache ws item kb x).
assert(Same:forall x y:S,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros a b Data Dom Byte (Ra & Ca).
assert(G:globals b=globals a)by exact(f_equal snd Data).
assert(E:memory b=memory a)by exact(f_equal fst Data).
split.
- pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step a b hp hp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Ra _ _ Before After).
+ constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
+ intros;now rewrite G.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first a b _ _ Dom Byte _ Ca).
all:intros;first[now rewrite G|now rewrite E]. }
destruct(returning_storage_clear_cut u t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(False_rect _ (Bad(Same u t Early Domain Byte(conj Ru Cu)))).
- exists u,caller,z,last,value.
refine(conj Site(conj Init(conj Key(conj Ru(conj Cu(conj At(conj Seen(conj Entry _)))))))).
destruct Init as(Ready & Reads & Floor & Links).
destruct(indexed_storage_clear_reached_call_with_message u caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(R & Indexes & Ordered & Linked & Whole & Scratch & Message).
split.
+ exact(indexed_transfer_tables_same_data caller z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked)))).
+ split.
* change(gas_cell(state_frame z)tx 32=gas_cell u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)).
* split;[exact Eval|].
destruct(classic(P caller))as[Good|Lost];[right|now left].
destruct(Same caller z (f_equal (@memory_globals _) Entry)(f_equal memaddrs Entry)(f_equal be Entry)Good)as(Rz & Cz).
split;[exact Rz|split;[exact Cz|]].
intros Finish;exact(Bad(Same last t(f_equal (@memory_globals _) Exit)(f_equal memaddrs Exit)(f_equal be Exit)Finish)).
Qed.
End Loss.
End Qz25a9.

Module Qz25aa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cc4 Qz25a9 Qz2574 Qz2575 Qz25a7 Qz1f1f Qzd62 Qz3 Qz17a7 Qz2527 Qz1a85 Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz1eb3 Qz6b7 Qz6b0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L (x:S)=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb (x:S)=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation jdel:=(function_body guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).


Theorem clear_scan_loss start en L ws item kb:
mapped start ->reached Qz1d.entry_call start commit en ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_clear_loss bs pl rows n bo arr tx log buf address msg fence first lo en L ws item kb ->
exists u caller,
reached commit en clear_storage u /\Tables u /\
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\
Rows L u /\Cache ws item kb u /\
reached clear_storage u storage_clear_delete_call caller /\
~(Rows L caller /\Cache ws item kb caller).
Proof.
intros M Vis Base Span Gap Order Before After Loss.
destruct(clear_loss_cut bs pl rows n bo arr tx log buf address msg fence first lo en L ws item kb
(path_mapped _ _ _ _ M Vis) Order Before After Loss)
as(u & caller & z & last & value & Site & Init & Key & Ru & Cu & At & Seen & Entry & Tz & Eq & Eval & [Bad|(Rz & Cz & Bad)]).
- exists u,caller;exact(conj Site(conj Init(conj Key(conj Ru(conj Cu(conj At Bad)))))).
- exfalso;apply Bad.
pose proof(reached_trans _ _ _ _ _ _ Vis Site)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_delete_operands u z tx (proj1(path_mapped _ _ _ _ M Visit)) Seen Ts)
as(tab & addr & _ & Slot & T & K).
rewrite <-Eq in Slot.
pose proof Rz as(prior & (rn & State) & _).
pose proof State as(_ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Field) & _) & _) & _).
rewrite Slot in Field;injection Field as A.
assert(tab=address)by congruence;rewrite H in T,Slot.
assert(High:w2n tx+72<=w2n address).
{ exact(proj1(proj2(proj2 Tz))(Build_record_table 32 20 24 8)address ltac:(do 3 right;now left)Slot). }
destruct(directory_delete_facts z addr bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(path_mapped _ _ _ _ M Path) Before After High T K (ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))
as(_ & _ & _ & Updates).
pose proof(jdel_directory_rows Qz1d.entry_call start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
M ltac:(lia) ltac:(lia) Before After Path Eval T K Rz Updates)as Last.
split;[exact Last|].
pose proof Last as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
exact(directory_delete_cache start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb
M Before ltac:(lia) After T K Rz Base Span Cz Gap RM Path Eval).
Qed.
End Loss.
End Qz25aa.

Module Qz25ab.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz232b Qz25a8 Qz25aa Qz2576 Qz2577 Qz2157 Qzd62 Qz1bf Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz1a3 Qz5 Qz1d Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Theorem collision_impossible (s start d post:S) ev rec kb:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
collision_clear s bs pl rows n bo arr tx log buf address msg fence first lo post ev rec kb ->False.
Proof.
intros M Site Path Order High After
(en & after & addr & ws & item & L & (_ & Visit & _) & _ & Placed & Gap & _ & Prefix & Loss).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Visit))as At.
destruct(cache_slot_below_block s ws bs item(proj1 Prefix)Placed)as(Base & Span).
destruct(clear_scan_loss bs pl rows n bo arr tx log buf address msg fence first lo start en L ws item kb
M At Base Span Gap Order ltac:(pose proof(proj1 Order);lia) After Loss)
as(u & caller & Clear & Tables & Key & Ru & Cu & Call & Bad).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Clear))as Mu.
apply Bad.
refine(scan_prefix_layout u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Mu Tables Order Key High After Ru Cu Call _).
intros z t ret tab Entered Tz Field T K V Rz Cz Run.
exact(scan_mark_layout z t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab ret
(path_mapped _ _ _ _ Mu Entered) Order After Tz Field T K V Rz Cz Run).
Qed.
End Loss.
End Qz25ab.

Module Qz25ac.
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
Import Qz993 Qzd6b Qz2a0 Qz1eef Qz1cba Qz1ef2 Qz1cc4 Qz22b1 Qz2576 Qz1a80 Qz1a87 Qz1a59 Qz1d6e Qz1a5b Qzdb Qz3 Qz2f5 Qz1 Qz1713 Qz16f4 Qz1a85 Qzd57 Qz17 Qz50 Qz51 Qz1a52 Qz5 Qz67b Qz1181 Qz9fd Qzf76 Qz9ae Qz6b0 Qz162 Qzd66 Qz889 Qz8c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Lemma created_cache {F}(s t:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first spec dst key value ret hp stop:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word dst ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop<=w2n heap_limit ->
resident_tx_key s dst key ->mapped s ->has_word s(strlit "t")dst ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field H Ptr (Grow & Cap) Sup M T K V Run.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(resident_tx_tables s t bs tx msg fence first spec dst key value ret O
BsR TxR MsgR M Tables Member Sup Field T K V Run)as(Post & Keep & _).
destruct P as((h & Old & _ & _ & Low & C) & A & Gap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold heap_ptr_at in Old,H;rewrite H in Old;injection Old as <-.
destruct Post as(h' & _ & _ & _ & Hp & Align & _).
unfold heap_ptr_at in Hp,Ptr;rewrite Ptr in Hp;injection Hp as <-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ D B _).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (function_body guestFn_htab_set,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
Theorem created_set_layout {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws row kb tab ret buf:
let Rows:=fun st=>floored_rows st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>cache_prefix st ws row kb bs pl rows n bo arr tx log builder msg fence first in
mapped s ->created_key s bs tx msg fence first buf ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s tx 56=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")buf ->
has_word s(strlit "value")(n2w 1) ->Rows s ->Cache s ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Rows t /\Cache t.
Proof.
intros RowsP Cache M Order After (Ready & Index & Floor & Links) Field T K V Rows Prefix Run.
set(spec:=Build_record_table 56 20 24 8).
assert(Member:List.In spec tx_rows)by(do 6 right;now left).
destruct(Links spec Member)as(hp & item & H & Slot & Row).
change(gas_cell s tx 56=Word(table_address item))in Slot.
rewrite Slot in Field;injection Field as <-.
pose proof Ready as(h & _ & _ & _ & Ptr & Al & Limit & _).
pose proof(heap_fold s hp h H Ptr)as E;subst h.
assert(Query:resident_tx_key s(table_address item)buf).
{ exists hp,item;refine(conj H(conj eq_refl(conj Row _))).
exact(created_key_row s bs tx msg fence first buf spec hp item Order Member eq_refl Slot H (proj1 Row)). }
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(_ & stop & Stop & _ & Span).
pose proof(proj1 Span)as Grow.
split.
2:{ exact(created_cache s t ws row kb bs pl rows n bo arr tx log builder msg fence first spec _ buf (n2w 1) ret hp stop
Prefix Member Slot H Stop Span Query M T K V Run). }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(resident_tx_tables s t bs tx msg fence first spec _ buf (n2w 1) ret O
BsR TxR MsgR M Tables Member Query Slot T K V Run)as(Own & Keep & _).
pose proof(scan_mutable s t bs tx msg fence first O hp spec buf _ ret Tables Member M T Slot K V Run
(or_intror(or_intror(or_intror(or_introl eq_refl)))) H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Stop Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
clear Al.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Stop Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+ exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
+ intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(scan_journal_globals s t _ (proj1 M) Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.


Theorem mark_created_layout {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb addr ret:
let Rows:=fun st=>floored_rows st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>cache_prefix st ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->created_key s bs tx msg fence first addr ->
Rows s ->Cache s ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
Rows t /\Cache t.
Proof.
intros R C Map Before After Ready Addr Safe Rs Cs Run.
rewrite created_mark_shape in Run.
destruct(returning_sequence created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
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
destruct(created_set_layout en fin bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
(table_address row)value addr Me
(created_key_keep s en bs tx msg fence first addr (preserve_reservations_frame s en _ _ _ _ _ Entry) Safe)
After LiveE Ce T K V
(rows_frame_step s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Entry Rs)
(cache_frame_eq s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Cs) Body)as(Rf & Cf).
split.
- exact(rows_frame_step fin (empty_locals mid) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Rf).
- exact(cache_frame_eq fin (empty_locals mid) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Cf).
Qed.
End Qz25ac.

Module Qz25ad.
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
Import Qz2f9 Qz1ef2 Qz1cc4 Qz22b1 Qz2579 Qz2346 Qz1a59 Qz2336 Qz233e Qz1d6e Qzd62 Qz3 Qz1 Qz437 Qz436 Qz1a85 Qz22 Qzd57 Qz17 Qz195 Qz2ff Qz60f Qzeb5 Qz7e Qz9ff Qz12f9 Qz115a Qzc2c Qz1a3 Qz5 Qzae9 Qz1d.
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

Theorem creation_account_layout input ctxt s0 k sys en z ret lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Rows:=fun x=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->has_word en(strlit "addr")target ->
read_indexes en bs tx ->created_key en bs tx msg fence first target ->
Rows en ->Cache en ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->
Rows z /\Cache z.
Proof.
intros D start main builder Rows Cache Sys Visit U P Time Sponge Before After Work Addr Index Key Ren Cen Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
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
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qz195.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).
destruct(created_key_reads e bs tx msg fence first target (created_key_keep en e _ _ _ _ _ _ (preserve_reservations_frame en e _ _ _ _ _ eq_refl)Key) (read_indexes_data en e bs tx Index eq_refl eq_refl eq_refl eq_refl))as(Tk & Bk).
pose proof(reached_return_time _ _ _ _ ReadSite)as Bound;change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
pose proof(resident_rows input ctxt s0 k e y result lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
D (reached_trans _ _ _ _ _ _ Sys ReadSite) U P Get0 (N.le_trans _ _ _ Time Bound) Sponge Before After target Tk Bk K
(rows_frame_step en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Ren))as Ry.
pose proof(resident_paid_cache input ctxt s0 k sys e y result lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys ReadSite U P Get0 (N.le_trans _ _ _ Time Bound) Work Sponge target Tk Bk K
(cache_frame_eq en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cen))as Cy.
pose proof Ry as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _) & _) & _).
destruct(empty_fresh start sys y (set_var(strlit "a")result(set_locals(locals en)y)) last z main hp ret
M0 (Qz437.declaration_base _ _ _ D) Sys Post Ptr Align Lim ltac:(lia) eq_refl Tail Frame HighK)as(stop & Out).
exact(fresh_layout y z hp stop bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Out Sponge (proj1 Work) Before After Ry Cy).
Qed.
End Qz25ad.

Module Qz25ae.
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
Import Qz1ef2 Qz1cc4 Qz22b1 Qz2401 Qz25ad Qz2578 Qz2579 Qz23f2 Qz2222 Qz1a59 Qz1d6e Qz1f1f Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qz1bf Qz22 Qz1176 Qz1baa Qzd57 Qz17 Qz946 Qzdfe Qz60f Qz7e Qz9ff Qz12f9 Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).

Theorem creation_nonce_layout input ctxt initial k sys d (s t:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->
Rows t /\Cache t.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Site.
pose proof(reached_return_time _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\preserves_reservations s z bs tx msg fence first /\Rows z /\Cache z).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(preserve_reservations_frame s g bs tx msg fence first E)as Pass.
pose proof(created_key_keep s g _ _ _ _ _ _ Pass Key)as K.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P Tg Arg K Floor Get ltac:(lia))as(New & Keep & Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(creation_account_layout input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Sub At) U P Clock Floor Before After Work Arg (proj1(proj2 Tg)) K
(rows_frame_step s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
(cache_frame_eq s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs) Get). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own & Rz & Cz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:preserves_reservations s u bs tx msg fence first)by
(intros X H;exact(proj1(relocation_heap z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Fresh Floor (proj1 Work) Before After Rz Cz)as(Ru & Cu).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(initialized_dispatch_storage_key input ctxt initial k d _ u D Sd (reached_trans _ _ _ _ _ _ Path At))as(base & BG & K).
pose proof(proj1 New)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
rewrite B in BG;injection BG as <-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
destruct(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo boot u last v ca L ws item kb
M0 (reached_trans _ _ _ _ _ _ Site At) Base Span Gap Order High After New K Ru Cu A
(or_intror(created_key_keep s u _ _ _ _ _ _ Pass Key)) Body)as(Rt & Ct).
split.
- exact(rows_frame_step last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rt).
- exact(cache_frame_eq last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ct).
Qed.
End Qz25ae.

Module Qz25af.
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
Import Qz1ef2 Qz1cc4 Qz22b1 Qz2578 Qz25ac Qz2404 Qz25ae Qz2414 Qz2451 Qz2416 Qz1d6e Qz1f1f Qz1f41 Qzd62 Qz3 Qz436 Qz1a85 Qz1bf Qz22 Qz1baa Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem trace_layout input ctxt initial k sys d (s z:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Tables s ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->creation_trace s ca z ->
Rows z /\Cache z.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs
(a & b & c & v & e & f & A & (Del & _ & ret & Done) & B & (Mark & Arg & rv & Mk) & E & (Inc & Addr & ri & Run) & F).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(reached_trans _ _ _ _ _ _ Path Del)as Da.
pose proof(reached_trans _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,state_frame y=state_frame x ->Rows x ->Cache x ->Rows y /\Cache y).
{ intros x y Eq R C;exact(conj(rows_frame_step x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R)
(cache_frame_eq x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra & Ca).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta & Ka).
destruct(initialized_dispatch_storage_key input ctxt initial k d _ a D Sd Da)as(base & BG & K).
pose proof(proj1 Ta)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in BG;injection BG as <-.
destruct(clear_layout bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb & Cb).
destruct(creation_destroy input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb & Kb & _).
destruct(Frame b c B Rb Cb)as(Rc & Cc).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kc).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd(reached_trans _ _ _ _ _ _ Path Mark)))as Mc.
destruct(mark_created_layout c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv
Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv & Cv).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv & Pass & _).
destruct(Frame v e E Rv Cv)as(Re & Ce).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first v e ca E Tv
(created_key_keep c v _ _ _ _ _ _ Pass Kc))as(Te & Ke).
pose proof(reached_trans _ _ _ _ _ _ Path Inc)as De.
destruct(creation_nonce_layout input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock (path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De)) Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run)as(Rf & Cf).
exact(Frame f z F Rf Cf).
Qed.
End Qz25af.

Module Qz25b0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz232b Qz25a3 Qz25ab Qz2564 Qz25a7 Qz225a Qz1a59 Qzd62 Qzdb Qz2da Qz13ce Qz1bf Qz46 Qze5 Qz22 Qz1c32 Qzd57 Qz1bed Qz17 Qzdfe Qz7e Qz5 Qz1d Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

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




Definition commit_packet (pre:S) ev rec kb:Prop:=
(forall a,copy_clear ev rec a ->(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->handler_outside ev rec a ->cellP s ev rec a(memory s a) ->
copy_watch s pre bs tx msg fence first ev rec a) /\
packet_layout_step s pre bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem commit_packet_at input ctxt s0 k d kb ev rec (post en post':S) addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->frame_record ev ->w2n rec+104<=w2n ev ->
watched_commit s bs pl rows n bo arr tx log buf address msg fence first lo post en post' ev rec addr ->
Live ev rec (ev+n2w 112)%w en ->
executing_stack_state post' ev rec ->
(forall q,w2n rec<=w2n q ->memory post' q=memory en q) ->
preserves_reservations en post' bs tx msg fence first ->
commit_packet post' ev rec kb.
Proof.
intros D start Site Body Order Before After KeyGap Fr Bound Witness Lu St Keep Pass.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(collision_impossible bs pl rows n bo arr tx log buf address msg fence first lo s start d post ev rec kb
M0 Site Body Order KeyGap After)as Safe.
split.
{ intros q Clear Away Hand Cell.
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg & _ & Apart & Eq) & _) & _).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more & T & Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold gas_cell in *.
+ rewrite <-Keep;[exact L8|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Keep;[exact L232|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
intros ws item L Placed Gap Seed Prefix.
destruct(watched_commit_layout s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d post en post' ev rec addr L ws item kb
D Site Body Order Before After Seed Prefix Placed Gap Witness Lu)as[Good|Loss];[exact Good|].
exfalso;apply Safe;exists en,post',addr,ws,item,L.
exact(conj Witness(conj Lu(conj Placed(conj Gap(conj Seed(conj Prefix Loss)))))).
Qed.
End Loss.
End Qz25b0.

Module Qz25b1.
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
Import Qz2341 Qz232c Qz232b Qz2327 Qz2324 Qz235d Qz232a Qz2326 Qz25a4 Qz25a3 Qz25a6 Qz259e Qz259f Qz225a Qz235f Qz2450 Qz2435 Qz2430 Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qze5 Qzd8a Qz1cab Qz191 Qz7e Qz50 Qz843 Qzf83 Qz5 Qz162 Qz4b.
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




Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).


Local Abbreviation Watch:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition watched_after_loss (h t:S) second r:Prop:=
exists pre u ls rt mid o ev rec x ls' z val last,
let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\state_frame pre=state_frame en /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body en /\creation_outcome u en mid t r /\
Ready s h pre second /\evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
active_child pre ev /\frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state pre ev rec /\
caller_path account_mark Qz2327.sender_site x gc_body en /\
reached gc_body en(function_body guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(function_body guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached gc_body en after_sender post /\evaluate(after_sender,post)=(o,last) /\state_frame mid=state_frame last /\
(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec post /\
((Live ev rec (ev+n2w 112)%w post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post /\creation_warming post last o /\
(forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->gas_cell post ev i=gas_cell pre ev i) /\gas_cell post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec (ev+n2w 112)%w prior /\heap_ptr_at prior ca /\aligned 3 ca /\
w2n ca+24<=w2n(heap_next ca(n2w 24)) /\w2n(heap_next ca(n2w 24))<=w2n heap_limit /\
has_word post(strlit "contract_address")ca /\clear_step en x ev /\
heap_ptr_at pre(heap_next ca(n2w 24)) /\warm_relative_key post(load_table(memory post)ev 168)ca /\
alive_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o /\
watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o false))).

Theorem watched_packet_split (h t:S) second r:
creation_refunds_safe s bs pl rows n bo arr tx log buf address msg fence first lo t ->
creation_sender_cases s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
creation_collision_case s bs pl rows n bo arr tx log buf address msg fence first lo h t second r \/
(readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r /\
watched_after_loss h t second r).
Proof.
intros Safe (pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
Exec & Eq & Origin & Entry & At & Out & Setup & Body & Flow & Act & Fr & Gap & St &
Caller & Visit & Read & Post & Tail & Exit & Old & Warm & prior & ca & Cut & Before & Hp &
Align & Room & Limit & LocalKey & Clear & Alloc & Key & Alive & [(v & Lv & _ & _ & _ & Hi & Refund)|(hit & Nonce & Reject)]).
- exfalso;refine(Safe ev rec v _ (creation_watch_high s bs pl rows n bo arr tx log buf address msg fence first lo _ v ev rec Fr Gap Old Lv Hi) Refund).
destruct Setup as(e & c & _ & _ & Stack & Live0 & _).
pose proof(proj1 St)as(E & R & _);pose proof(proj1 Live0)as(E0 & R0 & _).
unfold active_child in E,E0;rewrite E in E0;injection E0 as <-.
rewrite R in R0;injection R0 as <-;exact Stack.
- pose proof Warm as Weak.
destruct Warm as(W1 & W2 & W3 & W4 & W5 & W6).
assert(OldFields:forall i,(i=168 \/i=176) \/i=88 ->
gas_cell (set_var(strlit "sender")val(set_locals(locals x)z)) ev i=gas_cell pre ev i)by(intros;apply W5;tauto).
pose proof(conj W1(conj W2(conj W3(conj W4(conj OldFields W6)))))as Warm.
destruct hit.
+ left;exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
do 19 (split;[assumption|]).
split;[exact Old|split;[exact Warm|]].
exists prior,ca;do 12 (split;[assumption|]);exact(Reject eq_refl).
+ right;split.
* exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
do 19 (split;[assumption|]).
split;[exact Warm|];exists prior,ca;do 10 (split;[assumption|]);exact(watched_exit_readable s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o false Nonce).
* exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
do 19 (split;[assumption|]).
split;[exact Old|split;[exact Weak|]].
exists prior,ca;do 11 (split;[assumption|]);exact Nonce.
Qed.
End Loss.
End Qz25b1.

Module Qz25b2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzdb Qz13ce Qze5 Qz45b Qz17 Qz94d Qz4fa Qz7e Qz461 Qz51 Qz96b Qz94b Qz5 Qz2cd Qz4e9 Qz1a2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma fits_fields {F}(x z:state 64 F) ev:
parent_push_fits x ev ->(forall i,i=16 \/i=232 ->gas_cell z ev i=gas_cell x ev i) ->parent_push_fits z ev.
Proof. unfold parent_push_fits,cell_nat;intros Fit K;rewrite !K by auto;exact Fit. Qed.

Lemma pop_result_room {F}(x z:state 64 F) ev rec args p ls rt rv:
mapped x ->frame_record ev ->executing_stack_state x ev rec ->
Qz7e.entry_call x(strlit "stack_pop")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->
parent_push_fits z ev.
Proof.
intros M Fr ((E & _ & _ & b & h & c & fp & top & B & H & C & Size & Lim & _) & _) (vs & A & L & _) Body.
assert(Bounds:stack_in_bounds x ev)by(unfold stack_in_bounds,cell_nat;rewrite H,C;cbn;lia).
set(mid:=set_var (strlit "gasv") rv(set_locals(locals x)z)).
destruct(operand_binding_height x mid (strlit "gasv")(strlit "stack_pop")args ev 1 eq_refl M Fr E Bounds
ltac:(exists vs,p,ls,rt,rv,z;auto))as(_ & _ & Count & Cap).
change(parent_push_fits mid ev);unfold parent_push_fits,stack_in_bounds in *;lia.
Qed.

Lemma pop_keeps_room {F}(x z:state 64 F) ev rec args p ls rt r:
mapped x ->frame_record ev ->executing_stack_state x ev rec ->
Qz7e.entry_call x(strlit "stack_pop")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
parent_push_fits x ev ->parent_push_fits z ev.
Proof.
intros M Fr St Enter Run Flow Fits.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction Flow.
- exact(pop_result_room x z ev rec args p ls rt v M Fr St Enter Run).
- destruct Enter as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Qz4e9.stack_lookup L)as ->.
pose proof(pop_exception_memory (set_locals ls(dec_clock x)) z tag ex(proj1 M)Run)as Eq.
apply(fits_fields x z ev Fits);intros;unfold gas_cell;rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
Qed.

Lemma start_with_pop {F}(e y:state 64 F) key sh args q ev rec (I:state 64 F->Prop):
let stmt:=DecCall key sh(strlit "stack_pop")args q in
mapped e ->frame_record ev ->executing_stack_state e ev rec ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->I x ->I z) ->
preserves_invocation stmt e I stmt(strlit "stack_pop")args ->
preserves_phrase stmt e (fun x=>I x /\parent_push_fits x ev) q ->
I e ->evaluate(stmt,e)=(None,y) ->I y /\parent_push_fits y ev.
Proof.
intros stmt M Fr St Same Pop Next Seed Run.
unfold stmt in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock e=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call e(strlit "stack_pop")args p ls rt)by(exists vs;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |rv| |]|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh in Run;[|discriminate Run];apply andb_true_iff in Sh as(S & T);apply bool_decide_spec in S,T.
lazymatch type of Run with context[evaluate(q,?st)]=>set(en:=st) in Run end.
destruct(evaluate(q,en))as[r u]eqn:Body in Run;injection Run as -> <-.
assert(At:reached stmt e q en)by(eapply reached_child;[exact(reached_root _ _)|unfold stmt;eapply continuation_run;eassumption]).
pose proof(Pop _ _ _ _ _ _ (reached_root _ _) Seed Enter B Logic.I)as K.
destruct(Next en None u At (conj(Same z en eq_refl eq_refl eq_refl K)
(pop_result_room e z ev rec args p ls rt rv M Fr St Enter B))Body Logic.I)as(Final & Fit).
split;[apply(Same u);try reflexivity;exact Final|exact Fit].
Qed.
End Qz25b2.

Module Qz25b3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235d Qz22b1 Qz25b0 Qz2405 Qz240a Qz23f7 Qz2408 Qz25b1 Qz23ef Qz242d Qz1a59 Qzd62 Qzdb Qz2b9 Qz3 Qz1 Qz13ce Qz1bf Qze5 Qzdf8 Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz50 Qz1a3 Qz1a51 Qz5 Qz1181 Qzd8a Qz1d Qz9ec Qz1c8.
Import Qzf61 Qz2322 Qz2387 Qz46.
Import lemmas.
Import Qz25b2 Qz96b Qz2324.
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

Theorem packet_after_nonce input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->
watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after stop o ev rec ca sender,creation_exit t r stop o /\
reached(creation_body second)h (nonce_tail false)after /\
evaluate(nonce_tail false,after)=(o,stop) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
has_word after(strlit "sender_address")sender /\readable_key bs tx msg fence first after sender /\
has_word after(strlit "contract_address")ca /\created_key after bs tx msg fence first ca /\
executing_stack_state s ev rec /\
((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->parent_push_fits pre ev) ->parent_push_fits after ev) /\
record_words s after rec /\above_active_frame s after ev /\
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap (pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
PrefixRun & _ & _ & _ & At & Out & Setup & Generic & Flow & _ & Fr & Gap & Pre & _ & _ & _ & Post & _ & Back & _ & (LivePost & Rec & _ & _ & Log & Zero) &
prior & ca & _ & LiveP & Hp & Al & _ & _ & _ & _ & _ & _ &
_ & entry & after & stop & sender & Witness & LiveU & Record & Fields & R & Tables & Stack & High & Heap & CA & Sender & Key & Next & Run & Final).
pose proof LiveP as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(creation_exit_run _ _ _ _ _ _ _ Out Generic (eq_trans Back Final))|].
split;[exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
destruct Setup as(p & c & _ & _ & Original & Old & _ & _ & _ & _ & _ & _ & (tail & root & stack & _ & _ & hp & _ & _ & _ & _ & _ & Up & _) & _).
pose proof(proj1 Pre)as(E0 & C0 & _);pose proof(proj1 Old)as(E1 & C1 & _).
unfold active_child in E0,E1;rewrite E0 in E1;injection E1 as <-;rewrite C0 in C1;injection C1 as <-.
split;[exact Original|].
split.
{ intro Fit;apply(fits_fields pre after ev (Fit pre PrefixRun));intros i I.
transitivity(gas_cell entry ev i).
- unfold gas_cell;apply High.
destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Fields by tauto;apply Log;tauto. }
split.
{ intros i I;unfold gas_cell.
assert(Slot:w2n(rec+n2w i)%w=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
rewrite High,Record,Rec by lia;exact(proj1(proj2 Up) i I). }
split.
{ intros q H;rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hi) & _);exact(Hi q H). }
exact(commit_packet_at s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec _ entry after sender
D Site (reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At Post)) SK Before After HighGap Fr Gap Witness LiveU Stack High (proj1 Heap)).
Qed.
End Loss.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Theorem packet_begin_from_loss input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->
mapped h ->watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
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
readable_key bs tx msg fence first after sender /\created_key site bs tx msg fence first ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
executing_stack_state s ev rec /\
((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->parent_push_fits pre ev) ->parent_push_fits after ev) /\
record_words s after rec /\above_active_frame s after ev /\
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(packet_after_nonce s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap Loss)
as(a & stop & o & ev & rec & ca & sender & Return & Path & Run & Flow & Fr & Gap & Stack & Tables & Sender & Key & Ca & New & Family).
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
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ (conj Sp (conj Fp Family))))))))).
refine(created_key_keep a site bs tx msg fence first ca _ New).
intros owns R.
refine(runtime_tables_heap_frame a site bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.

Theorem packet_kind_from_loss input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->
mapped h ->watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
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
readable_key bs tx msg fence first after sender /\created_key en bs tx msg fence first ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
executing_stack_state s ev rec /\
((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->parent_push_fits pre ev) ->parent_push_fits after ev) /\
record_words s after rec /\above_active_frame s after ev /\
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(packet_begin_from_loss input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap M Loss)
as(a & ev & rec & ca & sender & sp & fp & m & site & last & v & Return & Path & Next & Flow & Tail &
Cm & Ca & Ms & Fs & Low & Bound & Room & Parent & G & From & To & A & B & Outside & Fr & Gap &
Stack & Tables & Key & New & Ptr).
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
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ Ptr)))))).
exact(created_key_keep site en bs tx msg fence first ca (preserve_reservations_frame site en _ _ _ _ _ Eq) New).
Qed.
End Loss.
End Qz25b3.

Module Qz25b4.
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
Import Qz1ef2 Qz1cc4 Qz22b1 Qz2578 Qz25ac Qz2404 Qz25ae Qz2414 Qz2451 Qz2416 Qz1d6e Qz1f1f Qz1f41 Qzd62 Qz3 Qz436 Qz1a85 Qz1bf Qz22 Qz1baa Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec.
Import Qz25af Qz2564 Qz1ef1 Qz21b1 Qz2157 Qz21ae Qz162 Qzde9 Qz1c8 Qzdf8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem guard_rows input ctxt initial k sys d (s a en z t:S) ca lower kb m (fp:word 64) root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>packet_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)en ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
reached root a site en ->globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->state_frame t=state_frame z ->Step a ->Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Old ws item L Placed Gap Seed Prefix.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct(Old ws item L Placed Gap Seed Prefix)as(Ra & Ca).
pose proof Layout as(w & q & _ & Work & _ & _ & _ & C & _).
destruct(live_cache_unique s ws item w q (proj1 Prefix)(proj1 C))as(-> & ->).
destruct(cache_slot_below_block s ws bs item(proj1 Prefix)Placed)as(Base & Span).
pose proof(reached_domain _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(trace_layout input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(storage_layout_frame boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Tables K Floor Order High After Work Base Span Gap _ _ Trace)as Result.
- pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+ constructor;[exact H|unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|
rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+ intros key [<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+ intros key [<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Outside;lia.
- exact(conj(rows_frame_step z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End (proj1 Result))
(cache_frame_eq z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End (proj2 Result))).
Qed.
End Qz25b4.

Module Qz25b5.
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
Import Qz22b1 Qz23fe Qz2403 Qz2404 Qz23fb Qz2414 Qz2451 Qz1a59 Qz2416 Qz1f41 Qzd59 Qzd62 Qz3 Qz436 Qz1bf Qz1cb1 Qz1baa Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz1a3 Qz5 Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem trace_watch input ctxt s0 k d kb (entry z:S) ca lower m
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_start_child)entry ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
storage_layout start d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped entry ->indexed_transfer_tables entry bs pl rows n bo arr tx log builder msg fence first ->
created_key entry bs tx msg fence first ca ->
FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->
creation_trace entry ca z ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first /\
created_key z bs tx msg fence first ca /\
creation_keys entry z /\preserves_reservations entry z bs tx msg fence first /\
(forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q).
Proof.
intros D start builder Site Dispatch U P Time Floor Layout SK Before After M T K0 Sp
(a & b & c & v0 & e & f & A & (Del & _ & rv & Done) & B & (Mark & Addr0 & val & Mk) & E & (Visit0 & Arg & ret & Run) & F).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first entry a ca A T K0)as(Ta & Ka).
destruct(creation_destroy input ctxt s0 k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca rv
D Site (reached_trans _ _ _ _ _ _ Dispatch Del) eq_refl Layout (path_mapped _ _ _ _ M Del) Ta Ka SK Before After Done)
as(Tb & Kb & Step & High & Msg).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kmark).
pose proof(path_mapped _ _ _ _ M Mark)as Mc.
destruct(resident_mark_created c v0 bs pl rows n bo arr tx log builder msg fence first ca val Mc Tc Addr0 Kmark Mk)
as(Tv & Pass0 & Hi0 & _).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first v0 e ca E Tv
(created_key_keep c v0 _ _ _ _ _ _ Pass0 Kmark))as(Te & Ke).
assert(Keys:creation_keys entry e).
{ intros key H;rewrite(f_equal globals E:globals e=globals v0),
(creation_writer_keys c v0 guestFn_mark_account_created val (proj1 Mc) (or_intror(or_introl eq_refl)) Mk key H),
(f_equal globals B:globals c=globals b),(creation_writer_keys a b guestFn_destroy_storage rv (proj1(path_mapped _ _ _ _ M Del)) (or_introl eq_refl) Done key H).
now rewrite(f_equal globals A:globals a=globals entry). }
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit0)as At.
pose proof(path_mapped _ _ _ _ M Visit0)as Me.
pose proof(reached_return_time _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(creation_commit_entry input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D (reached_trans _ _ _ _ _ _ Site At) U P Me Te Arg Ke Floor Run (N.le_trans _ _ _ Time Bound))
as(en & fin & v & Visit & Addr & (R & Ix & Order & Links) & Kc & Own & Message & Scratch & Body & End).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(heap & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite Block in BG;injection BG as <-.
rewrite <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj1 journal_globals_fixed)) in J.
rewrite <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj2 journal_globals_fixed)) in Cap.
destruct(creation_commit en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit) R Ix Order Links SK K Before After J Cap Addr Kc Body)
as(New & Idx & Fields & All & Keep & Hi & Words).
pose proof(eq_trans F End)as Final.
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by
(rewrite Keys;[exact Sp|cbn[frame_keys List.map List.In];auto 8]).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first fin z ca Final
(conj New(conj Idx(conj Fields All))) (created_key_keep en fin _ _ _ _ _ _ Keep Kc))as(Tz & Kz).
split;[exact Tz|split;[exact Kz|]].
split.
{ intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(creation_writer_keys en fin guestFn_modify_state_commit v (proj1(path_mapped _ _ _ _ Me Visit))
(or_intror(or_intror eq_refl)) Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
- intros X H;apply(preserve_reservations_frame fin z _ _ _ _ _ Final X),Keep,Own.
apply(preserve_reservations_frame v0 e _ _ _ _ _ E X),Pass0.
apply(preserve_reservations_frame b c _ _ _ _ _ B X).
exact(proj1(proj2 Step X (preserve_reservations_frame entry a _ _ _ _ _ A X H))).
- intros q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch m Gm)q Low Above),(f_equal memory E:memory e=memory v0),Hi0 by exact Low.
rewrite(f_equal memory B:memory c=memory b),High by exact Low.
now rewrite(f_equal memory A:memory a=memory entry).
Qed.
End Qz25b5.

Module Qz25b6.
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
Import Qz1ef2 Qz1cc4 Qz22b1 Qz2578 Qz25ac Qz2404 Qz25ae Qz2414 Qz2451 Qz2416 Qz1d6e Qz1f1f Qz1f41 Qzd62 Qz3 Qz436 Qz1a85 Qz1bf Qz22 Qz1baa Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec.
Import Qz25af Qz2564 Qz1ef1 Qz21b1 Qz2157 Qz21ae Qz162 Qzde9 Qz1c8 Qzdf8.
Import Qz25b3 Qz25b4 Qz25b5 Qz25b1 Qz25b0 Qz23fa Qz240c Qz242a Qz21c5 Qz13ce Qz1d6a Qz46 Qzdb Qz1a51 Qz235d.
Import Qzf61 Qz2322 Qz51.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem guard_packet input ctxt initial k sys d (s h t:S) second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(creation_body second)h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->mapped h ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(Exception(strlit "EvmErr")x)) ->
exists ev rec,executing_stack_state s ev rec /\
executing_stack_state t ev rec /\record_words s t rec /\above_active_frame s t ev /\
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo t ev rec kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss (x & Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(packet_kind_from_loss s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r
D Site Via Order Before After High M Loss)as(a & ev & rec & ca & sender & sp & fp & m & en & fin & o &
Back & Result & At & Next & Flow & Run & Cm & Kind & _ & _ & _ & _ & _ & _ & Low & Bound & Room & _ &
Gl & _ & Cell & _ & _ & Outside & Fr & Gap & Stack & T & _ & K & Sp & Fp & Orig & _ & Saved & Above & Watch & Step).
destruct Result as[(v & w & _ & Ret)|(ex & Err & _)];[congruence|].
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(creation_trace_run en fin m ca o (proj1 Me) Cm Kind Cell Flow Run)
as(z & last & Loc & Trace & Guard & Rest & Exit).
destruct(creation_depth en z last m o (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm Flow Rest)
as[(_ & _ & Finish)|(v & depth & Ret & _)];[|congruence].
pose proof(eq_trans Back(eq_trans Exit Finish))as End.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Site Path U P Time Floor (storage_layout_frame boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Order Before After Me Te K Gm Trace)as(_ & _ & Keys & Pass & Keep).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q H;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
exists ev,rec;split;[exact Orig|].
split;[exact(executing_stack_data z t ev rec (f_equal (@memory_globals _) End) Ready)|].
assert(Upper:forall q,w2n rec<=w2n q ->memory t q=memory a q).
{ intros q I;rewrite (f_equal (@memory 64 _) End:memory t=memory z);exact(Hi q I). }
split.
{ intros i I;unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
exact(Saved i I). }
split;[intros q I;rewrite Upper by lia;exact(Above q I)|].
split.
2:exact(guard_rows input ctxt initial k sys d s a en z t ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After
Next Gl Low (fun q H=>Outside q(or_introl H)) Trace End Step).
intros q Clear Away Hand Cell0.
refine(watch_frame s z t _ _ _ _ _ _ _ _ End _).
destruct(Watch q Clear Away Hand Cell0)as(Reg & _ & Apart & Eq).
refine(conj _(conj Ready(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more & Tm & Add).
exists more;split;[apply Pass|exact Add].
refine(runtime_tables_heap_frame a en bs tx msg fence first more Tm (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
+ intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+ intros b Small;apply Outside;left;lia.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
intros b c L8 L232;apply(Apart b c);unfold gas_cell in *.
+ rewrite <-Hi;[exact L8|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Hi;[exact L232|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Hi;[exact Eq|exact(proj1(proj2(proj2 Clear)))].
Qed.
End Qz25b6.

Module Qz25b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz235d Qz22b1 Qz23fb Qz23f9 Qz25a5 Qz25a6 Qz259e Qz23f8 Qz21b3 Qz2450 Qz2447 Qz2451 Qz2430 Qz1a59 Qz1f41 Qzd62 Qzdb Qz2b9 Qz1 Qz1b19 Qz1bf Qzd57 Qz17 Qz13a3 Qz2ff Qz7e Qz50 Qz1b90 Qz5 Qz67b Qz1181.
Import Qz25a8 Qz232b Qzdfe Qz1d Qz13ce Qzd8a Qz1a3.
Import Qz25ab Qz9ec Qz22 Qz437.
Import Qz3 Qz25b6 Qz2564 Qz2534 Qz25b1 Qz60f Qz436.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).


Theorem creation_terminal_at (s d y:S) op input ctxt s0 k kb root stack parent cont tail l sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call d ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->
state_frame d=state_frame s ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->mapped d ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
reserved_chain s bs tx msg fence first ((parent,cont)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
~log_packet_head y bs pl rows n bo arr tx log buf address msg fence first lo ->
creation_log_branch bs pl rows n bo arr tx log buf address msg fence first lo s d y op ->
False.
Proof.
intros D start main Sys Dispatch U P Clock Time Frame Floor Order KeyGap M Before After Nest X Chain Layout Old Lost (second & h & t & r & Num & Via & Eq & Run & Out & Sender & Cases & Guard).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(creation_refunds_at s bs pl rows n bo arr tx log buf address msg fence first lo start kb root stack parent cont tail l
t y r Before After Nest X Chain Layout Old Lost (mapped_preserved _ _ _ _ Run (path_mapped _ _ _ _ M Via)) Out)as Safe.
destruct(watched_packet_split s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss & Witness)].
- exfalso.
destruct Hit as(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
Exec & EqPre & Origin & Entry & At & Outcome & Setup & Body & Flow & Act & Fr & Gap & St &
Caller & Visit & Read & Post & Tail & Exit & OldWatch & Warm & prior & ca & Cut & PriorLive & Hp &
Align & Room & Limit & LocalKey & Clear & Alloc & Key & Alive & Nonce & Reject).
destruct Setup as(e & c & _ & _ & Stack & Live0 & _).
pose proof(proj1 St)as(E & R & _);pose proof(proj1 Live0)as(E0 & R0 & _).
unfold active_child in E,E0;rewrite E in E0;injection E0 as <-.
rewrite R in R0;injection R0 as <-.
pose proof(proj1 Stack)as(A & B & _);pose proof(proj1(proj1 X))as(A0 & B0 & _).
unfold active_child in A,A0;rewrite A in A0;injection A0 as <-.
rewrite B in B0;injection B0 as <-.
pose proof(reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At Post))as Path.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
refine(collision_impossible bs pl rows n bo arr tx log buf address msg fence first lo s start d _ ev rec kb
M0 Site Path Order KeyGap After _).
exact(collision_refund_loss s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k d kb root stack ev rec tail l _ last t y ca o r D Site Path Order Before After Nest X Chain Layout Old
Nonce Reject (mapped_preserved _ _ _ _ Run (path_mapped _ _ _ _ M Via)) Out Lost).
- pose proof(Guard Miss)as G.
destruct G as(en & ca & z & last & o & m & G).
repeat match type of G with _ /\ _ => destruct G as(_ & G) end.
destruct G as(ex & Err & _).
pose proof(path_mapped _ _ _ _ M Via)as Mh.
destruct(guard_packet input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout Frame Mh Floor Order KeyGap After Witness (ex_intro _ ex Err))
as(ev & rec & Stack & _ & _ & _ & Watch & Step).
pose proof(proj1 Stack)as(A & B & _);pose proof(proj1(proj1 X))as(A0 & B0 & _).
unfold active_child in A,A0;rewrite A in A0;injection A0 as <-.
rewrite B in B0;injection B0 as <-.
destruct Out as[(v & Ret & _)|(exn & a & u & _ & Z & LocalErr & Catch & Y)];[congruence|].
apply Lost.
exact(common_packet_step s t ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb
Before After Nest X Chain Layout Old
(caught_packet_tail s t y a u ev bs pl rows n bo arr tx log buf address msg fence first lo exn Before After
(mapped_preserved _ _ _ _ Run Mh) Z LocalErr Catch Y) Watch Step).
Qed.
End Loss.
End Qz25b7.

Module Qz25b8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz22d7 Qz22db Qz22dc Qz1be8 Qz7e Qz1d Qz250 Qz7f Qz2063 Qz22d9 Qz22da Qz2218 Qzdb Qz1403 Qz13d6 Qz46 Qz1c5 Qz1c2 Qzd8a Qz17 Qz13a3 Qz90 Qz10 Qz1911 Qz1bec Qz50 Qzd6c Qz5 Qzc.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma target_unplaced input ctxt s0 k (s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_iteration s ->
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_iteration,s)=(None,t) ->located_target s msg bs ->~located_target t msg bs ->
unpriced_damage s t.
Proof.
intros D start Site M ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & _) & _)
(hp & _ & _ & _ & H & _ & Max & _ & _ & _ & Msg & Bound & _) Run Located Bad.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(source_work_total statement_steps frame_iteration s)as(j & W).
exists j;split;[exact W|].
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(pc & u & op & cost & Pc & Fetch & Call & Grade & End & Cost)];[now left|].

set(en:=frame_call_state(before_selection s)pc)in *.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(classic(cleanup_step s t j))as[Cleanup|Non];[now left|right].
exists pc,op;refine(conj Pc(conj Fetch _));intro Price.
assert(Kept:active_child u ev /\gas_cell u ev 112=gas_cell s ev 112 /\
(forall a,w2n ev+280<=w2n a ->memory u a=memory s a)).
{ destruct Price as[Simple|Short].
2:{ exact(short_target_words en u ev rec op Short Fetch M Fr Gap (proj1 Xs) Call). }
destruct(priced_partition op Simple)as[Check|LoadCase].
- destruct(xinv_extended_bank_byteLog s en u root stack ev rec tail l hp(w2n op)Check Fetch M Nest H Max
(conj Xs(logFields_refl s ev))Call)as(Y & Ptr & Upper & _).
exact(conj(proj1(proj1(proj1 Y)))(conj Ptr Upper)).
- exact(load_target_words input ctxt s0 k en u root stack ev rec tail l op D
(reached_iteration_dispatch _ _ _ _ j pc(proj1 M)Site Run W Non Pc) LoadCase Fetch M Nest Xs Call). }
destruct Kept as(New & Ptr & Upper).
exfalso;apply Bad;intros child Act.
change(active_child (state_frame t) child)in Act;rewrite End in Act.
change(active_child u child)in Act;unfold active_child in Act,New;rewrite New in Act;injection Act as <-.
destruct(Located ev Ev)as(pm & addr & Slot & Field & Key & Place).
exists pm,addr;unfold gas_cell;rewrite(f_equal memory End:memory t=memory u).
refine(conj(eq_trans Ptr Slot)(conj _(conj Key Place))).
destruct Place as[->|High];[|rewrite Upper by exact High;exact Field].
pose proof(executing_stack_floor s ev rec (proj1 Xs))as Low.
destruct(priced_dispatch_footprint en u ev rec hp op
Price Fetch M Fr Low Gap(proj1(proj1 Xs)) H Max Call)as(_ & _ & Keep).
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia);exact Field.
Qed.
End Qz25b8.

Module Qz25b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz22e6 Qz2390 Qz20c8 Qz22c9 Qz21c5 Qz2314 Qz2313 Qz2477 Qz1d6d Qz2064 Qz2063 Qz247e Qz2218 Qz1f55 Qzd62 Qzdb Qz3 Qz2da Qz1403 Qz13ce Qz436 Qz1bf Qz46 Qz1c5 Qze5 Qz1c2 Qzd8a Qz1ba9 Qzd57 Qz1ad0 Qz1bed Qz1c9a Qz90 Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz1b14 Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.




Import Qz2316.

Theorem creation_query input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->located_target s msg bs ->((op=49 \/op=63 \/op=59) \/op=60 \/op=71) ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
creation_links s ->creation_links t.
Proof.
intros D start main builder Copy Loc Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

destruct(creation_site s ev rec 112 Fr Gap Live eq_refl)as(Cls & Hand & Unt & Rx & Cell).
assert(Clear:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Cls(conj Unt(conj Rx _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
enough(Pair:bank_words s t ev rec /\ gas_cell t ev 112=gas_cell s ev 112).
{ destruct Pair as((((A & T & _) & _) & Obs) & Ptr).
exact(creation_observed s t ev rec tail root stack Spill N A T Obs Ptr (Saved ev rec tail(conj Ev(conj Cur Spill)))). }
destruct Kind as[Acc|[->| ->]].
- split.
+ destruct(account_dispatch_packet input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Acc Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as((((Xt & _) & _ & Obs) & _) & _);exact(conj Xt Obs).
+ exact(account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Acc Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call).
- split.
+ destruct(extcopy_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as((((Xt & _) & _ & Obs) & _) & _);exact(conj Xt Obs).
+ exact(proj2(extcopy_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand Cell)).
- pose proof(Loc ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
pose proof(saved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak)as W.

destruct(W _ D Root Site U P Time Floor Order N Lim Ptr Tgt TK Lo J Ix L Fetch Call (or_intror Clear) Hand Cell)as(Bank & _ & Keep).
exact(conj Bank Keep).
Qed.

Theorem creation_after_query input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo (R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->located_target s msg bs ->
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
creation_links s ->~creation_links(dec_clock t) ->
creation_pending s t R ->
creation_pending s t (fun en op=>R en op /\~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60 \/w2n op=71)).
Proof.
intros D start main builder Copy Loc Root At U P Time Floor Before After KeyGap Sep Bank Live Old Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u (dec_clock t) End).
exact(creation_query input ctxt s0 k sys en u (w2n op) lower bs pl rows n bo arr tx log buf address msg fence first lo
D (Copy en eq_refl) Loc Hit Root (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After KeyGap
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log builder msg fence first s en eq_refl Live)
Fetch Call (creation_frame s en eq_refl Old)).
Qed.
End Qz25b9.

Module Qz25ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz2314 Qz2313 Qz2477 Qz20b0 Qz20b3 Qz20b8 Qz20b7 Qz2064 Qz2063 Qz1f55 Qzfad Qzd91 Qz1c5 Qz1c2 Qzd8a Qz113c Qz17 Qz13a3 Qz90 Qz2ff Qz1b10 Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz5f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.



Theorem creation_after_log (start s t:S) bs pl rows n bo arr tx log buf address msg fence first lo (R:S->word 8->Prop):
mapped start ->reached Qz1d.entry_call start frame_iteration s ->
guest_arenas s ->log_ready s bs tx msg fence first ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->
creation_links s ->~creation_links(dec_clock t) ->
creation_pending s t R ->creation_pending s t (fun en op=>R en op /\~160<=w2n op<=164).
Proof.
intros M At Arena Res Sep Bank Copy Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u (dec_clock t) End).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Reach.
pose proof(path_mapped _ _ _ _ M Reach)as Men.
pose proof(selected_buffer start s en eq_refl (N.le_refl _) Bank)as Bn.
destruct(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl Bn Sep)
as(((B & Xs) & _) & (P & Rt & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Buf:placed_frame_buffer en ev).
{ destruct Bn as(e & r & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold active_child in E,Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
destruct(copy_cells en ev Buf Arena (Copy en eq_refl ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(load_cell_word en ev 16)as H16.
pose proof(ex_intro _ _ (conj H32 Align):len_aligned en ev)as Al.
destruct(log_meter_dispatch start en u root stack ev rec tail l (w2n op) _ _
M Reach Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((((A & C & _) & _) & Obs) & _).
refine(creation_observed en u ev rec tail root stack Spill N A C Obs _
(creation_frame s en eq_refl Saved ev rec tail(conj Ev(conj Cur Spill)))).
assert(Pen:packet_state en ev rec [])by
(split;[exact(proj1(proj1(proj2 X)))|split;[intros p r []|intros tab stride _ _ _ p r b len []]]).
assert(Tail:log_tail_apart en ev [])by(intros l' d c _ _ _ _ _ p r b len []).
pose proof(reserved_log_transfer s en bs tx msg fence first ev eq_refl (Res ev Ev))as ResE.
pose proof Rt as(hp & _ & _ & _ & Ptr & _ & Hi & _).
pose proof(reserved_frozen_log en ev rec [] l bs tx msg fence first hp P Pen (proj2(proj2(proj2 X))) ResE Tail Rt Ptr Hi)as Storage.
destruct(log_protected_dispatch start en u root stack ev rec tail l (w2n op) _ _ hp _ Storage
M Reach Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_ & _ & _ & _ & Slots & _).
exact(Slots 112(or_introl eq_refl)).
Qed.
End Qz25ba.

Module Qz25bb.
Import Qzea5 Qz1a55.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz21c2 Qz2314 Qz2313 Qz2477 Qz2316 Qz228e Qz1a44 Qz22b9 Qz2292 Qz20b8 Qz20b7 Qz21e3 Qz1d7c Qz2064 Qz2063 Qz1a6b Qz2456 Qz24ef Qz2395 Qz2312 Qz24b5 Qz247c Qz22f5 Qz20cd Qz22bd Qz22be Qz1f41 Qz21ae Qz2218 Qz1f42 Qz22f4 Qz1f55 Qzd62 Qzdb Qz3 Qz437 Qz160b Qz1403 Qz436 Qzd91 Qz1bf Qz46 Qz1c5 Qz1c2 Qzd8a Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz1c9a Qz17 Qz19a2 Qz90 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz9ec Qz1175 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.

Theorem creation_tstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock sys ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
creation_links s ->creation_links t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz437.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->
bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\gas_cell t rec i=gas_cell s rec i).
{ intros i Choice;destruct(short_saved_words ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:saved_copy_clear ev rec a).
{ refine(conj Slot(conj Unt(conj (proj1 Slot) _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(saved_tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand
(saved_slot_apart s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt & Obs) & Reg & _).
destruct(proj1 Xt)as(A & Cnew & _).
refine(creation_observed s t ev rec tail root stack Spill N A Cnew Obs _ (Saved ev rec tail(conj Ev(conj Cur Spill)))).
destruct(creation_site s ev rec 112 Fr Gap Live eq_refl)as(Cls & Hand & Unt & Rx & Cell).
destruct Layout as(ws & item & items & _ & _ & _ & _ & _ & _ & Rows).
exact(proj2(proj2(tstore_dispatch_records input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items _
D M Base Root Site Cut U P After Fr Gap Lo St Fields Rows Fetch Call (conj Cls Rx) Hand Cell))).
Qed.

Theorem creation_after_tstore input ctxt s0 k sys lower (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb (R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->
creation_links s ->~creation_links(dec_clock t) ->
creation_pending s t R ->creation_pending s t (fun en op=>R en op /\w2n op<>93).
Proof.
intros D start main Sys At U P Time Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u (dec_clock t) End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
exact(creation_tstore_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (Copy en eq_refl) Sys (reached_trans _ _ _ _ _ _ At Site) U P Cut After Fields Key Kpl PL
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (creation_frame s en eq_refl Saved)).
Qed.

Theorem creation_sload_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n(block_key_address bs)+64<=w2n log ->
located_target s msg bs ->remaining_links s tx ->message_warm_order s msg ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
creation_links s ->creation_links t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks Warm (head & cell & dir & floor & packet & stop & G & O & BA & Low & _) After Fields Key Kpl PL Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz437.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as Head.
destruct(initialized_sload_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower
D M Base Root Site Fr Gap Align L Time U P Head Fetch Call)as((Xt & Obs) & _).
destruct(proj1 Xt)as(A & Cnew & _).
refine(creation_observed s t ev rec tail root stack Spill N A Cnew Obs _ (Saved ev rec tail(conj Ev(conj Cur Spill)))).
destruct(creation_site s ev rec 112 Fr Gap Live eq_refl)as(Cls & Hand & Unt & Rx & Cell).
exact(initialized_sload_cell input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower _
D M Base Root Site Fr Gap Align L Time U P Head Fetch Call Cls Rx Hand Cell).
Qed.

Theorem creation_after_sload input ctxt s0 k sys lower (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb (R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n(block_key_address bs)+64<=w2n log ->
located_target s msg bs ->remaining_links s tx ->message_warm_order s msg ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->
creation_links s ->~creation_links(dec_clock t) ->
creation_pending s t R ->creation_pending s t (fun en op=>R en op /\w2n op<>84).
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks Warm G Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u (dec_clock t) End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:record_storage_context en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head & cell & dir & floor & packet & stop & State & Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(creation_sload_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (Copy en eq_refl) Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Sponge Nib KeyGap Loc (mark_links_data s en tx eq_refl eq_refl eq_refl Marks) Warm Ge After Fields Key Kpl PL
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (creation_frame s en eq_refl Saved)).
Qed.

Theorem creation_sstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n(block_key_address bs)+64<=w2n log ->
located_target s msg bs ->remaining_links s tx ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
creation_links s ->creation_links t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks (head & cell & dir & floor & packet & stop & G & O & BA & Low & Older) After Key Kpl PL Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz437.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ s D Root Site)as HandlerOrigin.
assert(LocalG:beacon_state s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 G)(conj(proj1(proj2 G))(fun _ _=>eq_refl))). }
destruct(saved_store_reservations input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L (proj1 Ix) (Loc ev Ev) LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call)as(Pres & Et & Ct).
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
destruct(storage_target_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (Loc ev Ev))
as(cm & target & Ptr & Cell & Slot & Lookup).
destruct(Loc ev Ev)as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,w2n rec<=w2n a ->a<>(rec+n2w 32)%w ->
(forall i,i<=192 ->i<>112 ->i<>176 ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a H Diff Ne.
refine(proj2(located_sstore_word input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache a D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL KeyGap After O BA Low
Marks (proj2(proj2(proj1 Ix))) Fr Gap Align L Key Slot Ptr Cell Position Work PW Placed Location Prefix Sep Rows LocalG Fetch Call
_ ltac:(lia) H (conj _ Diff)));intros i I;apply Ne;cbn in I;lia. }
refine(creation_observed s t ev rec tail root stack Spill N Et Ct _ _ (Saved ev rec tail(conj Ev(conj Cur Spill)))).
- intros a (Obs & Diff).
assert(Bound:w2n rec<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct Obs as[(i & I & ->)|Hi];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia. }
apply Keep;[lia|exact Diff|].
intros i I _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia.
- unfold gas_cell;apply Keep.
+ rewrite Off by lia;lia.
+ intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite frame_slot_offset in Q by(pose proof(w2n_lt ev);lia);lia.
+ intros m Im A Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
Qed.

Theorem creation_after_sstore input ctxt s0 k sys lower (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb (R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n(block_key_address bs)+64<=w2n log ->
located_target s msg bs ->remaining_links s tx ->
record_storage_context s bs pl rows n bo arr tx log buf address msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
(forall en:S,state_frame en=state_frame s ->copy_ready en) ->
creation_links s ->~creation_links(dec_clock t) ->
creation_pending s t R ->creation_pending s t (fun en op=>R en op /\w2n op<>85).
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks G Before After Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u (dec_clock t) End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:record_storage_context en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head & cell & dir & floor & packet & stop & State & Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(creation_sstore_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (Copy en eq_refl) Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Sponge Nib KeyGap Loc (mark_links_data s en tx eq_refl eq_refl eq_refl Marks) Ge After Key Kpl PL
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (creation_frame s en eq_refl Saved)).
Qed.

Theorem creation_destruct_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
located_target s msg bs ->remaining_links s tx ->head_orders msg tx s ->
log_ready s bs tx msg fence first ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
creation_links s ->creation_links t.
Proof.
intros D start main builder Root Site U P Time Floor Loc Marks Orders Res Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(destruct_reserved input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch (conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as(Pres & Et & Ct & Keep).
destruct(destruct_message_records input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch (conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as(_ & _ & Ptr & High).
refine(creation_observed s t ev rec tail root stack Spill N Et Ct _ Ptr (Saved ev rec tail(conj Ev(conj Cur Spill)))).
intros a ([(i & I & ->)|HiA] & Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
Qed.

Theorem creation_after_destruct input ctxt s0 k sys lower (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb (R:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->located_target s msg bs ->remaining_links s tx ->head_orders msg tx s ->
log_ready s bs tx msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
creation_links s ->~creation_links(dec_clock t) ->
creation_pending s t R ->creation_pending s t (fun en op=>R en op /\w2n op<>255).
Proof.
intros D start main Sys At U P Time Floor Loc Marks Orders Res Before After Layout Post Sep Bank Live Saved Bad
(pc & op & u & Pc & Fetch & Site & Call & End & Long & Other).
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u (dec_clock t) End).
unfold w2w in Fetch;rewrite Hit in Fetch.
exact(creation_destruct_dispatch input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Loc (mark_links_data s en tx eq_refl eq_refl eq_refl Marks)
(orders_memory msg tx s en eq_refl Orders)
(fun e A=>reserved_log_transfer s en bs tx msg fence first e eq_refl (Res e A))
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (creation_frame s en eq_refl Saved)).
Qed.
End Qz25bb.

Module Qz25bc.

Import Qzea5.
Import Qz2455 Qz2446 Qz2431 Qz24d1 Qz20b7.
Import Qz2064 Qz2312 Qz24e1 Qz24e2 Qz24e4 Qz24e6 Qz24e8 Qz24ea Qz24ec Qz24ed Qz24f0 Qz24f1 Qz246c Qz2531 Qz230d Qz2e3 Qz230c Qz1a55.
Import Qz162 Qz1911.
Import Qz2532 Qz1979 Qz25f.
Import Qz22f6.
Import Qz19a2 Qz1830 Qz160b.
Import Qz2533.
Import Qz1d6e.
Import Qz22f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz2372 Qz436 Qz1ba9 Qz9ec Qz2256 Qzd62 Qz437 Qz62f Qz1f55 Qzd8a Qz224f Qz2534 Qz2248 Qz21ae Qzd57 Qz2246 Qz946 Qz60f Qz2063 Qz13a3 Qz2c4 Qz22 Qz2ff Qz17 Qz1d Qz13c1 Qz2a3 Qz1be8 Qz1a3 Qz7e Qz51.
Import Qz24d7 Qz21b6 Qz21b3 Qz1f41 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzf43 Qzf Qz90 Qz10 Qz5 Qzc.
Import Qz2374.
Import Qz50 Qz223e Qz473 Qz23c8 Qz2535 Qz1ca3 Qz248 Qz45f.
Import Qz23a4 Qz232e Qz21c8 Qz225a Qz21c0 Qz1f42 Qz2537 Qz2536 Qz21bd.
Import Qz23a5 Qz23a6 Qz23a7.
Import Qz21e2 Qz21e3 Qz22db Qz21e1 Qzdb.
Import Qz23eb.
Import Qz23c7 Qz23ec Qz23ed Qz23f6.
Import Qz242c Qz242e.
Import Qz2539 Qz2432 Qz243f Qz242d Qz21c5 Qz2316 Qz64.
Import Qz245a Qz2430.
Import Qz2478.
Import Qz253e Qz21b4 Qz11f8 Qzf23 Qz1c30 Qz1b19 Qz1175.
Import Qz2542 Qz1a6b Qz1ad0.
Import Qz2560.
Import Qz2598 Qz1d6c Qz1c9a.
Import Qz25a5 Qz25b7 Qz9ff Qz2435.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Import Qz20b8 Qz2097 Qz20fe Qz2218 Qz25b8 Qz22e5 Qz22e8 Qz22e9 Qz21e4 Qz113c.
Import Qzdfe Qz2313 Qz2314 Qz2477 Qz2094 Qz25b9 Qz25ba Qz25bb Qz231f Qz2315 Qz1911 Qz13ff Qz1402 Qzed6 Qzed7.
Import Qz23ea Qz23de Qz23da Qz23d9 Qz23d8 Qz23d3 Qz2245 Qz96d Qz5f Qz946 Qz63b.

Section LogCases.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).



Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb (x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Definition funds_obstruction (s d y:S) op:Prop:=
let f:=opcode_decl op in
exists ev h t r,active_child s ev /\reached frame_dispatch_call d(function_body f)h /\state_frame h=state_frame s /\
evaluate(function_body f,h)=(r,t) /\
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z v,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,v) /\state_frame y=state_frame v)) /\
((funds_failure s bs pl rows n bo arr tx log buf address msg fence first lo h f ev /\
(remaining_links s tx ->
paid_key_failure s bs pl rows n bo arr tx log buf address msg fence first lo h f ev /\
~readable_target bs tx msg fence first s ev)) \/
(funds_transfer f h t r ev /\exists pre,
evaluate(before_mark funds_mark(function_body f),h)=(None,pre) /\
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
~paid_ready bs pl rows n bo arr tx log buf msg fence first h pre ev /\
(remaining_links s tx ->~readable_target bs tx msg fence first s ev))).

Lemma located_funds_safe s d y op:
remaining_links s tx ->(forall ev,active_child s ev ->readable_target bs tx msg fence first s ev) ->
~funds_obstruction s d y op.
Proof.
intros Links Loc (ev & h & t & r & Active & _ & _ & _ & _ & Cases).
destruct Cases as[(_ & Failed)|(_ & pre & _ & _ & _ & Failed)].
- exact(proj2(Failed Links)(Loc ev Active)).
- exact(Failed Links(Loc ev Active)).
Qed.

Definition creation_writers (_:S)(op:word 8):Prop:=
(List.In(w2n op)packet_writers /\~160<=w2n op<=164) /\
~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60 \/w2n op=71).

Definition creation_tstore_left (s:S)(op:word 8):=creation_writers s op /\w2n op<>93.
Definition creation_sload_left (s:S)(op:word 8):=creation_tstore_left s op /\w2n op<>84.
Definition creation_sstore_left (s:S)(op:word 8):=creation_sload_left s op /\w2n op<>85.

Lemma creation_boundary (s t:S):
creation_pending s t (fun en op=>creation_sstore_left en op /\w2n op<>255) ->record_launch s t.
Proof.
intros (pc & op & u & Pc & Fetch & Site & Call & End & (_ & Early & Short) & Other).
destruct Other as((((((Bytes & Logs) & Accounts) & Store) & LoadNo) & Sstore) & Kill).
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes Accounts Store LoadNo Sstore Logs Kill.
unfold packet_writers in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros [Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] & J)|([] & Sw)]]]]];try (cbn[jump_byte extended_swap_byte]in *;lia).
exact(launch_outside_stack_effect op Launch Test).
Qed.

(* A return preserves all four properties. Only dispatch can break one. *)
Definition paid_record_loss (head:S) cut C G:Prop:=
creation_loss head msg bs tx fence first record_launch cut C G \/
saved_loss bs tx msg fence first head (fun s t=>record_launch s t /\creation_links s) cut C G \/
target_loss head msg bs (fun s t=>record_launch s t /\remaining_links s tx /\target_change head t msg /\
saved_callers bs tx msg fence first s /\creation_links s) cut C G \/
mark_loss head tx (fun s t=>record_launch s t /\located_target s msg bs /\
saved_callers bs tx msg fence first s /\creation_links s) cut C G.

(* The launcher proof can use all four facts at once, independently of
   which fact was lost. Keep the actual handler return or exception. *)
Local Abbreviation launch_facts:=(launcher_state bs tx msg fence first).
Definition launch_head (start x:S):Prop:=
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x /\
banked_buffer_head start x /\joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x).

Definition launch_loss (start head:S) cut (C G:S->Prop):Prop:=
exists x y,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
launch_head start x /\launch_head start y /\metered_head x /\Good x /\
launch_facts (dec_clock x) /\launch_handler (dec_clock x) y (created_residual (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo) /\
readable_head bs tx msg fence first y /\~located_target y msg bs.

Lemma launch_loss_at input ctxt s0 k lower (head:S) cut C G:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=cut ->mapped head ->reached Qz1d.entry_call start driver head ->
(forall en,reached Qz1d.entry_call start begin_generic en ->cut<=clock en ->guest_arenas en) ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->launch_head start x) ->
past_meter head cut ->
(forall x,Qzf43.driver_prefix head x ->cut<clock x ->Good x) ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
C x ->G x ->launch_head start x ->launch_facts (dec_clock x) ->launch_setup bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) /\
paid_setup bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) /\
creation_setup bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) /\
getter_bridge (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo /\
(forall y,launch_handler (dec_clock x) y (after_residual (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo) ->
launch_handler (dec_clock x) y (created_residual (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo))) ->
paid_record_loss head cut C G ->launch_loss start head cut C G.
Proof.
intros D start U P Floor M At Arena Past Credit Earlier Setup Loss.
assert(Build:forall x y,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<=clock y ->clock y<clock x ->C x ->G x ->C y ->G y ->
located_target (dec_clock x) msg bs ->remaining_links (dec_clock x) tx ->
saved_callers bs tx msg fence first (dec_clock x) ->creation_links(dec_clock x) ->
record_launch (dec_clock x) y ->~launch_facts y ->launch_loss start head cut C G).
{ intros x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch Bad.
pose proof(Past x Tr On ltac:(lia))as Pre.
pose proof(Past y (Qzf43.prefix_next head x y Tr On Run) Next Bound)as Post.
pose proof(Credit x Tr On ltac:(lia))as Meter.
pose proof(Earlier x Tr ltac:(lia))as Packet.
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Tr))as Loop.
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
assert(Arenas:forall en,reached frame_iteration(dec_clock x) begin_generic en ->guest_arenas en).
{ intros en R;apply(Arena en(reached_trans _ _ _ _ _ _ Iter R)).
pose proof(reached_exit_clock _ _ _ _ R)as Time;rewrite Run in Time;cbn[snd]in Time;lia. }
pose proof(launch_handler_loss start (dec_clock x) y bs pl rows n bo arr tx log buf address msg fence first lo
(path_mapped _ _ _ _ M (buffer_prefix_reached head x Tr)) Launch (proj1 Post) Arenas
(conj Loc(conj Marks(conj Saved Links))) Bad)as Handler.
pose proof(Setup x Tr On ltac:(lia) Cx Gx Pre (conj Loc(conj Marks(conj Saved Links))))as(Ready & PaidReady & CreateReady & Bridge & Success).
pose proof(Qz23d8.launch_switch x (dec_clock x) y bs pl rows n bo arr tx log buf address msg fence first lo
(path_mapped _ _ _ _ M (buffer_prefix_reached head x Tr)) Meter eq_refl
(Qz1207.indexed_handles_frame (dec_clock y) y _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (proj1(proj2(proj2 Post))))
Arenas Ready Handler)as Gap.
pose proof(exclude_quiet_launch input ctxt s0 k (dec_clock x) y bs tx msg fence first D Iter Gap)as Rest.
pose proof(paid_or_create_at start (dec_clock x) y bs pl rows n bo arr tx log buf address msg fence first lo
(path_mapped _ _ _ _ M (buffer_prefix_reached head x Tr)) (proj1 Post) Arenas Bad Rest)as Cases.
pose proof(actual_launch_at input ctxt s0 k lower (dec_clock x) y bs pl rows n bo arr tx log buf address msg fence first lo D U P Iter ltac:(rewrite Run;cbn[snd];lia) Arenas
(path_mapped _ _ _ _ M (buffer_prefix_reached head x Tr)) PaidReady Cases)as ActiveLaunch.
pose proof(paid_residual_at input ctxt s0 k lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D U P Iter ltac:(rewrite Run;cbn[snd];lia) PaidReady ActiveLaunch)as Paid.
pose proof(creation_gap_at (dec_clock x) y bs tx msg fence first
(path_mapped _ _ _ _ M (buffer_prefix_reached head x Tr)) Paid)as Switch.
pose proof(reached_create_loss bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) y CreateReady Switch)as Generic.
pose proof(reached_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) y
(path_mapped _ _ _ _ M (buffer_prefix_reached head x Tr)) Generic)as Sender.
pose proof(Success y (Bridge y start (proj1 Post) Bad Sender))as Created.
pose proof(readable_after_launch (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo y Created)as NewHead.
exists x,y;exact(conj Tr(conj On(conj Run(conj Next(conj Bound(conj Less(conj Cx(conj Gx(conj Cy(conj Gy
(conj Pre(conj Post(conj Meter(conj Packet(conj (conj Loc(conj Marks(conj Saved Links))) (conj Created NewHead)))))))))))))))). }
destruct Loss as[Creation|[Suspended|[Target|Mark]]].
- destruct Creation as(x & y & Tr & On & Run & Next & Bound & Less & Cx & Gx & Cy & Gy & Loc & Marks & Saved & Links & Bad & Launch).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(_ & _ & _ & Good);exact(Bad(creation_frame y (dec_clock y) eq_refl Good)).
- destruct Suspended as(x & y & rec & p & Tr & On & Run & Next & Bound & Less & Cx & Gx & Cy & Gy & Loc & Marks & Saved & (Launch & Links) & Edge & Lost).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(_ & _ & Good & _);exact(Lost(Good rec p Edge)).
- destruct Target as(x & y & ev & Tr & On & Run & Next & Bound & Less & Cx & Gx & Cy & Gy & Loc & Active & Bad & (Launch & Marks & _ & Saved & Links) & _).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(Good & _);exact(Bad(Good ev Active)).
- destruct Mark as(x & y & Tr & On & Run & Next & Bound & Less & Cx & Gx & Cy & Gy & Marks & Bad & _ & Launch & Loc & Saved & Links).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(_ & Good & _);exact(Bad Good).
Qed.

Lemma paid_mark_trace input ctxt s0 k sys lower bound head kb (G:S->Prop) dst x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start driver head ->
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
past_meter head bound ->lower<=bound ->bound<clock x ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg) ->remaining_links head tx ->
creation_links (dec_clock(initial_frames head)) ->
saved_callers bs tx msg fence first (dec_clock(initial_frames head)) ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
(forall z,Qzf43.driver_prefix head z ->clock x<=clock z ->Layout start kb z /\G z) ->
(forall z,Qzf43.driver_prefix head z ->clock x<=clock z ->Good z) ->
(forall z,G z ->transaction_fields_after_record z tx) ->
(forall v,G v ->message_warm_order v msg) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall v,G v ->exists cell dir floor packet stop,
lo=w2n packet+96 /\w2n msg+176<=w2n packet /\lo<=w2n stop /\
w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr /\w2n log+journal_bytes<=floor /\
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock v)) ->
(forall v,G v ->record_storage_context (dec_clock v) bs pl rows n bo arr tx log buf address msg fence first) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p v,reached driver head p v ->FLOOKUP(globals v)evm_key_name=Some(ValWord kb)) ->mapped head ->
(forall z,Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->clock x<=clock z ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo z /\banked_buffer_head start z /\
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock z)) ->
~readable_launcher bs tx msg fence first (dec_clock x) ->
storage_key_order bs tx ->paid_record_loss head (clock x) (Layout start kb) G /\
readable_boundary bs tx msg fence first head (clock x).
Proof.
intros D start At Sys Route Time U P Credit LeBound Lt Sponge LogStart KeyGap JournalEnd To End HeadSlot SeedMarks CreationSeed SavedSeed Prefix On States Earlier Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey M Past Fail StorageOrder.
assert(Filter:forall z out,Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->clock x<=clock z ->
evaluate(frame_iteration,dec_clock z)=(None,out) ->remaining_links (dec_clock z) tx ->
((located_target (dec_clock z) msg bs /\~located_target out msg bs) \/mark_damage (dec_clock z) out tx) ->
residual_call_damage (dec_clock z) out /\
(account_reader_step (dec_clock z) out ->call_records (dec_clock z) out tx msg) /\
(located_target (dec_clock z) msg bs ->protected_record_step (dec_clock z) out ->
call_records (dec_clock z) out tx msg /\located_target out msg bs) /\
(located_target (dec_clock z) msg bs ->~located_target out msg bs ->
root_account_damage (dec_clock z) out msg)).
{ intros z out Path Guard Bound Run MarkSeed Loss.
destruct(Past z Path Guard Bound)as(Sep & Bank & J).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head z Path))as Loop.
destruct(frame_loop_enter z Guard)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head z Path))as MapZ.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo z Sep)as Tick.
pose proof(proj1(proj1(proj1 J)))as Rt.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(consumer_arenas start z frame_loop lower M0 (Qz437.declaration_base guestAst _ s0 D) U P eq_refl Loop ltac:(lia))as Arena.
assert(Buffer:forall e,active_child (dec_clock z) e ->placed_frame_buffer (dec_clock z) e).
{ intros e Active;destruct Bank as(ev & rec & tail & root & stack & Live & _ & _ & _ & _ & Buf & _).
change(active_child z e)in Active;unfold active_child in Active;rewrite(proj1(proj1 Live))in Active;injection Active as <-;exact Buf. }
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Route(buffer_prefix_reached head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
split.
- exact(account_reader_records input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first buf address lo
D Sys SysIter U P Time Sponge MapZ Tick J Run).
- destruct(States z Path Bound)as((ws & item & items & _ & _ & _ & _ & _ & _ & Rows) & Gz).
split;[exact(protected_record_preservation input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log msg fence first buf address lo items kb
D Sys SysIter U P Time Sponge MapZ Tick J Arena
(proj1(meter_ranges z (dec_clock z) (Credit z Path Guard ltac:(lia)) eq_refl)) Buffer KeyGap JournalEnd (Orders z Gz)
(rows_frame_step z (dec_clock z) bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo items LogStart JournalEnd eq_refl Rows) SP Nib Kpl PL
(StableKey _ _ (buffer_prefix_reached head z Path))
(storage_layout_frame start z (dec_clock z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LogStart JournalEnd eq_refl (proj1(States z Path Bound)))
(Storage z Gz) (WarmOrd z Gz) MarkSeed
(fun e A=>reserved_log_transfer z (dec_clock z) bs tx msg fence first e eq_refl (proj1(proj1(Earlier z Path Bound)) e A)) Run)|].
exact(account_target_loss input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first buf address lo
D Sys SysIter U P Time Sponge MapZ Tick J Arena
(proj1(meter_ranges z (dec_clock z) (Credit z Path Guard ltac:(lia)) eq_refl)) Buffer Run). }
refine(classify_call_damage input ctxt s0 k (dec_clock z) out bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first buf address lo
D Iter MapZ Tick Rt (Orders z(proj2(States z Path Bound))) Sponge Arena
(proj1(meter_ranges z (dec_clock z) (Credit z Path Guard ltac:(lia)) eq_refl))
(fun e A=>reserved_log_transfer z (dec_clock z) bs tx msg fence first e eq_refl (proj1(proj1(Earlier z Path Bound)) e A))
(proj2(proj2(meter_ranges z (dec_clock z) (Credit z Path Guard ltac:(lia)) eq_refl))) Buffer Run Loss _).
destruct Loss as[(Before & After)|Damage].
- exact(target_unplaced input ctxt s0 k (dec_clock z) out bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first buf address lo
D Iter MapZ Tick Rt Run Before After).
- exact(damage_unpriced start (dec_clock z) out bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first buf address lo
MapZ Tick Rt Run Damage). }
assert(Restore:forall z,Qzf43.driver_prefix head z ->clock x<=clock z ->
forall mid ep,state_frame mid=state_frame(dec_clock z) ->evaluate(epilogue_call,mid)=(None,ep) ->call_records mid ep tx msg).
{ intros z Path Bound mid ep Frame Epi.
destruct(States z Path Bound)as((ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base) & Gz).
destruct(Storage z Gz)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Addr).
assert(Mid:mapped mid).
{ change(mapped(state_frame mid));rewrite Frame;exact(path_mapped _ _ _ _ M (buffer_prefix_reached head z Path)). }
assert(Live:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo z).
{ exists prior;split;[exists rn,items;exact Data|exact Base]. }
exact(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mid
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo z mid Frame Live)
LogStart JournalEnd ltac:(change(2701132496<=w2n bs)in Sponge;lia) Addr Epi). }
assert(Boundary:forall z out,Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->clock x<=clock z ->
evaluate(frame_iteration,dec_clock z)=(None,out) ->enters_loop frame_guard out=true ->clock x<=clock out ->
remaining_record_damage (dec_clock z) out ->record_pop (dec_clock z) out tx msg bs \/record_launch (dec_clock z) out).
{ intros z out Path Guard Cut Run Next TimeOut.
destruct(Past out (Qzf43.prefix_next head z out Path Guard Run) Next TimeOut)as(_ & _ & J).
apply(record_boundary (dec_clock z) out tx msg bs (path_mapped _ _ _ _ M (buffer_prefix_reached head z Path)) Run Next (Restore z Path Cut)).
- destruct J as(_ & (ev & rec & aa & ak & Fr & Lo & Gap & Stack & _) & _).
exists ev,rec;exact(conj Fr(conj Lo(conj Gap Stack))).
- destruct(proj1(proj1(proj1 J)))as(hp & old & fresh & warm & Hp & _ & Cap & _ & T & F & A & B & _).
exists hp;split;[exact Hp|split;[exact Cap|split;lia]]. }
assert(BothLoss:forall z out,Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->clock x<=clock z ->
evaluate(frame_iteration,dec_clock z)=(None,out) ->enters_loop frame_guard out=true ->clock x<=clock out ->
readable_launcher bs tx msg fence first (dec_clock z) ->
((saved_callers bs tx msg fence first (dec_clock z) /\
(saved_callers bs tx msg fence first(dec_clock out) ->remaining_links out tx ->located_target out msg bs ->creation_links (dec_clock out) ->False)) \/
~readable_launcher bs tx msg fence first out) ->
remaining_record_damage (dec_clock z) out ->record_launch (dec_clock z) out).
{ intros z out Path Guard Bound Run Next TimeOut Live Loss Dmg.
pose proof Live as(Located & Links & _ & Matched).
destruct(Boundary z out Path Guard Bound Run Next TimeOut Dmg)as[Pop|Launch];[exfalso|exact Launch].
destruct(Past z Path Guard Bound)as(Sep & Bank & J).
destruct(States z Path Bound)as((ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base) & Gz).
destruct(Storage z Gz)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Addr).
destruct(PopState z Gz)as(cell & dir & floor & packet & stop & Len & Fit & _ & Output & Array & Height & Gpre).
assert(LiveZ:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo z).
{ exists prior;split;[exists rn,items;exact Data|exact Base]. }
rewrite Len in Sep,LiveZ.
apply(creation_matches _ Matched).
destruct(frame_loop_enter z Guard)as(w & Enter & Pos & Cl).
pose proof(reached_trans _ _ _ _ _ _ Route(buffer_prefix_reached head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
refine(saved_finish_creation input ctxt s0 k lower sys head (dec_clock z) out
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D M0 (Qz437.declaration_base guestAst _ s0 D) Sys SysIter U P Time PL LogStart JournalEnd
Output Array Height SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Route) StorageOrder
(selected_buffer start z (dec_clock z) eq_refl ltac:(change(clock z-1<=clock z);lia) Bank)
Located _).
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 J)))as(hp & old & fresh & warm & Hp & _ & Cap & _ & T & F & A & B & _);change(w2n hp<=scratchStart)in Cap;lia. }
assert(Placed:driver_stack_placed out).
{ destruct(Past out (Qzf43.prefix_next head z out Path Guard Run) Next TimeOut)
as(_ & _ & _ & (ev & rec & aa & ak & Fr & Lo & Gap & Stack & _) & _).
exists ev,rec;exact(conj Fr(conj Lo(conj Gap Stack))). }
destruct Loss as[(Saved & Lost)|Lost].
- exact(saved_pop_cases bs pl rows n bo arr tx log buf address msg fence first start head z out cell dir floor packet stop
(path_mapped _ _ _ _ M (buffer_prefix_reached head z Path)) Gpre LiveZ Fit LogStart JournalEnd
ltac:(change(2701132496<=w2n bs)in Sponge;lia) Addr PlFence BoFence Sep Bank J Links Limit Placed Matched Saved Lost Pop).
- exact(readable_pop_cases bs pl rows n bo arr tx log buf address msg fence first start head z out cell dir floor packet stop
(path_mapped _ _ _ _ M (buffer_prefix_reached head z Path)) Gpre LiveZ Fit LogStart JournalEnd
ltac:(change(2701132496<=w2n bs)in Sponge;lia) Addr PlFence BoFence Sep Bank J Links Limit Placed Live Lost Pop). }
split.
2:{ intros z out Path Guard Bound Run Next TimeOut Live Lost.
exact(BothLoss z out Path Guard Bound Run Next TimeOut Live (or_intror Lost)). }
assert(AtLoss:forall z out,Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->clock x<=clock z ->
evaluate(frame_iteration,dec_clock z)=(None,out) ->enters_loop frame_guard out=true ->clock x<=clock out ->
located_target (dec_clock z) msg bs ->remaining_links (dec_clock z) tx ->saved_callers bs tx msg fence first (dec_clock z) ->
creation_links (dec_clock z) ->
(saved_callers bs tx msg fence first(dec_clock out) ->remaining_links out tx ->located_target out msg bs ->creation_links (dec_clock out) ->False) ->
remaining_record_damage (dec_clock z) out ->
record_launch (dec_clock z) out).
{ intros z out Path Guard Bound Run Next TimeOut Located Links Saved Matched Lost.
exact(BothLoss z out Path Guard Bound Run Next TimeOut
(readable_old bs tx msg fence first (dec_clock z)(conj Located(conj Links(conj Saved Matched))))
(or_introl(conj Saved Lost))). }
unfold paid_record_loss.
refine(first_paid_loss head msg bs tx _ _ _ _ (clock x) (Layout start kb) G pl rows n bo arr log (BuilderKeyBuffer buf) fence first
CreationSeed SavedSeed (located_seed head msg bs dst HeadSlot To End) SeedMarks States _ _ _ _ _ x Prefix On (N.le_refl _) _).
- intros z Path _ Bound.
destruct(proj1(States z Path Bound))as(ws & item & L & _ & _ & _ & _ & _ & _ & prior &
(rn & _ & _ & _ & _ & Runtime & _) & _);exact Runtime.
- intros z out Path Guard Cut Run Next TimeOut Before Links Saved Matched After.
destruct(Filter z out Path Guard Cut Run Links (or_introl(conj Before After)))as(A & Records & Self & B).
split.
+ refine(AtLoss z out Path Guard Cut Run Next TimeOut Before Links Saved Matched (fun _ _ H _=>After H) _).
apply remaining_record_cases;[exact(other_target_damage _ _ tx msg A (B Before After) Records)|].
intro Hit;exact(After(proj2(Self Before Hit))).
+ split;[exact Links|split;[|exact(conj Saved Matched)]];apply NNPP;intro Stable;apply After;intros ev Active.
exact(root_target_location head out ev msg bs dst To End Stable Active).
- intros z out Path Guard Bound Run Next TimeOut Loc Links Saved Matched Lost Damage.
destruct(Filter z out Path Guard Bound Run Links (or_intror Damage))as(A & B & Self & _).
split;[|exact(conj Loc(conj Saved Matched))].
assert(Dmg:remaining_record_damage (dec_clock z) out).
{ apply remaining_record_cases;[split;[exact A|intro Hit;exact(Lost(proj2(B Hit)Links))]|].
intro Hit;exact(Lost(proj2(proj1(Self Loc Hit))Links)). }
refine(AtLoss z out Path Guard Bound Run Next TimeOut Loc Links Saved Matched (fun _ L _ _=>Lost L) Dmg).
- intros z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched Bad.
split;[|exact Matched].
destruct(Past z Path Guard Bound)as(Sep & Bank & J).
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo z Sep)as Live.
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head z Path))as Loop.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(consumer_arenas start z frame_loop lower M0 (Qz437.declaration_base guestAst _ s0 D) U P eq_refl Loop ltac:(lia))as Arena.
destruct(source_work_total statement_steps frame_iteration (dec_clock z))as(j & W).
enough(Pending:saved_pending (dec_clock z) out j saved_destruct_left).
{ destruct(saved_boundary _ _ _ Pending)as[Finish|Launch];[|exact Launch].
exact(AtLoss z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched (fun Ok _ _ _=>Bad Ok)
(ex_intro _ j(conj W(or_introl Finish)))). }
destruct(frame_loop_enter z Guard)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(reached_trans _ _ _ _ _ _ Route(buffer_prefix_reached head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
pose proof(Qzf43.prefix_next head z out Path Guard Run)as Follow.
pose proof(proj2(proj2(Past out Follow Next TimeOut)))as Jout.
pose proof(storage_layout_frame start z (dec_clock z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LogStart JournalEnd eq_refl (proj1(States z Path Bound)))as LayoutZ.
pose proof(selected_buffer start z (dec_clock z) eq_refl ltac:(change(clock z-1<=clock z);lia) Bank)as BankZ.
pose proof(proj2(States z Path Bound))as Gz.
refine(saved_after_destruct input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time Sponge Loc Marks (conj (WarmOrd z Gz) (Orders z Gz))
(fun e A=>reserved_log_transfer z (dec_clock z) bs tx msg fence first e eq_refl (proj1(proj1(Earlier z Path Bound)) e A))
LogStart JournalEnd LayoutZ Jout Live BankZ J Saved Bad _).
refine(saved_after_log start (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo j
M0 Iter Arena (fun e A=>reserved_log_transfer z (dec_clock z) bs tx msg fence first e eq_refl (proj1(proj1(Earlier z Path Bound)) e A))
Live BankZ (fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Saved Bad _).
refine(saved_after_sstore input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time SP Nib KeyGap Loc Marks (Storage z Gz)
LogStart JournalEnd (StableKey _ _ (buffer_prefix_reached head z Path)) Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Saved Bad _).
refine(saved_after_sload input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time SP Nib KeyGap Loc Marks (WarmOrd z Gz) (Storage z Gz)
LogStart JournalEnd (Orders z Gz) (StableKey _ _ (buffer_prefix_reached head z Path)) Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Saved Bad _).
refine(saved_after_self input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo j
D Sys SysIter U P Time Sponge Loc Jout Live BankZ J Saved Bad _).
refine(saved_after_tstore input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time LogStart JournalEnd (Orders z(proj2(States z Path Bound)))
(StableKey _ _ (buffer_prefix_reached head z Path)) Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Saved Bad _).
refine(saved_after_extcopy input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo j
D Sys SysIter U P Time Sponge LogStart JournalEnd KeyGap Live
BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Saved Bad _).
refine(saved_after_accounts input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys SysIter U P Time Sponge LogStart JournalEnd KeyGap Live
BankZ J
LayoutZ Saved Bad _).
exact(saved_after_range input ctxt s0 k (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo j
D (path_mapped _ _ _ _ M0 Loop) Iter Live
BankZ
Arena Run W Saved Bad Sponge
(fun en Eq=>proj2(proj2(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)))).
- intros z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched Bad.
destruct(source_work_total statement_steps frame_iteration (dec_clock z))as(j & W).
destruct(Past z Path Guard Bound)as(Sep & Bank & J).
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo z Sep)as Live.
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head z Path))as Loop.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(consumer_arenas start z frame_loop lower M0 (Qz437.declaration_base guestAst _ s0 D) U P eq_refl Loop ltac:(lia))as Arena.
destruct(creation_after_short start (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo j
(path_mapped _ _ _ _ M (buffer_prefix_reached head z Path))
(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo z
(proj1(Past z Path Guard Bound))) Run W Matched Bad)as[Finish|Dispatch].
2:{ destruct(frame_loop_enter z Guard)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(selected_buffer start z (dec_clock z) eq_refl ltac:(change(clock z-1<=clock z);lia) Bank)as BankZ.
pose proof(reached_trans _ _ _ _ _ _ Route(buffer_prefix_reached head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
apply creation_boundary.
pose proof(Qzf43.prefix_next head z out Path Guard Run)as Follow.
pose proof(proj2(proj2(Past out Follow Next TimeOut)))as Jout.
pose proof(storage_layout_frame start z (dec_clock z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LogStart JournalEnd eq_refl (proj1(States z Path Bound)))as LayoutZ.
pose proof(proj2(States z Path Bound))as Gz.
refine(creation_after_destruct input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb creation_sstore_left
D Sys SysIter U P Time Sponge Loc Marks (conj (WarmOrd z Gz) (Orders z Gz))
(fun e A=>reserved_log_transfer z (dec_clock z) bs tx msg fence first e eq_refl (proj1(proj1(Earlier z Path Bound)) e A))
LogStart JournalEnd LayoutZ Jout Live BankZ J Matched Bad _).
refine(creation_after_sstore input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb creation_sload_left
D Sys SysIter U P Time SP Nib KeyGap Loc Marks (Storage z Gz)
LogStart JournalEnd (StableKey _ _ (buffer_prefix_reached head z Path)) Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Matched Bad _).
refine(creation_after_sload input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb creation_tstore_left
D Sys SysIter U P Time SP Nib KeyGap Loc Marks (WarmOrd z Gz) (Storage z Gz)
LogStart JournalEnd (Orders z Gz) (StableKey _ _ (buffer_prefix_reached head z Path)) Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Matched Bad _).
refine(creation_after_tstore input ctxt s0 k sys lower (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo kb creation_writers
D Sys SysIter U P Time LogStart JournalEnd (Orders z(proj2(States z Path Bound)))
(StableKey _ _ (buffer_prefix_reached head z Path)) Kpl PL LayoutZ Jout Live BankZ J
(fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Matched Bad _).
refine(creation_after_query input ctxt s0 k sys (dec_clock z) out lower bs pl rows n bo arr tx log buf address msg fence first lo
(fun _ op=>List.In(w2n op)packet_writers /\~160<=w2n op<=164)
D (fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Loc
Sys SysIter U P Time Sponge LogStart JournalEnd KeyGap Live BankZ J Matched Bad _).
refine(creation_after_log start (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo
(fun _ op=>List.In(w2n op)packet_writers)
M0 Iter Arena (fun e A=>reserved_log_transfer z (dec_clock z) bs tx msg fence first e eq_refl (proj1(proj1(Earlier z Path Bound)) e A))
Live BankZ (fun en Eq=>proj1(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq)) Matched Bad _).
exact(creation_after_readers input ctxt s0 k (dec_clock z) out bs pl rows n bo arr tx log buf address msg fence first lo
D (path_mapped _ _ _ _ M0 Loop) Live Iter BankZ Arena Sponge
(fun en Eq=>proj2(proj2(meter_ranges z en (Credit z Path Guard ltac:(lia)) Eq))) Matched Bad Dispatch). }
exact(AtLoss z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched (fun _ _ _ Ok=>Bad Ok)
(ex_intro _ j(conj W(or_introl Finish)))).
- intros(Loc & Links & Saved & Matched);apply Fail;apply readable_old.
exact(conj Loc(conj (mark_links_data x (dec_clock x) tx eq_refl eq_refl eq_refl Links)(conj Saved Matched))).
Qed.

(* For a post-CREATE loss, the failing handler itself must lose the
   readable packet, even when the dispatcher catches its exception. *)
Definition readable_launch_failure (start head:S) hi cut:Prop:=
exists x y,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\clock y<clock x /\clock x<=hi /\
launch_head start x /\launch_head start y /\
readable_launcher bs tx msg fence first (dec_clock x) /\~readable_launcher bs tx msg fence first y /\
launch_handler (dec_clock x) y (readable_creation_only bs tx msg fence first).

Lemma readable_launch_at input ctxt s0 k sys lower kb head hi cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
(forall en,reached Qz1d.entry_call start frame_loop en ->cut<=clock en ->guest_arenas en) ->
past_meter head cut ->
(forall z,Qzf43.driver_prefix head z ->cut<clock z ->
transaction_fields_after_record z tx /\
log_ready z bs tx msg fence first /\Layout start kb z) ->
(forall z,Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->cut<=clock z ->launch_head start z) ->
readable_writer_loss bs tx msg fence first head hi cut ->readable_launch_failure start head hi cut.
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Earlier Past (x & y & pc & op & u & Path & On & Run & Next & Low & Less & High & Old & Bad &
Pc & Fetch & Site & Call & End & Long & Bytes).
pose proof(Past x Path On ltac:(lia))as Pre.
pose proof(Past y (Qzf43.prefix_next head x y Path On Run) Next Low)as Post.
exists x,y;refine(conj Path(conj On(conj Run(conj Next(conj Low(conj Less(conj High
(conj Pre(conj Post(conj Old(conj Bad _))))))))))).
refine(readable_paid_step input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb x y
D Sys Route U P Time Floor Before After Key Arena Credit Earlier Path On Run Low Less Pre Post Old Bad _).
apply creation_boundary.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long _)))))).
clear - Bytes.
unfold creation_sstore_left,creation_sload_left,creation_tstore_left,creation_writers,packet_writers.
cbn[List.In]in Bytes|-*;lia.
Qed.

Lemma paid_launch_between input ctxt s0 k sys lower kb head x C G:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
(forall en,reached Qz1d.entry_call start frame_loop en ->clock x<=clock en ->guest_arenas en) ->past_meter head (clock x) ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
~readable_launcher bs tx msg fence first (dec_clock x) ->
mapped head ->readable_boundary bs tx msg fence first head (clock x) ->
(forall z,Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->clock x<=clock z ->launch_head start z) ->
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p v,reached driver head p v ->FLOOKUP(globals v)evm_key_name=Some(ValWord kb)) ->
(forall z,Qzf43.driver_prefix head z ->clock x<clock z ->
transaction_fields_after_record z tx /\log_ready z bs tx msg fence first /\Layout start kb z) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
(forall z,Qzf43.driver_prefix head z ->clock x<clock z ->
message_warm_order z msg /\record_storage_context (dec_clock z) bs pl rows n bo arr tx log buf address msg fence first) ->
launch_loss start head (clock x) C G ->storage_key_order bs tx ->False.
Proof.
intros D start Root Sponge Arena MeterPast Path On Fail Map Boundary Past Sys Route U P Time Before After Key Kpl PL Stable Earlier SP Nib Storage (z & out & Pz & Guard & Run & Next & Bound & Less & Cz & Gz & Co & Go &
Hz & Ho & Meter & GoodZ & Facts & Handler & Ready & Bad).
intro Order.
enough(readable_launch_failure start head (clock out) (clock x))as Later.
{ destruct Later as(u & v & Tr & Enter & Step & _ & Low & Drop & _ & Pre & Post & Old & Lost & Launch).
exact(readable_creation_step input ctxt s0 k sys head (clock x) lower bs pl rows n bo arr tx log buf address msg fence first lo kb u v
D Sys Route U P Time Sponge Before After Key Arena MeterPast Earlier Tr Enter Step Low Drop Pre Post Old Lost Order Launch). }
refine(readable_launch_at input ctxt s0 k sys lower kb head (clock out) (clock x) D Sys Route U P Time Sponge Before After Key Arena MeterPast Earlier Past _).
refine(writer_loss_at bs tx msg fence first input ctxt s0 k sys head (clock x) (clock out) lower pl rows n bo arr log buf address lo kb
D Sys Route U P Time Sponge Before After Key Arena MeterPast Past Kpl PL Stable Earlier SP Nib Storage _).
refine(dispatch_loss_at bs tx msg fence first head (clock out) (clock x) Map Boundary input ctxt s0 k pl rows n bo arr log buf address lo D Root Sponge Arena MeterPast Past _).
refine(readable_loss_between bs tx msg fence first head out x
(Qzf43.prefix_next head z out Pz Guard Run) Path Bound On Ready _).
exact Fail.
Qed.

Definition cleanup_packet_loss (head:S) cut (C G:S->Prop):Prop:=
exists x y j,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\C x /\G x /\C y /\G y /\packet_loss_shape y /\Good(dec_clock x) /\~Good y /\
source_work statement_steps frame_iteration(dec_clock x)=Some j /\
cleanup_step(dec_clock x)y j /\readable_launcher bs tx msg fence first x.

Definition log_loss_between (head:S) cut (C G:S->Prop)(R:S->word 8->Prop):Prop:=
exists x y j,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\C x /\G x /\C y /\G y /\packet_loss_shape y /\Good(dec_clock x) /\~Good y /\
source_work statement_steps frame_iteration(dec_clock x)=Some j /\
((cleanup_step(dec_clock x)y j /\readable_launcher bs tx msg fence first x) \/ ~cleanup_step(dec_clock x)y j /\exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
R (dec_clock x) b /\
readable_launcher bs tx msg fence first (dec_clock x) /\
w2n b<>255 /\
~(w2n b=240 \/w2n b=245) /\
w2n b<>85 /\ w2n b<>84 /\ w2n b<>71 /\ (w2n b<>244 /\w2n b<>250) /\
~(w2n b=241 \/w2n b=242)).


Lemma loss_between input ctxt s0 k sys head lower bound cut final kb (G:S->Prop) R dst:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
reached Qz1d.entry_call start driver head ->lower<=bound ->bound<cut ->final<=cut ->past_meter head bound ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->bound<clock x ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x /\banked_buffer_head start x /\
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)) ->
(forall x,Qzf43.driver_prefix head x ->cut<=clock x ->Layout start kb x /\G x) ->
(forall x,Qzf43.driver_prefix head x ->cut<clock x ->Good x) ->
(forall x,G x ->transaction_fields_after_record x tx) ->
(forall v,G v ->message_warm_order v msg) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall v,G v ->exists cell dir floor packet stop,
lo=w2n packet+96 /\w2n msg+176<=w2n packet /\lo<=w2n stop /\
w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr /\w2n log+journal_bytes<=floor /\
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock v)) ->
(forall v,G v ->record_storage_context (dec_clock v) bs pl rows n bo arr tx log buf address msg fence first) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p v,reached driver head p v ->FLOOKUP(globals v)evm_key_name=Some(ValWord kb)) ->
gas_cell head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg) ->remaining_links head tx ->
creation_links (dec_clock(initial_frames head)) ->
saved_callers bs tx msg fence first (dec_clock(initial_frames head)) ->
storage_key_order bs tx ->
log_remaining bs pl rows n bo arr tx log buf address msg fence first lo head cut (Layout start kb) R ->
(forall z,Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->cut<clock z ->
readable_launcher bs tx msg fence first z) /\
log_loss_between head final (Layout start kb) G R.
Proof.
intros D start U P Sys Path Time Sponge KeyGap At LeBound EarlyClock Bound Credit Before After Past States Earlier Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed Order (x & y & j & Trace & On & Iter & Next & End & Cx & Old & Bad & Rest).
pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
pose proof(proj2(States x Trace ltac:(lia)))as Gx.
assert(TxOrder:transaction_fields_after_record (dec_clock x) tx)by exact(Orders x Gx).
destruct(States y (Qzf43.prefix_next head x y Trace On Iter) End)as(Cy & Gy).
pose proof(loss_shape bs pl rows n bo arr tx log buf address msg fence first lo start y kb Cy Bad)as Shape.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Ready:forall pre,Qzf43.driver_prefix head pre ->enters_loop frame_guard pre=true ->cut<clock pre ->readable_launcher bs tx msg fence first (dec_clock pre)).
{ intros pre TracePre OnPre CutPre;apply NNPP;intro Paid.
destruct(paid_mark_trace input ctxt s0 k sys lower bound head kb G dst pre D At Sys Path Time U P Credit LeBound ltac:(lia) Sponge Before KeyGap After ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed TracePre OnPre
(fun z Pz BoundZ=>States z Pz ltac:(lia)) (fun z Pz BoundZ=>Earlier z Pz ltac:(lia)) Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey (path_mapped _ _ _ _ M At)
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia)) Paid Order)as(TraceLoss & Boundary).
refine(paid_launch_between input ctxt s0 k sys lower kb head pre (Layout start kb) G D At Sponge
(fun en PathEn BoundEn=>consumer_arenas start en frame_loop lower M (Qz437.declaration_base guestAst _ s0 D) U P eq_refl PathEn ltac:(lia))
(fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia)) TracePre OnPre Paid (path_mapped _ _ _ _ M At) Boundary
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia)) Sys Path U P Time Before After KeyGap Kpl PL StableKey
(fun z Pz BoundZ=>conj (Orders z (proj2(States z Pz ltac:(lia))))
(conj (proj1(proj1(Earlier z Pz ltac:(lia)))) (proj1(States z Pz ltac:(lia))))) SP Nib
(fun z Pz BoundZ=>conj (WarmOrd z (proj2(States z Pz ltac:(lia))))
(Storage z (proj2(States z Pz ltac:(lia))))) _ Order).
apply(launch_loss_at input ctxt s0 k lower head (clock pre) (Layout start kb) G D U P ltac:(lia) (path_mapped _ _ _ _ M At) At
(fun en PathEn BoundEn=>generic_arenas input ctxt s0 k lower en D U P PathEn ltac:(lia))
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))
(fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia))
(fun z Pz BoundZ=>Earlier z Pz ltac:(lia))).
- intros z Pz GuardZ BoundZ LayoutZ Gz (Separated & Banked & JointZ) OldZ.
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head z Pz))as SL.
destruct(frame_loop_enter z GuardZ)as(wz & EnterZ & PosZ & ClZ).
pose proof(reached_child _ _ _ _ _ _ SL(while_body_run _ _ _ wz EnterZ PosZ ClZ))as SI.
split.
+ exact(reached_launch_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(consumer_arenas start z frame_loop lower M (Qz437.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Sys SL) ltac:(lia)) LayoutZ Separated Banked JointZ (Orders z Gz) OldZ
(proj1(proj1(Earlier z Pz ltac:(lia))))).
+ split.
* exact(reached_paid_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(consumer_arenas start z frame_loop lower M (Qz437.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Sys SL) ltac:(lia)) LayoutZ Separated Banked JointZ (Orders z Gz) OldZ
(proj1(proj1(Earlier z Pz ltac:(lia)))) (fun h Eq=>proj1(meter_ranges z h (Credit z Pz GuardZ ltac:(lia)) Eq))).
* split.
-- exact(reached_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(consumer_arenas start z frame_loop lower M (Qz437.declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Sys SL) ltac:(lia)) LayoutZ Separated Banked JointZ (Orders z Gz) OldZ
(proj1(proj1(Earlier z Pz ltac:(lia))))).
-- split.
2:{ intros yy;exact(successful_handler (dec_clock z) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb yy D Sys SI U P Time Sponge
(storage_layout_frame start z (dec_clock z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)
Order Before After). }
exact(getter_bridge_at (dec_clock z) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb D Sys SI U P Time Sponge Order Before After
(storage_layout_frame start z (dec_clock z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)).
- exact TraceLoss. }
split.
{ intros z Pz Onz Tz;exact(readable_same bs tx msg fence first (dec_clock z) z eq_refl (Ready z Pz Onz Tz)). }
pose proof(Ready x Trace On ltac:(lia))as ReadyAtLoss.
exists x,y,j;refine(conj Trace(conj On(conj Iter(conj Next(conj (N.le_trans _ _ _ Bound End)
(conj Cx(conj Gx(conj Cy(conj Gy(conj Shape(conj Old(conj Bad _)))))))))))).
destruct Rest as(W & [Clean|(NC & pc & b & Pc & Fetch & Other)]);split;try exact W;[|right;split;[exact NC|]].
{ left;split;[exact Clean|exact(readable_same bs tx msg fence first (dec_clock x) x eq_refl ReadyAtLoss)]. }
exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact Other|]]].

assert(Loop:reached Qz1d.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Trace)).
destruct(frame_loop_enter x On)as(w & Guard & Pos & Cl).
assert(ReachedIter:reached Qz1d.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Guard Pos Cl)).
pose proof(path_mapped _ _ _ _ M ReachedIter)as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)ReachedIter Iter W NC Pc)as Site.

destruct(frame_iteration_split(dec_clock x)y j(proj1 Mx)Iter W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & Last & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)(reached_root _ _) Iter W NC Pc)as LocalSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalSite Iter Call)as Tick.
destruct(Past x Trace On ltac:(lia))as(Sep0 & (e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) & Joint).
pose proof(consumer_arenas start x frame_loop lower M (Qz437.declaration_base guestAst _ s0 D) U P eq_refl Loop ltac:(lia))as Arena.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(proj1(proj2(proj1 Xs)))as(base & cap & top & _ & _ & Top & TR & _).
assert(LayoutTick:Layout start kb (dec_clock x))by
exact(storage_layout_frame start x (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(active_child x ev)in Ev;unfold active_child in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold active_child in E',Ev;rewrite Ev in E';now injection E').
subst child.
set(Fail:=fun pre=>~quiet_prefix_ok(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
assert(Reject:forall pre,rejection_tail pre y ev ->Fail pre).
{ intros pre Tail Ok;apply Bad.
exact(reject_log_step (dec_clock x) pre ev bs pl rows n bo arr tx log buf address msg fence first lo
start y root stack rec tail l kb Before After Nest Xs (CR ev rec tail(conj Ev(conj Cur Spill)))
LayoutTick Old Tail Ok).
}
assert(Catch:forall pre t z v exn,rejection_tail pre t ev ->mapped t ->state_frame z=state_frame t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,v) ->state_frame y=state_frame v ->Fail pre).
{ intros pre t z v exn Rt Mt Z Err CallErr Y Ok;apply Bad.
exact(protected_log_step (dec_clock x) pre ev bs pl rows n bo arr tx log buf address msg fence first lo
start y root stack rec tail l kb Before After Nest Xs (CR ev rec tail(conj Ev(conj Cur Spill)))
LayoutTick Old
(after_refund_packet (dec_clock x) pre t y ev bs pl rows n bo arr tx log buf address msg fence first lo Before After Rt
(caught_packet_tail (dec_clock x) t y z v ev bs pl rows n bo arr tx log buf address msg fence first lo exn Before After Mt Z Err CallErr Y)) Ok).
}
pose proof(proj1 Linked)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Trace))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Guard Pos Cl))as SysIter.
split;[exact ReadyAtLoss|].
split.
{ intro Kind.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
unfold w2w in Fetch;rewrite Kind in Fetch.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Sub.
assert(Bal:bal_inv en root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak en).
{ apply(bal_inv_frame en (dec_clock x) en root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
msg fence first aa ak eq_refl).
exact(conj Nest(conj(conj Xs(conj(CR ev rec tail(conj Ev(conj Cur Spill)))(fun _ _=>eq_refl)))
(conj(conj(proj1(proj1 Xs))Linked)Ix))). }
refine(destruct_packet_closed en u bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys lower D Sys Sub U P Time Sponge (conj (WarmOrd x Gx) TxOrder) Before After
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) en eq_refl Old)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx)
root stack ev rec tail l aa ak Bal Fetch Call (readable_same bs tx msg fence first (dec_clock x) en eq_refl ReadyAtLoss) _).
intro GoodU;exact(Bad(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo u y Last GoodU)). }
split.
{ intro Kind.
destruct(Past x Trace On ltac:(lia))as(SepX & BankX & LiveX).
pose proof(reached_readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower x kb D U P Sys SysIter Time Sponge KeyGap Before After Arena Cx SepX BankX LiveX
(Orders x Gx) ReadyAtLoss (proj1(proj1(Earlier x Trace ltac:(lia)))))as Setup.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ SysIter LocalSite))as BoundSite.
refine(creation_terminal_at bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x)
(frame_call_state(before_selection(dec_clock x))pc) y (w2n b) input ctxt s0 k kb root stack ev rec tail l sys lower
D Sys (reached_trans _ _ _ _ _ _ SysIter LocalSite) U P Time (N.le_trans _ _ _ Time BoundSite) eq_refl Sponge Order KeyGap Mx Before After Nest Xs (CR ev rec tail(conj Ev(conj Cur Spill))) LayoutTick Old Bad _).
exact(creation_log_dispatch bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x)
(frame_call_state(before_selection(dec_clock x))pc) u y b pc sys input ctxt s0 k lower kb root stack ev rec tail l
D Site Sys SysIter Time eq_refl U P (N.le_trans _ _ _ Time BoundSite) Sponge Order ReadyAtLoss Mx Kind Fetch Call Last Setup LocalSite eq_refl
Before After Nest Xs (CR ev rec tail(conj Ev(conj Cur Spill))) LayoutTick Old Bad Shape). }
split.
{ intro Kind;apply Bad.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
unfold w2w in Fetch;rewrite Kind in Fetch.
destruct(Storage x Gx)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AddressBound).
destruct(PopState x Gx)as(cell & dir & floor & packet & stop & Len & Fit & LimitStop & Out & Arr & Low & State).
refine(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo u y Last _).
exact(readable_sstore_log input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M (Qz437.declaration_base guestAst _ s0 D) U P Sys (reached_trans _ _ _ _ _ _ SysIter LocalSite) Time
Nest (xinv_data(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)
(reserved_chain_mg(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (CR ev rec tail(conj Ev(conj Cur Spill))))
(proj1(meter_ranges x en (Credit x Trace On ltac:(lia)) eq_refl))
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl Joint0)
SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path) (ex_intro _ driver Path) PL Before After Out Arr Low KeyGap Kpl Fetch Call
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock x) en eq_refl State)
(StableKey _ _ (buffer_prefix_reached head x Trace))
AddressBound ltac:(lia) LimitStop
(readable_same bs tx msg fence first (dec_clock x) en eq_refl ReadyAtLoss)
(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Cx)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) en eq_refl Old)). }
split.
{ intro Kind;apply Bad.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
unfold w2w in Fetch;rewrite Kind in Fetch.
destruct(PopState x Gx)as(cell & dir & floor & packet & stop & _ & _ & _ & Out & Arr & Low & State).
refine(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo u y Last _).
exact(readable_sload_log input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M (Qz437.declaration_base guestAst _ s0 D) U P Sys (reached_trans _ _ _ _ _ _ SysIter LocalSite) Time
Nest (xinv_data(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)
(reserved_chain_mg(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (CR ev rec tail(conj Ev(conj Cur Spill))))
(proj1(meter_ranges x en (Credit x Trace On ltac:(lia)) eq_refl))
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl Joint0)
SP Nib (ex_intro _ driver Path) PL Before After ltac:(lia) Arr ltac:(lia) KeyGap Kpl Fetch Call
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock x) en eq_refl State)
(StableKey _ _ (buffer_prefix_reached head x Trace))
(readable_same bs tx msg fence first (dec_clock x) en eq_refl ReadyAtLoss)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) en eq_refl Old)
(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Cx)). }
split.
{ intro Kind;apply Bad.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(SameRec:rec0=rec).
{ rewrite Cur in R';now injection R'. }
subst rec0.
refine(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo u y Last _).
refine(readable_log_self input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb root stack ev rec tail l aa ak
D Sys (reached_trans _ _ _ _ _ _ SysIter LocalSite) U P Time Sponge _ Before After
(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Cx)
Nest (xinv_data(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)
(reserved_chain_mg(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl (CR ev rec tail(conj Ev(conj Cur Spill))))
Lo (proj2(indexed_stack_transfer (dec_clock x) en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first eq_refl (conj(proj1 Live) Ix)))
(proj2(linked_frame_transfer (dec_clock x) en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak eq_refl (conj(proj1 Live) Linked)))
Fetch Call (readable_same bs tx msg fence first (dec_clock x) en eq_refl ReadyAtLoss)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) en eq_refl Old)).
apply(transaction_field_floor_frame (dec_clock x) en tx TxOrder);intros;reflexivity. }
split.
2:{ intro Op.
enough(funds_obstruction (dec_clock x) (frame_call_state(before_selection(dec_clock x))pc) y (w2n b))as Paid.
{ exact(located_funds_safe (dec_clock x) (frame_call_state(before_selection(dec_clock x))pc) y (w2n b)
(proj1(proj2 ReadyAtLoss))(proj1 ReadyAtLoss) Paid). }
pose proof(funds_dispatch (frame_call_state(before_selection(dec_clock x))pc) u y (w2n b) j' ev Fail Op Mx Fetch Call W' Last Reject Catch)as Dispatch.
destruct Dispatch as(h & t & r & Local & Entry & Run & Out & Cases).
exists ev,h,t,r;refine(conj Ev(conj Local(conj Entry(conj Run(conj _ _))))).
- destruct Out as[Val|(ex & z & E & Z & Lz & V)];[now left|right;exists ex,z,u;auto].
- assert(K:opcode_decl(w2n b)=guestFn_op_call \/opcode_decl(w2n b)=guestFn_op_callcode)
by(destruct Op as[->| ->];[now left|now right]).
pose proof(paid_lookup (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
h (opcode_decl(w2n b)) ev lower kb D Sys (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ SysIter LocalSite) Local)
U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(reduce_paid_price (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
h (w2n b) ev Op Entry Arena (ex_intro _ aa(ex_intro _ ak Linked)) (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Local)) Before After Safe)as Reduce.
pose proof(paid_accounts_only (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (w2n b) ev lower D Sys
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ SysIter LocalSite) Local)
U P Time Sponge Order Op (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Local))
Entry Arena (ex_intro _ aa(ex_intro _ ak Linked)) Ix)as Accounts.
pose proof(reduce_paid_getter (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl(w2n b)) ev lower kb D Sys
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ SysIter LocalSite) Local)
U P Time Sponge Order Before After LayoutTick)as Get.
pose proof(no_paid_alive (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl(w2n b)) ev lower kb D Sys
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ SysIter LocalSite) Local)
U P Time Sponge Order Before After LayoutTick)as NoAlive.
assert(Mh:mapped h)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Local)).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal globals Entry:globals h=globals(dec_clock x));exact Ev).
pose proof(readable_sender (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h (w2n b) ev D Sys
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ SysIter LocalSite) Local)
U P Time Sponge Order Before After LayoutTick Op Mh Eh Entry Arena (ex_intro _ aa(ex_intro _ ak Linked)))as Sender.
pose proof(funds_loss (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo start h)as Prefix.
assert(F:forall pre r0,evaluate(before_mark funds_mark(function_body(opcode_decl(w2n b))),h)=(r0,pre) ->
launch_flow r0 ->Fail pre ->
funds_failure (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo h(opcode_decl(w2n b))ev /\
(remaining_links (dec_clock x) tx ->
paid_key_failure (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo h(opcode_decl(w2n b))ev /\
~readable_target bs tx msg fence first (dec_clock x) ev)).
{ intros pre r0 Exec Flow Lost;split.
2:{ intros Links;enough(paid_key_failure (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo h(opcode_decl(w2n b))ev)as KeyFailure
by(split;[exact KeyFailure|intro Key;exact(NoAlive(Sender (conj Ix(conj TxOrder Links)) Key KeyFailure))]).
apply Get;apply Accounts;apply Reduce.
refine(paid_loss (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r0 ev root stack rec tail l kb K (reached_trans _ _ _ _ _ _ Site Local) Entry Exec Flow
Before After M Buf Arena Mx Nest Xs LayoutTick (ex_intro _ aa(ex_intro _ ak Linked)) Safe
(conj Ix(conj TxOrder Links)) _).
intros(_ & _ & GoodPre);exact(Lost GoodPre). }
exact(Prefix pre _ r0 ev root stack rec tail l kb K (reached_trans _ _ _ _ _ _ Site Local) Entry Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick (ex_intro _ aa(ex_intro _ ak Linked)) Lost). }
destruct Cases as[(ex & Early & Err)|(target & pre & m & last & Cut & Exec & Data & Pm & Rm & Bind & Exit & Suffix)].
+ left;exact(F t _ Early eq_refl Err).
+ destruct Suffix as[Err|BadTail];[left;exact(F pre _ Exec Logic.I Err)|].
destruct(classic(Fail pre))as[Lost|Ok];[left;exact(F pre _ Exec Logic.I Lost)|right].
unfold Fail in Ok;apply NNPP in Ok.
enough(funds_transfer (opcode_decl(w2n b)) h t r ev)as Tr.
{ split;[exact Tr|exists pre;refine(conj Exec(conj Ok _))].
pose proof(paid_missing (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start kb _ h pre t r ev LayoutTick Exec Ok Tr)as Missing.
pose proof(readable_paid_missing (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k lower _ u kb _ h pre t r ev D U P Site Call ltac:(lia) Local K Mh Fr Eh LayoutTick Exec Ok Tr)as LostRows.
destruct(creation_site (dec_clock x) ev rec 112 Fr Gap (proj1 Xs) eq_refl)as(K0 & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K0(conj Unt(conj Lev _)));split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(proj1(proj1 Ok rec _ Fr Gap Cls Hand Cell))as Pass.
split;[exact Missing|intros Links Key];apply NoAlive;apply(Sender (conj Ix(conj TxOrder Links)) Key);apply Get;apply Accounts;apply Reduce.
refine(paid_loss (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb K (reached_trans _ _ _ _ _ _ Site Local) Entry Exec Logic.I
Before After M Buf Arena Mx Nest Xs LayoutTick (ex_intro _ aa(ex_intro _ ak Linked)) Safe _ _).
- exact(conj Ix(conj TxOrder Links)).
- intros(((Look & _) & Ord & Lk) & Saved & _);apply LostRows.
exact(conj Look(conj Ord(conj Lk
(located_readable_current_key (dec_clock x) h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr Entry (conj Ix(conj TxOrder Links)) Key Saved Pass)))). }
refine(funds_path_transfer input ctxt s0 k lower _ u _ h t r ev D U P Site Call ltac:(lia) K Mh Eh Local _ _).
* destruct Out as[(val & Vr & EndFrame)|(ex & z & Err & _)];[left|right;now exists ex].
exists val;exact(conj Vr(packet_loss_data y t(f_equal (@memory_globals _)EndFrame)Shape)).
* exists target,pre,m,last;exact(conj Cut(conj Exec(conj Data(conj Pm(conj Rm(conj Bind(conj Exit(or_intror BadTail)))))))). }
enough (~(w2n b=244 \/w2n b=250)) by tauto;intro Kind.
enough (quiet_loss start (frame_call_state(before_selection(dec_clock x))pc) y (w2n b)
(fun pre ev=>~quiet_prefix_ok(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo))as Loss.
{
apply(lookup_failure_impossible input ctxt s0 k sys (dec_clock x) (frame_call_state(before_selection(dec_clock x))pc) (w2n b) lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys
(reached_trans _ _ _ _ _ _ SysIter LocalSite) U P Time Sponge Order Arena Joint0).
apply(reduce_lookup (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
(frame_call_state(before_selection(dec_clock x))pc) (w2n b) lower kb D Sys
(reached_trans _ _ _ _ _ _ SysIter LocalSite) U P Time Sponge KeyGap After Order LayoutTick).
apply(reduce_price (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo start (frame_call_state(before_selection(dec_clock x))pc) (w2n b) Mx Before After).
exact(quiet_failure (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start (frame_call_state(before_selection(dec_clock x))pc) y (w2n b) ev root stack rec tail l kb
Before After M Buf Arena Mx eq_refl Nest Xs LayoutTick (ex_intro _ aa(ex_intro _ ak Linked)) Loss). }
refine(quiet_loss_dispatch input ctxt s0 k (frame_call_state(before_selection(dec_clock x))pc) u y (w2n b) j' ev rec lower (fun pre e=>~quiet_prefix_ok(dec_clock x)pre e bs pl rows n bo arr tx log buf address msg fence first lo) D U P ltac:(lia)
Ev Fr Gap (ex_intro _ top(conj Top TR)) Kind Site Mx Fetch Call W' Last Shape Reject Catch).
Qed.
End LogCases.
End Qz25bc.

Module Qz25bd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2216 Qz20b5 Qz25bc Qz21b6 Qz21b3 Qz2063 Qz1f55 Qzd62 Qz1c5 Qz1c6 Qz13c1 Qz1ad0 Qzf43 Qzf Qz17 Qz90 Qz2ff Qz5.
Import Qz2430.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Section LogCases.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition packet_boundary (start x:S):Prop:=
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x /\
banked_buffer_head start x /\
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x).

Definition child_packet_loss (start head:S) cut (C G:S->Prop):Prop:=
exists x y,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\C x /\G x /\C y /\G y /\packet_loss_shape y /\Good(dec_clock x) /\~Good y /\
packet_boundary start x /\packet_boundary start y /\readable_launcher bs tx msg fence first x /\child_cleanup (dec_clock x) y.

Lemma cleanup_is_child start head cut lower C G:
mapped head ->lower<cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo lower ->
cleanup_packet_loss bs pl rows n bo arr tx log buf address msg fence first lo head cut C G ->
child_packet_loss start head cut C G.
Proof.
intros M Bound Prior (x & y & j & Trace & On & Iter & Next & End & Cx & Gx & Cy & Gy & Shape & Old & Bad & Work & Clean & Ready).
pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
pose proof(path_mapped _ _ _ _ M(buffer_prefix_reached head x Trace))as Mx.
exists x,y;do 12 (split;[assumption|]).
split;[exact(Prior x Trace On ltac:(lia))|].
split;[exact(Prior y (Qzf43.prefix_next head x y Trace On Iter) Next ltac:(lia))|].
split;[exact Ready|].
exact(continuing_cleanup (dec_clock x) y j Mx Iter Next Clean).
Qed.
End LogCases.
End Qz25bd.

Module Qz25be.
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
Import Qz1cba Qz1f53 Qz21b0 Qz1a6b Qzdb Qz46 Qze5 Qz1b09 Qzd8a Qz47a Qz50 Qz1b90 Qz5 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition suspended_loss (x:S) parent msg:Prop:=
parked_cache_overlap x parent msg \/
exists l,gas_cell x parent 88=panSem.Word l /\gas_cell x l 16=panSem.Word(n2w 1).

Lemma before_resume (x en u:S) parent previous msg:
epilogue_protected x en ->state_frame u=state_frame(switch_parent en parent previous) ->
(exists ws item,live_cache x ws item /\live_cache en ws item) ->
active_child u parent ->frame_record parent ->full_packet u parent previous ->
(parked_cache_overlap u parent msg \/ ~log_capacity_ok u) ->
suspended_loss x parent msg.
Proof.
intros (Keep & _) Frame (ws & item & Old & New) Active (Floor & Roof & _)
(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) Bad.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,scratchStart<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell u p i=gas_cell x p i).
{ intros p i H Bound;unfold gas_cell;rewrite(f_equal (@memory _ _) Frame:memory u=memory en).
apply Keep;change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Slot:gas_cell x parent 88=panSem.Word l)by(rewrite <-High by lia;exact L).
destruct Bad as[(w & q & b & len & c & j & Live & Alloc & Rest)|Tiny].
- left;pose proof(switched_cache_identity en en u parent previous ws item w q eq_refl Frame New Live)as Eq;subst q.
exists ws,item,b,len,c,j;split;[exact Old|split;[|exact Rest]].
destruct Alloc as[T|(l' & z & P & Data & Cap & Small & Heap & ->)].
+ left;refine(relocated_back_five x u parent tab b len (eq_trans (eq_sym (High parent 136 ltac:(lia) ltac:(lia))) Tab) _ _ T).
* apply(High parent 136);lia.
* intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
+ rewrite L in P;injection P as <-.
right;exists l,z;rewrite <-High by lia;rewrite <-High by lia;rewrite <-High by lia;auto 8.
- right;exists l;split;[exact Slot|].
rewrite <-High by lia;apply NNPP;intro Wide;apply Tiny.
intros e Ev g d P Data;unfold active_child in Active,Ev;rewrite Active in Ev;injection Ev as <-.
rewrite L in P;injection P as <-;exact Wide.
Qed.
End Qz25be.

Module Qz25bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qz2304 Qz21c8 Qz2218 Qz230c Qz1f42 Qz1c3f Qz20b8 Qzf0a Qz50 Qz2e3 Qz2cd Qzdb Qz1100 Qz84d Qz2c4 Qzf43 Qz1c5 Qzf Qz1c6 Qzd8a.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz230d Qz25be.

Definition suspended_clear (x:S) msg:Prop:=
forall rec parent,parked_edge x rec parent ->~suspended_loss x parent msg.

Lemma suspended_root head n msg:reflected_potential 1 head=Some n ->
suspended_clear (initial_frames head) msg.
Proof.
intros Meter rec p(ev & top & tail & (A & B & Ch) & Edge).
destruct(singleton_meter_structure head n Meter)as(e & r & E & R & Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root(initial_frames head)e r Tag))as Eq.
injection Eq as ->;exfalso;exact Edge.
Qed.


(* The first damage to a suspended caller predates the cleanup that
   observed it. Both endpoints still satisfy the active packet invariant. *)
Definition suspended_transition head msg (cut:N) (Valid:S->Prop):Prop:=
exists a b r p,Qzf43.driver_prefix head a /\enters_loop frame_guard a=true /\
evaluate(frame_iteration,dec_clock a)=(None,b) /\enters_loop frame_guard b=true /\
cut<clock b /\Valid a /\Valid b /\suspended_clear a msg /\parked_edge b r p /\suspended_loss b p msg.

Lemma suspended_history head msg cut (Valid:S->Prop) n:
reflected_potential 1 head=Some n ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->Valid x) ->
forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
~suspended_clear x msg ->suspended_transition head msg cut Valid.
Proof.
intros Meter Prior x Trace;induction Trace as[|a b P IH On Iter];intros Next After Bad.
- exfalso;exact(Bad(suspended_root head n msg Meter)).
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock b<=clock a-1)in Le.
destruct(classic(suspended_clear a msg))as[Clear|Lost].
+ assert(Fail:exists r p,parked_edge b r p /\suspended_loss b p msg).
{ apply NNPP;intro None;apply Bad;intros r p Edge Loss;apply None;exists r,p;auto. }
destruct Fail as(r & p & Edge & Loss).
exists a,b,r,p;refine(conj P(conj On(conj Iter(conj Next(conj After(conj _ (conj _ (conj Clear(conj Edge Loss))))))))).
* exact(Prior a P On ltac:(lia)).
* exact(Prior b (Qzf43.prefix_next head a b P On Iter) Next After).
+ exact(IH On ltac:(lia) Lost).
Qed.
End Qz25bf.

Module Qz25c0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qzf61 Qz22b1 Qz20b8 Qz242d Qz1a59 Qz230d Qz230e Qz2304 Qz2387 Qzf0a Qzdb Qz46 Qz1b09 Qz2e3 Qz39b Qz13a3 Qz1c3f Qz50 Qz843 Qz2cd Qz1218 Qz1b08.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1cba Qz21b1 Qz21b0 Qz20fc Qz1f4f Qz1f39 Qz1f52 Qz1b90 Qzf0b Qz9fd Qz162.
Import Qz253f Qz242f Qz25bf Qz25be Qz2061.

Theorem suspended_carry (s t:S) ev top tail root stack r p bs pl tx msg fence first hp ws item next:
current_chain s ev top tail ->nested_frames root stack ((ev,top)::tail) ->tail_full s tail ->
List.In(r,p)(saved_pairs top tail) ->above_active_frame s t ev ->
reserved_chain s bs tx msg fence first ((ev,top)::tail) ->
readable_saved bs tx msg fence first s ->suspended_clear s msg ->
heap_ptr_at s hp ->live_cache s ws item ->cache_locations pl bs msg item ->
cache_carry hp item next ->live_cache t ws next ->
~suspended_loss t p msg.
Proof.
intros Cs N Full Edge Hi C Old Clear Ptr Live Loc Carry New.
assert(Park:parked_edge s r p)by(exists ev,top,tail;auto).
destruct(Old r p Park)as((_ & _ & Log) & _).
destruct(saved_position root stack ev top tail r p N Edge)as(prev & I & Fit & Bound & Pos).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Gap & Fr).
pose proof(Full p prev I)as Pk.
assert(Single:reserved_chain s bs tx msg fence first [(p,prev)]).
{ destruct C as(owns & T & R);exists owns;split;[exact T|].
intros q v [Eq|[]];injection Eq as <- <-;apply R with (r:=prev);now right. }
intros[Bad|(l & L & Tiny)].
- refine(cache_carry_packet s t bs pl tx msg fence first p prev [] hp ws item next Ptr Single Log Live Loc _
Carry New (parked_allocations_high s t ev p prev Hi Fr Gap Pk) Bad).
intro Fail;exact(Clear r p Park(or_introl Fail)).
- destruct Pk as(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & D & E & F) & (v & data & count & max & V & _ & _ & Room & _) & Lower & Above & _).
specialize(Above v V).
pose proof Fr as(_ & Roof & _);change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->gas_cell t q i=gas_cell s q i).
{ intros q i H End;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in L by lia;rewrite V in L;injection L as <-.
rewrite High in Tiny by lia;apply(Clear r p Park);right;exists v;auto.
Qed.

Import Qz1c99 Qzd8a.

Definition cache_step (s t:S) pl bs msg:Prop:=
exists hp ws item next,heap_ptr_at s hp /\live_cache s ws item /\cache_locations pl bs msg item /\
cache_carry hp item next /\live_cache t ws next.

Definition suspended_writer (s t:S) pl bs msg r p:Prop:=
~parked_edge s r p \/
(exists ev,active_child s ev /\~above_active_frame s t ev) \/ ~cache_step s t pl bs msg.

Theorem first_suspended_writer (start s t:S) r p bs pl tx msg fence first:
reserved_full_head start s bs tx msg fence first ->readable_saved bs tx msg fence first s ->
suspended_clear s msg ->suspended_loss t p msg ->suspended_writer s t pl bs msg r p.
Proof.
intros (((e & top & stack0 & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain) Read Clear Loss.
destruct(classic(parked_edge s r p))as[(ev & rec & tail & Cs & Edge)|No];[right|now left].
destruct(classic(above_active_frame s t e))as[Hi|Bad];[right|left;exists e;auto].
intros(hp & ws & item & next & Ptr & Live & Loc & Carry & New).
pose proof Cs as(A & B & Ch);unfold active_child in Act;rewrite Act in A;injection A as <-.
rewrite Cur in B;injection B as <-.
pose proof(chain_determined s e top _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(Full e top tail Cs)as((_ & _ & (_ & Tf & _) & _) & _).
exact(suspended_carry s t e top tail root stack r p bs pl tx msg fence first hp ws item next Cs N Tf Edge Hi
(Chain e top tail Cs) Read Clear Ptr Live Loc Carry New Loss).
Qed.
End Qz25c0.

Module Qz25c1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd6b Qzedd Qzed7 Qz464 Qz21c2 Qz224b Qz21c5 Qz1f13 Qz1d80 Qz1d6f Qz1f11 Qz1d6e Qz1d95 Qz22ef Qz247b Qz1f10 Qz1d98 Qz1f34 Qz1d97 Qzd62 Qzdb Qz3 Qz1bf9 Qz2a5 Qz16f5 Qz1a85 Qz46 Qze5 Qz1cb1 Qz1688 Qzd57 Qz45b Qz1bed Qz1017 Qz17 Qzdfe Qz1bdc Qz944 Qz1aab Qz2ff Qzd63 Qz945 Qz1242 Qz7e Qz51 Qz1233 Qz247a Qz1950 Qz1a3 Qz1a51 Qzf0b Qz5 Qz67b Qz13ac Qz100d Qz1d Qz13e9 Qz1b14 Qz9ec Qz6b7 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem tstore_watch {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_op_tstore)h ->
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
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1242.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ refine(regions_compose h x z _ _ _ _ _ PairX _).
refine(regions_compose x en z _ _ _ _ _ _ _).
{ intros owns Rt;exists owns;split;[exact(beacon_runtime_frame_only x en _ _ _ _ _ owns eq_refl Rt)|auto]. }
exact(transient_regions start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1242.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qz25c1.

Module Qz25c2.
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
Import Qz21c2 Qz21c4 Qz1cb6 Qz1cba Qz1ef2 Qz1ef1 Qz1cc4 Qz21c5 Qz1f40 Qz20fd Qz1ef3 Qz1d6e Qz1f41 Qz2174 Qz1f34 Qz25c1 Qzd62 Qzdb Qz3 Qz2f5 Qz1 Qz160b Qz2df Qz2da Qz16f9 Qz1704 Qz1700 Qz16fe Qz16f5 Qz16ff Qz1a85 Qz1bf Qze5 Qz1703 Qz1ba9 Qzd57 Qz160d Qz45b Qz1bed Qz17 Qz90 Qz1aab Qz2ff Qz60f Qz10 Qzef9 Qz19d Qz996 Qz7e Qz50 Qz51 Qz13e8 Qz1919 Qz1a3 Qz160c Qz5 Qz1cd2 Qze5f Qz1d Qzc Qz6b0 Qzed0 Qz162 Qz1175.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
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
End Qz25c2.

Module Qz25c3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz2390 Qz21c2 Qz2199 Qz1cba Qz21e4 Qz20c8 Qz21c5 Qz2565 Qz2589 Qz1a44 Qz21b4 Qz21b1 Qz24dc Qz21b3 Qz2316 Qz2097 Qz1d7c Qz2064 Qz2063 Qz223c Qz21a7 Qz24c9 Qz24cf Qz2430 Qz253d Qz24e2 Qz2456 Qz24f0 Qz24e4 Qz24ed Qz2395 Qz24e8 Qz247e Qz2312 Qz24e6 Qz247c Qz22ed Qz2482 Qz1f41 Qz21ae Qz25c0 Qz25c2 Qz1f55 Qzd62 Qzdb Qz3 Qz437 Qz160b Qz2da Qz13d2 Qz1403 Qz1b19 Qz436 Qzd91 Qz1bf Qz46 Qz1c5 Qz1c2 Qzd8a Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz1bed Qz1c9a Qz17 Qz90 Qz1b00 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz9ec Qz1175.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Parameters SourceSemantics.
Lemma scan_exclude (x t:S) j pl bs msg (R:S->word 8->Prop)(test:N->Prop):
let s:=dec_clock x in
~cache_step x t pl bs msg ->
saved_pending s t j R ->
(forall en u op,state_frame en=state_frame s ->clock en<=clock s ->reached frame_iteration s frame_dispatch_call en ->
R en op ->test(w2n op) ->eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->cache_step en u pl bs msg) ->
saved_pending s t j (fun en op=>R en op /\~test(w2n op)).
Proof.
intros s Bad [Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)] Step;[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;change(cache_step x (state_frame t) pl bs msg);rewrite End.
exact(Step en u op eq_refl (N.le_refl _) Site Other Test Fetch Call).
Qed.

Theorem scan_account_dispatch input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
((op=49 \/op=63 \/op=59) \/ (op=60 /\copy_ready s)) ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
cache_step s t pl bs msg.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
(ws & item & items & Work & _ & Placed & Loc & Prefix & _ & Rows) Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(Both:Qz1b19.xinv ev rec tail l t /\observed_equal s t ev rec /\live_cache t ws item).
{ destruct Kind as[Kind|(-> & Copy)].
- destruct(account_dispatch_packet input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt & _ & Obs) & _) & _).
destruct(balance_dispatch_placed input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work (conj Placed Prefix))as(_ & Ct).
exact(conj Xt(conj Obs(proj1 Ct))).
- destruct(extcopy_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt & _ & Obs) & _) & _).
destruct(extcopy_dispatch_placed input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work (conj Placed Prefix))as(_ & Ct).
exact(conj Xt(conj Obs(proj1 Ct))). }
destruct Both as(Xt & Obs & Late).
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.

Theorem scan_after_accounts input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
metered_head x ->~cache_step x t pl bs msg ->
saved_pending s t j log_writer_filter ->saved_pending s t j saved_extcopy_left.
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Layout Fuel Bad Pending.
assert(Step:forall en u op,state_frame en=state_frame s ->clock en<=clock s ->
reached frame_iteration s frame_dispatch_call en ->
((op=49 \/op=63 \/op=59) \/op=60) ->eval en frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->cache_step en u pl bs msg).
{ intros en u op Eq Clock Site Kind Fetch Call.
assert(Cut:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(scan_account_dispatch input ctxt s0 k sys en u op lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D _ Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After Key
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Cut Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) Fetch Call).
destruct Kind as[K|K];[now left|right;exact(conj K(proj1(meter_ranges x en Fuel Eq)))]. }
refine(scan_exclude x t j pl bs msg saved_accounts_left (fun v=>v=60) Bad _ _).
- refine(scan_exclude x t j pl bs msg log_writer_filter (fun v=>v=49 \/v=63 \/v=59) Bad Pending _).
intros en u op Eq Clock Site _ Kind;exact(Step en u (w2n op) Eq Clock Site (or_introl Kind)).
- intros en u op Eq Clock Site _ Kind;exact(Step en u (w2n op) Eq Clock Site (or_intror Kind)).
Qed.

Theorem scan_tstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock sys ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
cache_step s t pl bs msg.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz437.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->
bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\gas_cell t rec i=gas_cell s rec i).
{ intros i Choice;destruct(short_saved_words ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:saved_copy_clear ev rec a).
{ refine(conj Slot(conj Unt(conj (proj1 Slot) _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(saved_tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand
(saved_slot_apart s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt & Obs) & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(O:owned_packet_cell s ev (ev+n2w 88)%w)by(left;exists tab;split;[exact Name|now left]).
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi _ O ltac:(rewrite Off by lia;lia))
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:(ev+n2w 88)%w<>(ev+n2w 32)%w /\(ev+n2w 88)%w<>(ev+n2w 40)%w).
{ split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
destruct(tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb _
D M Base Root Site Cut U P After Fr Gap Lo (proj1 Live) Fields Key Kpl PL Layout Fetch Call
(conj Cls(conj Unt(conj Rx Skip))) Hand Cell)as((ws & item & Old & Late) & _).
destruct Layout as(w & z & _ & _ & _ & _ & Loc & (Cache & _) & _).
destruct(live_cache_unique s ws item w z Old Cache)as(-> & ->).
exists hp,ws,item,item;split;[exact Hp|split;[exact Old|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.

Theorem scan_after_tstore input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
metered_head x ->~cache_step x t pl bs msg ->
saved_pending s t j saved_extcopy_left ->saved_pending s t j saved_tstore_left.
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Bad Pending.
refine(scan_exclude x t j pl bs msg saved_extcopy_left (fun v=>v=93) Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(scan_tstore_step input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D (proj1(meter_ranges x en Fuel Eq)) Sys (reached_trans _ _ _ _ _ _ At Site) U P Cut After _ _ Kpl PL
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call).
- change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.

Theorem scan_self input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record s tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->cache_step s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & LiveRows)
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & _) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
unfold active_child in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(saved_copy_clear ev rec a \/copy_clear ev rec a) ->handler_outside ev rec a ->
cellP s ev rec a(memory s a) ->
call_records s t tx msg /\bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+ refine(proj2(proj1(selfbalance_dispatch_records input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _ (or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+ exact(saved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(reserved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(Cls0 & Hand0 & Unt0 & Rx0 & Cell0).
assert(Clear0:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _ (or_intror Clear0) Hand0 Cell0)as(_ & ((Xt & _) & Obs) & _).
pose proof(proj1(readable_self_dispatch_rows input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first (n2w 0) address lo L0 ws item kb
D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Work Prefix LiveRows Fetch Call))as Ct.
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact(proj1 Ct)]]]].
Qed.

Theorem scan_after_self input ctxt s0 k sys lower (x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
transaction_fields_after_record x tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
readable_launcher bs tx msg fence first x ->~cache_step x t pl bs msg ->
saved_pending s t j saved_tstore_left ->saved_pending s t j saved_self_left.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Bad Pending.
refine(scan_exclude x t j pl bs msg saved_tstore_left (fun v=>v=71) Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(scan_self input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor _ Before After
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
Fetch Call (readable_same bs tx msg fence first x en Eq Read)).
change(transaction_fields_after_record(state_frame en)tx);rewrite Eq;exact Fields.
Qed.

Theorem scan_destruct_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->cache_step s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc & Marks & _).
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(readable_destruct_reserved input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch (conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as(Pres & Et & Ct & Keep).
destruct(readable_destruct_message_records input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch (conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Floor Time Layout Orders Marks (Res ev Ev) Call)
as((Msg & Mark) & _ & Slot & High).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & Tables & _ & Links) & _).
pose proof Stt as(Epost & Cpost & _).
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
pose proof(destruct_layout_preserved s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev) Order Fetch Call)as Step.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)
as(ws & item & items & Placed & Gap0 & Common & Prefix).
pose proof(proj2(Step ws item items Placed Gap0 Common Prefix))as PostCache.
destruct Layout as(w & row & _ & _ & _ & _ & Position & Original & _).
destruct(live_cache_unique s ws item w row (proj1 Prefix)(proj1 Original))as(-> & ->).
exists hp,ws,item,item;refine(conj Hp(conj (proj1 Original)(conj Position(conj _ (proj1 PostCache))))).
intros F Away _;exact Away.
Qed.

Theorem scan_after_destruct input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->readable_launcher bs tx msg fence first s ->head_orders msg tx s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
banked_buffer_head start s ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
~cache_step x t pl bs msg ->
saved_pending s t j saved_log_left ->saved_pending s t j saved_destruct_left.
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
apply Bad;change(cache_step x (state_frame t) pl bs msg);rewrite End.
refine(scan_destruct_dispatch input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After
(orders_memory msg tx s en eq_refl Orders)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good)
(storage_layout_frame start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock t) u (eq_sym End) Post)
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(selected_buffer start s en eq_refl (N.le_refl _) Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en eq_refl Live)
Fetch Call (readable_same bs tx msg fence first s en eq_refl Ready)).
Qed.
End Qz25c3.

Module Qz25c4.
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
Import Qz25bd Qz21b4 Qz21b2 Qz20ba Qz21b3 Qz1a6b Qzdb Qz44c Qz150 Qz46 Qz7f Qz2e3 Qzd8a Qz50 Qz5 Qz2032 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The suspended parent is in the separated tail. Meet the two row
   witnesses before the epilogue, without choosing a global list. *)
Lemma cleanup_parent_rows (start x ep:S) bs pl rows n bo arr tx log buf address msg fence first lo:
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
log_packet_head (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo ->
eval ep kind_test=Some(ValWord(n2w 0)) ->epilogue_protected x ep ->
exists child rec parent prev kind message rest,
current_chain x child rec ((parent,prev)::rest) /\frame_link x rec parent prev kind message /\
kind<>n2w 0 /\w2n child+280<=w2n prev /\FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell ep rec 16=panSem.Word kind /\
joint_log_rows x child parent bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((_ & _ & Sep) & (child & rec & tail & root & stack & Ex & N & Ch & Launch & Pk & ActiveBuf & fp & Fm & Buf) & _) Good Test Protection.
pose proof Protection as(Hi & Keys & _).
pose proof Ex as((Act & Cur & (ew & Empty) & Pl) & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi & _)).
unfold active_child in Act,Act1;rewrite Act in Act1;injection Act1 as <-;rewrite Cur in Cur1;injection Cur1 as <-.
assert(Cs:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_ & End & _);lia).
assert(R:forall i,i<=104 ->gas_cell ep rec i=gas_cell x rec i).
{ intros i L;unfold gas_cell;apply Hi;change(w2n heap_limit)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite frame_slot_offset by lia;lia. }
assert(Nz:gas_cell x rec 16<>panSem.Word(n2w 0)).
{ unfold kind_test in Test;cbn[eval]in Test.
destruct(eval ep (gas_load(strlit "cur_cont")16)) as [[[tag]| | ]|] eqn:L;try discriminate Test.
pose proof(read_cell_word _ _ _ _ (gas_address_eval ep _ rec 16 Cs) L)as E.
change(gas_cell ep rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as <-;discriminate Test. }
destruct(parked_link_parent2 x root stack child rec tail N Ch Pk Nz)
as(parent & prev & kind & message & rest & -> & Link & Nk & Fc & Ord & Gap & Fp & Gp & Bank).

pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) x eq_refl Good)as((_ & Active) & _).
assert(Chain:current_chain x child rec ((parent,prev)::rest))by exact(conj Act(conj Cur Ch)).
exists child,rec,parent,prev,kind,message,rest.
refine(conj Chain(conj Link(conj Nk(conj Gap(conj Cs(conj _ _)))))).
- rewrite R by lia;exact(proj1(proj2(proj2 Link))).
- exact(joint_log_from_packets x bs pl rows n bo arr tx log buf address msg fence first lo child parent
(Active child Act)(Sep child rec _ Chain parent prev(or_introl eq_refl))).
Qed.
End Qz25c4.

Module Qz25c5.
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
Import Qz25bd Qz25c4 Qz1979 Qz21b4 Qz20ba Qz21b3 Qz1a55 Qz1a59 Qz1a6b Qz1f41 Qz21ae Qz22f7 Qzdb Qz44c Qz25f Qz150 Qz2e3 Qzd57 Qz17 Qz50 Qz5.
Import Qz1cba Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem cleanup_epilogue (x mid ep en:S):
mapped x ->G x ->Layout x ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
log_packet_head (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
state_frame mid=state_frame(dec_clock x) ->evaluate(epilogue_call,mid)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->state_frame en=state_frame ep ->
mapped en /\G en /\Layout en /\epilogue_protected x en /\preserves_reservations x en bs tx msg fence first /\
(exists ws item,live_cache x ws item /\live_cache en ws item) /\
exists child rec parent prev kind message rest,
current_chain x child rec ((parent,prev)::rest) /\frame_link x rec parent prev kind message /\
kind<>n2w 0 /\w2n child+280<=w2n prev /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell en rec 16=panSem.Word kind /\
joint_log_rows x child parent bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros M Gx Cx Boundary Good Fit Before After Low Addr X Epi Test Same.
change(state_frame mid=state_frame x)in X.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));rewrite X;exact M).
assert(L:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo x).
{ destruct(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) x eq_refl Good)as((_ & Active) & _).
destruct Boundary as(_ & (ev & rec & _ & _ & _ & ((Ev & _) & _) & _) & _).
destruct(Active ev Ev)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo x mid X L)
Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(storage_epilogue start mid ep bs pl rows n bo arr tx log buf address msg fence first lo kb
Mid Low Before After Addr Epi High Pass Pres
(storage_layout_frame start x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After X Cx))as(Ce & ws & item & Old & New & Loc).
pose proof(epilogue_trans x mid ep (epilogue_frame x mid X) High)as H.
split;[change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)|].
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)|].
split;[exact(storage_layout_frame start ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Same Ce)|].
split;[exact(epilogue_trans x ep en H(epilogue_frame ep en Same))|].
split;[exact(preserve_reservations_trans x ep en bs tx msg fence first
(preserve_reservations_trans x mid ep bs tx msg fence first (preserve_reservations_frame x mid bs tx msg fence first X) Pres)
(preserve_reservations_frame ep en bs tx msg fence first Same))|].
split.
{ exists ws,item;split.
- change(live_cache (state_frame x) ws item);rewrite <-X;exact Old.
- change(live_cache (state_frame en) ws item);rewrite Same;exact New. }
destruct(cleanup_parent_rows start x ep bs pl rows n bo arr tx log buf address msg fence first lo Boundary Good Test H)
as(c & r & p & prev & kind & m & rest & Chain & Link & Nk & Ahead & Cur & Tag & Rows).
exists c,r,p,prev,kind,m,rest;refine(conj Chain(conj Link(conj Nk(conj Ahead(conj _ (conj _ Rows)))))).
- now rewrite(f_equal (@globals 64 _) Same:globals en=globals ep).
- change(gas_cell(state_frame en)r 16=panSem.Word kind);rewrite Same;exact Tag.
Qed.
End Cleanup.
End Qz25c5.

Module Qz25c6.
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
Import Qz25bd Qz21b4 Qz21b3 Qz1a55 Qz1a6b Qz1f41 Qzdb Qz1 Qz13d6 Qz34d Qz151 Qz150 Qz46 Qz2e3 Qzd8a Qz17 Qz2053 Qz47a Qz13a3 Qz7e Qz50 Qz5 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qz34d.finish_body).

Lemma protected_continuation x en child rec tail parent prev kind message:
Boundary x ->epilogue_protected x en ->
current_chain x child rec tail ->frame_link x rec parent prev kind message ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) /\
frame_link en rec parent prev kind message.
Proof.
intros(_ & (ev & r & fs & root & stack & Live & Nest & _) & _) (High & Keys & _) (Ev & Cur & _) (A & B & C & D).
pose proof(proj1 Live)as(Act & Rc & _);unfold active_child in Act.
rewrite Ev in Act;injection Act as <-;rewrite Cur in Rc;injection Rc as <-.
destruct(nested_frame_geometry _ _ _ Nest)as(((_ & Roof & _) & Gap & _) & _).
pose proof(executing_stack_floor x child rec Live)as Low.
change scratchEnd with 2965299200 in Roof.
assert(Copy:forall i,i<=96 ->gas_cell en rec i=gas_cell x rec i).
{ intros i I;apply High;change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[rewrite Keys by(cbn;tauto);exact Ev|].
unfold frame_link;rewrite High by exact Low;rewrite !Copy by lia;auto.
Qed.



End Cleanup.
End Qz25c6.

Module Qz25c7.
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
Import Qz1924 Qz1a7d Qz1979 Qz2064 Qz2063 Qz1a55 Qz204f Qz2430 Qz1a59 Qz1a6b Qz1a57 Qz1f55 Qzdb Qz44c Qz25f Qzd57 Qz1ad0 Qz17 Qz50 Qzf0b Qz5.
Import Qz25c6 Qz2018 Qz2016 Qzd6b Qzd62.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem cleanup_entry (pre x ep en:S):
mapped x ->G x ->G en ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
state_frame x=state_frame pre ->clock x<=clock pre ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
readable_launcher bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame en=state_frame ep ->
(beacon_message_entry bs pl rows n bo arr tx log buf msg fence first en /\
forall rec parent,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->memory en rec=panSem.Word parent ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)) \/
exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\gas_cell en ptr 16=panSem.Word(n2w 2).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
destruct(readable_same bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
assert(Saved:saved_head_fields bs pl rows n bo arr tx log buf msg fence first x address (w2n packet+96)).
{ split;[exact(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) x X Joint)|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields rec parent (ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)
(conj Chain(or_introl eq_refl))))))as((L & O & R) & _).
refine(conj L(conj O(conj R _)));intros Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))). }
pose proof(replay_trans x ep en bs tx msg Replay(replay_frame ep en bs tx msg Same))as Ext.
pose proof(runtime_tables_with_packet en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(preserve_reservations_trans x ep en bs tx msg fence first Pres(preserve_reservations_frame ep en bs tx msg fence first Same))as Reservations.
pose proof(undo_words_frame x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:packet_seed bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(group_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) owns b len Lx RT O S). }
destruct(parked_message bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen))) ReservedWords (pass_end x ep en log Same Pass) Seed
(saved_head_restore bs pl rows n bo arr tx log buf msg fence first x address (w2n packet+96) Lx Saved))
as[(Entry & Back)|(ptr & Cur & Tag)];[|right;exists ptr;auto].
left;split;[exact Entry|].
intros rec parent Cur Word.
destruct(Back rec parent Cur Word)as((child & prev & rest & Chain) & Preserved).
assert(Reg:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
exact(packet_replay x ep en parent bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)
M ltac:(lia) Addr Low Reg Before After Epi Same (pass_end x ep en log Same Pass) Preserved
(All child rec _ Chain parent prev(or_introl eq_refl))).

Qed.
End Entry.
End Qz25c7.

Module Qz25c8.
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
Import Qz1924 Qz1a7d Qz1979 Qz2064 Qz2063 Qz2018 Qz1a55 Qz204f Qz245e Qz2430 Qz1a59 Qz1a6b Qz1a57 Qz1f55 Qzd62 Qz44c Qz25f Qzd57 Qz1ad0 Qz17 Qz50 Qzf0b Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem cleanup_parked (pre x ep en:S):
mapped x ->G x ->G en ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
state_frame x=state_frame pre ->clock x<=clock pre ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
readable_launcher bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame en=state_frame ep ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first en.
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
destruct(readable_same bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
assert(Saved:parked_return_fields bs pl rows n bo arr tx log buf msg fence first x).
{ split;[exact(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) x X Joint)|].
intros child rec parent prev kind message rest Chain Link.
destruct(Fields rec parent (ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)
(conj Chain(or_introl eq_refl))))))as((L & O & R) & _).
refine(conj L(conj O(conj R _)));intros b len Seg;left.
exact(packet_journal x parent bs pl rows n bo arr tx log address (BuilderKeyBuffer buf)
msg fence first (w2n packet+96) b len (All child rec _ Chain parent prev(or_introl eq_refl))(or_introl Seg)). }
pose proof(replay_trans x ep en bs tx msg Replay(replay_frame ep en bs tx msg Same))as Ext.
pose proof(runtime_tables_with_packet en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(preserve_reservations_trans x ep en bs tx msg fence first Pres(preserve_reservations_frame ep en bs tx msg fence first Same))as Reservations.
pose proof(undo_words_frame x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:packet_seed bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(group_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) owns b len Lx RT O S). }
exact(parked_return bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen))) ReservedWords (pass_end x ep en log Same Pass) Seed Saved).
Qed.
End Entry.
End Qz25c8.

Module Qz25c9.
Import asm.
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
Import Qz2306 Qz246c Qzd62 Qzdb Qz485 Qz95e Qz120c Qz120d Qz2be Qze5 Qz11f4 Qz11f8 Qz45f Qz11fc Qz17 Qz1210 Qz487 Qzed4 Qz47f Qz1211 Qz1c50 Qz5 Qz13e9 Qz162 Qz1216 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Result.
Context (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).

Lemma retdata_early (s t:S) ev rec:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
forall a,w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Ix))as(h & o & f & w & L).
pose proof(proj1 L)as Layout;pose proof Layout as(H & _ & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
intros a Early.
assert(Bound:w2n a+8<=w2n hp)by lia.
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply scratch_frame_slot_disjoint;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n heap_limit)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(retdata_parent_read s ev 216 (n2w 0) M Fr Ev ltac:(cbn;auto) Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(fresh_message_retdata s t ev hp len (n2w 0) (proj1 M) Ev Ptr ltac:(lia) Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(_ & _ & _ & _ & _ & Keep).
exact(Keep a (or_introl Bound) Sep).
Qed.

Theorem result_early (s t:S) p ev rec r:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros Q M Fr Low Gap Bank Ix Zero Run Flow.
pose proof(message_result_target s t p ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Q M Fr Ix Zero Run Flow)as High.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as((Et & Ct & _) & Keys & Keep).
intros a Early;rewrite (Keep a).
- exact(retdata_early s u ev rec M Fr Ix Zero SetData a Early).
- destruct(proj1(proj1(proj2 Iu)))as(h & o & f & w & _ & _ & Max & BT & TF & FM & MF & FH & _).
change(w2n h<=scratchStart)in Max;lia.
Qed.
End Result.
End Qz25c9.

Module Qz25ca.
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
Import Qz1eef Qz1cba Qz1ef2 Qz1cc4 Qzefc Qzf0a Qz47e Qz3 Qz1 Qzf16 Qze5 Qz17 Qz47f Qz1c2f Qz10 Qz5 Qz67b Qzc.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Lemma rollback_cache_word {F}(s t:state 64 F) child bound account storage ws item kb bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
forall b len a,cache_regions ws item b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M Ch Fr Access Links Call C b len a Seg Within.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

assert(Entry:cache_prefix en ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ exact(cache_frame_eq s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C). }
pose proof(child_access_rows_frame s en bound child account storage eq_refl Access)as Ra.
pose (O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof(cache_owns en ws item kb bs pl rows n bo arr tx log builder msg fence first Entry)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(source_work_total statement_steps (function_body guestFn_rollback_child_access)en)as(k & Debit).
destruct(owned_access_rollback en last bs tx msg fence first O child bound account storage ret k M Name Fr Ra Links Tables BsR TxR MsgR Body Debit)
as(_ & Own & Keep & _).
exact(Keep b len a (or_intror Seg) Within).
Qed.
End Qz25ca.

Module Qz25cb.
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
Import Qz1b68 Qz25bd Qz1a55 Qz1a6b Qz246c Qz24f2 Qz1f4d Qz1f4e Qzd62 Qzf0a Qzdb Qz485 Qz1ac8 Qz1 Qz120d Qz2be Qz2bc Qz46 Qze5 Qz1b09 Qz2e3 Qzd8a Qz113c Qz11f8 Qz1ad0 Qz17 Qz487 Qz47f Qz10 Qz1af8 Qz1b90 Qz5 Qzc Qz1ad9 Qz479 Qz96c Qz1ad4 Qz1216 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma switched_return_bank (start x en u:S) child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo:
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,prev)::rest) ->epilogue_protected x en ->
memory u=memory en ->frame_record parent ->return_bank u parent prev.
Proof.
intros Bx Chain H Mem Fr.
pose proof(child_has_parked_bank start x child rec parent prev rest (proj1(proj1(proj1(proj1 Bx)))) Chain)as Bk.
destruct(proj1(suspended_bank_exact x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))
as((base & sp & cap & B & _ & K & _ & _ & Side) & Room).
apply(return_bank_frame x u parent prev).
- intros i J;unfold gas_cell;rewrite Mem;apply(proj1 H).
destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- split;[exact Room|].
intros b c H1 H2;rewrite B in H1;rewrite K in H2;injection H1 as <-;injection H2 as <-;exact Side.
Qed.

Theorem failed_arm_result_entry (s u t:state 64 HostMemory.HostMemory) child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
exists a c,evaluate(rollback_child_call,u)=(None,a) /\evaluate(failed_accounting,a)=(None,c) /\
evaluate(failed_message_result,c)=(r,t) /\mapped c /\return_bank c parent previous /\
indexed_stack_state c parent previous bs pl rows n bo arr tx log builder msg fence first /\
gas_cell c parent 216=Word(n2w 0).
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow.
assert(Valid:valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_ & Ja & Ia & Va & High & _).
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(failed_accounting_index a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(accounting_valid_buffer a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr (proj1(proj1 Ia)) Va Account)as Vc.
pose proof(mapped_preserved _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:gas_cell c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->gas_cell c parent i=gas_cell u parent i).
{ intros i I;unfold gas_cell;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
assert(Word:forall q,scratchStart<=w2n q ->outside_refund parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i J;unfold gas_cell;apply Word.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
exists a,c;exact(conj Roll(conj Account(conj End(conj Mc(conj Bc(conj Ic FC)))))).
Qed.

Theorem returned_arm_result_entry (head u v:state 64 HostMemory.HostMemory) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->gas_cell u parent 216=Word(n2w 0) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(returned_message_arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists c,evaluate(incorporate_success_call,u)=(None,c) /\evaluate(cleanup_result,c)=(o,v) /\
mapped c /\return_bank c parent previous /\
indexed_stack_state c parent previous bs pl rows n bo arr tx log builder msg fence first /\
gas_cell c parent 216=Word(n2w 0).
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
unfold returned_message_arm in Arm.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(ZeroC:gas_cell c parent 216=Word(n2w 0))by(rewrite Fields by(unfold success_parent_fields;cbn;tauto);exact Zero).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
exists c;exact(conj Succ(conj Tail(conj(mapped_preserved _ _ _ _ Succ Mu)(conj Bc(conj Ic ZeroC))))).
Qed.
End Qz25cb.

Module Qz25cc.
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
Import Qz1cba Qz25bd Qz25c9 Qz25ca Qz21b1 Qz1a55 Qz204f Qz1a6b Qz25cb Qz24f6 Qz1f41 Qz21af Qz1f4e Qz22fe Qz13e7 Qzd62 Qzefc Qzf0a Qzdb Qz1 Qz120d Qz2be Qz150 Qz1b09 Qz2e3 Qzd8a Qz113c Qz11f8 Qzd57 Qz11fc Qz17 Qz1208 Qz47a Qz487 Qzed4 Qz47f Qz1af8 Qz50 Qz13e8 Qz843 Qz1b90 Qz5 Qz67b Qz11f1 Qze5f Qz1197 Qz162 Qze1d.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem message_descriptor (start head x s u v:S) child rec parent previous kind message rest p o cell dir floor packet stop kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,previous)::rest) ->epilogue_protected x s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent s parent previous) ->
has_word u(strlit "child")child ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
has_word u(strlit "out_start")(load_table(memory s)rec 72) ->has_word u(strlit "out_size")(load_table(memory s)rec 80) ->
(o=None ->selected_output_range v scratchStart(w2n previous)) /\
forall ws item,live_cache s ws item ->
forall base len q,cache_regions ws item base len ->contained_word base len q ->w2n q+8<=w2n bs ->
memory v q=memory s q.
Proof.
intros builder G Bx Chain Prot Before After M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Fence Pl Bo Frame Ch Which Arm Flow Layout Off Size.
pose proof Stack as(Ev & Rc & _);unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Code:code u=code s)by exact(f_equal (@code _ _) Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply beacon_heap_transfer;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(parent_switch_index s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia) Saved (proj1 Joint))). }
assert(Bu:placed_frame_buffer u parent).
{ apply(buffer_fields_transfer s u parent);[rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ eapply reserved_chain_frame;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0 [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(switched_return_bank start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
pose proof(storage_switch start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u parent previous Frame Layout)as Lu.
split.
{ intro E;subst o.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu)as Sites.
exact(saved_output_range head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint Act Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf). }
intros ws item Cache base len q Region Within Bound.
destruct Which as[->| ->].
- destruct(failed_arm_result_entry s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
rewrite (result_early bs pl rows n bo arr tx log builder msg fence first c v failed_message_result parent previous o
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow q Bound).
pose proof(mapped_preserved _ _ _ _ Roll Mu)as Ma.
assert(Ac:active_child a parent).
{ unfold active_child;rewrite <-(failed_accounting_key a c None _ (proj1 Ma) Account);exact(proj1(proj1 Ic)). }
rewrite(failed_accounting_frame a c parent None (proj1 Ma) Ac Account q).
2:{ intros i I;apply scratch_frame_slot_disjoint;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|].
destruct(proj1(proj1(proj1 Joint)))as(hp & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Max;lia. }
destruct Joint as(_ & (ev & rec0 & aa & ak & Fc & _ & _ & (Ev & _) & _ & (limit & Rows) & Links) & _).
unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
assert(Ru:child_access_rows u limit child aa ak).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u limit aa Mem Dom Byte Ra)(conj(truncate_row_data s u limit ak Mem Dom Byte Rb)Sep)))))). }
destruct Lu as(w & row & _ & _ & _ & _ & _ & Prefix & _).
assert(Cu0:live_cache u ws item).
{ destruct Cache as(h & H & Alg & Max & Floor0 & Ready).
exists h;split;[unfold heap_ptr_at;rewrite Keys by(right;now left);exact H|].
refine(conj Alg(conj Max(conj Floor0 _))).
refine(cache_regions_frame s u h h ws item Ready (N.le_refl _) _ Dom Byte _).
- rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros;rewrite Mem;reflexivity. }
destruct(live_cache_unique u ws item w row Cu0(proj1 Prefix))as(-> & ->).
rewrite <-Mem.
exact(rollback_cache_word u a child limit aa ak ws item kb bs pl rows n bo arr tx log builder msg fence first
Mu Ch Fc Ru (child_message_links_frame s u child msg Mem Links) Roll Prefix base len q Region Within).
- destruct(returned_arm_result_entry head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).
rewrite(result_early bs pl rows n bo arr tx log builder msg fence first c v cleanup_result parent previous o
(or_intror eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow q Bound).
rewrite <-Mem.
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L).
apply(protected_success_word u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu hp old fresh warm
(conj (proj1 L)(proj2 Iu)) Succ).
left;right;lia.
Qed.
End Return.
End Qz25cc.

Module Qz25cd.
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

Import Qz485 Qz2f5 Qz1 Qz352 Qz151 Qz2be Qz2bc Qz46 Qze5 Qz2bf Qz2b8 Qzd8a Qz47d Qz17 Qz487 Qz47f Qz7e Qz5 Qz47c Qz11f1 Qz2b7 Qz131.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (base:S)(parent prev cell:word 64).
Context (Gap:w2n prev+104<=w2n parent)(Limit:w2n cell+8<=scratchStart).
Let Good:=fun s:S=>memory s cell=memory base cell.
Lemma descriptor_copy(s t:S):
frame_record parent ->mapped s ->(w2n parent)+32<dimword 64 ->selected_output_range s scratchStart (w2n prev) ->
evaluate(cleanup_copy,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(selected_copy_frame s t scratchStart (w2n prev)(proj1 M) ltac:(lia) Range Run)as K.
unfold Good in *;rewrite K by(now left);exact Gi.
Qed.
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.
Lemma descriptor_release(s t:S) r:
mapped s ->frame_record parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
evaluate(cleanup_release,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
unfold Good in *;rewrite HK by lia;exact Gi.
Qed.
Lemma descriptor_before_release root(start s t:S) kind r:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart (w2n prev))) ->
evaluate(dispatch_before_release,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->selected_output_range u scratchStart (w2n prev))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms failed_message_arm u o (or_introl eq_refl)Arm Pick OK)|apply(Arms returned_message_arm u o (or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u (Some q) Pick Flow)).

- destruct(Transfer u None Pick (or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(descriptor_copy u t Fr
(mapped_preserved _ _ _ _ Pick M) End (Imp eq_refl) Run Gu).
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run).
Qed.

Theorem descriptor_message_dispatch root(start s t:S) kind r:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record parent ->active_child s parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart (w2n prev))) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>descriptor_before_release root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(descriptor_release u t _
Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.

End Dispatch.
End Qz25cd.

Module Qz25ce.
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
Import Qz1cb6 Qz1cba Qz21b1 Qz1f41 Qz25c0 Qzdb Qz2f5 Qz46 Qz1c5 Qz17 Qzefa Qz9fa Qz5 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Even if the witness table has grown, only its descriptor is needed
   to compare the array extents of two independently valid layouts. *)
Definition descriptor_change (x y:S) ws tab:Prop:=
gas_cell y ws 32<>gas_cell x ws 32 \/
exists i,List.In i [0;8;32;40;48;80] /\gas_cell y tab i<>gas_cell x tab i.

Lemma descriptor_same (x y:S) ws item next:
live_cache x ws item ->live_cache y ws next ->
~descriptor_change x y ws (table_address item) ->item=next.
Proof.
intros(top & _ & _ & _ & _ & K & (_ & P) & _ & _ & B' & W' & S' & T')
(stop & _ & _ & _ & _ & Key & (_ & Slot) & _ & _ & B & W & St & T) No.
assert(Same:table_address next=table_address item).
{ assert(E:gas_cell y ws 32=gas_cell x ws 32)by(apply NNPP;intro N;apply No;now left).
rewrite P,Slot in E;now injection E. }
assert(Keep:forall i,List.In i [0;8;32;40;48;80] ->
read_table_word y (table_address item) i=read_table_word x (table_address item) i).
{ intros i I;unfold read_table_word;f_equal;apply NNPP;intro N;apply No;right;exists i;auto. }
pose proof(read_reusable_instance x top item
(conj B'(conj W'(conj S'(fresh_contents_reusable _ _ _ _ _ _ T')))))as X.
pose proof(read_reusable_instance y stop next
(conj B(conj W(conj St(fresh_contents_reusable _ _ _ _ _ _ T)))))as Y.
rewrite Same in Y;unfold read_table_instance in Y;repeat rewrite Keep in Y by(cbn;tauto).
exact(eq_trans(eq_sym X)Y).
Qed.

Definition cache_header_write (x y:S)(pl bs:word 64):Prop:=
exists ws item,live_cache x ws item /\w2n pl+64<=w2n ws /\
w2n ws+40<=w2n(table_address item) /\w2n(table_address item)+88<=w2n bs /\
descriptor_change x y ws (table_address item).

Lemma pop_header_write (start x y en z:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:
mapped x ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(exists w q,live_cache x w q /\live_cache en w q) ->
(forall a,w2n a+8<=w2n bs ->memory y a=memory z a) ->
~cache_step x y pl bs msg ->cache_header_write en z pl bs.
Proof.
intros M Run (ws & item & _ & _ & PW & Placed & Loc & (Cache & _) & _)
(w & next & _ & _ & _ & _ & _ & (New & _) & _) (w0 & q & Before & Entry) Tail Fail.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & (_ & At) & _ & Base & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_iteration,dec_clock x) (proj1 M) eq_refl _ _ Run)as Eq.
change(FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in At;rewrite Id in At;injection At as ->.
destruct(live_cache_unique x ws item w0 q Cache Before)as(-> & ->).
exists ws,item;refine(conj Entry(conj PW(conj Base(conj End _)))).
apply NNPP;intro No.
assert(Changed:descriptor_change en y ws (table_address item)).
{ apply NNPP;intro Same;apply Fail.
pose proof(descriptor_same en y ws item next Entry New Same)as E;subst next.
exists hp,ws,item,item;refine(conj Ptr(conj Cache(conj Loc(conj _ New)))).
intros X Away _;exact Away. }
apply No.
assert(Keep:forall b i,w2n b+i+8<=w2n bs ->gas_cell y b i=gas_cell z b i).
{ intros b i Bound;unfold gas_cell;apply Tail;rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
destruct Changed as[Slot|(i & I & Diff)].
- left;rewrite <-Keep by lia;exact Slot.
- right;exists i;split;[exact I|];rewrite <-Keep by(cbn in I;lia);exact Diff.
Qed.
End Qz25ce.

Module Qz25cf.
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
Import Qz1cba Qz25bd Qz25cc Qz25cd Qz1a55 Qz204f Qz1a6b Qz1f41 Qz25ce Qzd62 Qzdb Qz34d Qz150 Qz46 Qz2e3 Qzd8a Qzd57 Qz17 Qz2053 Qz5 Qz67b Qz9fd.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem ordinary_descriptor_safe (start head x s t:S) child rec parent previous kind message rest result cell dir floor packet stop kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,previous)::rest) ->epilogue_protected x s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
kind<>n2w 2 ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qz34d.finish_body,s)=(Some result,t) ->
~cache_header_write s t pl bs.
Proof.
intros builder G Bx Chain Prot Before After M Gs Entry Act Cur Link Ahead Fence Pl Bo Layout Kind Flow Run
(ws & item & Cache & Early & Base & EndTab & Damage).
pose proof Entry as(Joint & c & r & par & prev & kind0 & m & Stack & Lk & _ & Above & Saved & Fr & Low & Gap & _).
pose proof Stack as(Ev0 & Rc & _);unfold active_child in Ev0;rewrite Act in Ev0;injection Ev0 as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(Pa & Pr & _).
pose proof Lk as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words s t child rec parent previous kind message result OK Cur Act Link Kind Run)
as(u & last & At & Ev & Rc & Ch & Ki & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Limit:w2n bs<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & BT & TF & FM & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Keep:forall b len q,cache_regions ws item b len ->contained_word b len q ->w2n q+8<=w2n bs ->
memory t q=memory s q).
{ intros b len q Region Within Bound.
rewrite <-(f_equal memory End:memory last=memory t).
refine(descriptor_message_dispatch s parent previous q Gap ltac:(lia) Qz34d.finish_body s u last kind result Mu Ki Kind At Fr Ev
ltac:(change(dimword 64)with 18446744073709551616;lia) _ Flow Dispatch).
intros p v o Which Site Arm Good.
destruct(message_descriptor bs pl rows n bo arr tx log buf address msg fence first lo
start head x s u v child rec parent previous kind message rest p o cell dir floor packet stop kb
Bx Chain Prot Before After M Gs Entry Act Cur Link Ahead Fence Pl Bo Frame Ch Which Arm Good Layout Off Size)as(Range & Words).
exact(conj(Words ws item Cache b len q Region Within Bound)Range). }
destruct Damage as[Bad|(i & I & Bad)];apply Bad;unfold gas_cell.
- refine(Keep ws 40 _ (or_introl(conj eq_refl eq_refl)) _ _);
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
- refine(Keep (table_address item) 88 _ (or_intror(or_introl(conj eq_refl eq_refl))) _ _);
unfold contained_word;cbn in I;rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Return.
End Qz25cf.

Module Qz25d0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2464 Qz21eb Qz21ea Qz2466 Qz2467 Qz2463 Qz1924 Qz1979 Qz1a55 Qz22f7 Qzd62 Qzdb Qz3 Qz1 Qz1a6f Qz2462 Qz48c Qz486 Qz44f Qz34d Qze5 Qzd8a Qz324 Qz15e6 Qzd57 Qz17 Qz7e Qz50 Qzefa Qzd6c Qz5 Qz67b Qz9fd Qz162.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate guest_table.
Import Parameters.
Lemma replay_early {F}(x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:
@beacon_live F bs pl rows n bo arr tx log buf address msg fence first lo x ->
group_pass x y log ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a.
Proof.
intros (prior & Rx & Floor) Pass a Low High.
pose (builder:=BuilderKeyBuffer buf).
pose (owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof Rx as(rn & L & State).
pose proof State as(_ & _ & _ & _ & Rt & _).
pose proof State as(_ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each & _).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).

assert(Clear:forall top r,heap_ptr_at x top ->reusable_instance_ready x top r ->
registered_storage_table prior(table_address r) ->forall c k,instance_segments r c k ->segment_apart early span c k).
{ intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q & I & A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q & Away).
assert(q=r)by exact(reusable_address_unique x h top q r Q Ready A);subst q.
exact(Away _ _ _ _ E Seg). }
refine(proj1(replay_protected_region x y bs pl rows n bo arr tx log address builder msg fence first prior owns early span Rx Rt E Pass Clear) a _).
unfold contained_word,early,span;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Theorem caught_deposit_early(s en z h last t:state 64 F) child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
w2n bs<=scratchStart ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(recovery_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(recovery_live head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).
destruct(handler_replay_path h u Mh Restore)as(e & w & E & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu & Pres) & High & Replay & Records & Pass).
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
intros Bound a L H.
rewrite(recovery_low u t child Fr Change a ltac:(lia)).
rewrite(replay_early h u bs pl rows n bo arr tx log buf address msg fence first _ Lh Pass a L H).
exact(recovery_low s h child Fr Fee a ltac:(lia)).
Qed.
Theorem deposit_early (s en mid:state 64 F)child message empty:
code s=guest_table ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s creation_finish_prefix en ->has_word en(strlit "kind")(n2w 2) ->
has_word en(strlit "child")child ->has_word en(strlit "msg")message ->
evaluate(creation_finish_prefix,en)=(None,mid) ->
w2n bs<=scratchStart ->
returned_deposit s en mid child message \/
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory mid a=memory en a).
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Bound.
destruct(classic(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(creation_failed_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)
as(_ & _ & _ & _ & Pass).
exact(replay_early en mid bs pl rows n bo arr tx log buf address msg fence first _ Le Pass). }
destruct(deposit_frames _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(caught_deposit_early en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Bound).
Qed.
End Handler.
End Qz25d0.

Module Qz25d1.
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

Import Qz25cd Qzdb Qzd9 Qz2f5 Qz1 Qz488 Qz352 Qz151 Qz2be Qze5 Qzd8a Qz47d Qz17 Qz47f Qz50 Qz5 Qz131.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (base:S)(parent prev q:word 64).
Context (Gap:w2n prev+104<=w2n parent)(Limit:w2n q+8<=scratchStart).
Let Good:=fun s:S=>memory s q=memory base q.
Lemma failed_descriptor_choice (s t:S) child empty o:
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160<>panSem.Word(n2w 0) ->
(forall x u,state_frame x=state_frame s ->has_word x(strlit "child")child ->
evaluate(failed_message_arm,x)=(o,u) ->Good u) ->
evaluate(dispatch_before_release,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s create_dispatch_guard=Some(ValWord(n2w 1))) by(unfold create_dispatch_guard;cbn [eval];rewrite Kind;reflexivity).
let other:=eval cbv delta [dispatch_before_release finish_dispatch] iota beta zeta in (match dispatch_before_release with If _ _ b=>b|_=>panLang.Skip end) in change(evaluate(If create_dispatch_guard create_dispatch other,s)=(o,t)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite G in Body.
change(evaluate(create_dispatch,s)=(o,t)) in Body;rewrite(proj1 create_choice_shape) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body.
change(eval s(Var Global(strlit "evm_empty"))) with (FLOOKUP(globals s)(strlit "evm_empty")) in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals (locals s |+ (strlit "empty", ValWord empty)) s) with x in Body.
destruct(evaluate(create_choice,x)) as[r v] eqn:Choice;injection Body as <- <-.
assert(Cx:has_word x(strlit "child")child) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0)):exp 64).

rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn [evaluate_body] in Choice;fold test in Choice.
assert(Read:exists err,eval x(child_gas_load 160)=Some(ValWord err)).
{ unfold test in Choice;cbn [eval] in Choice;destruct(eval x(child_gas_load 160)) as[[[w]| | ]|] eqn:R;try(eexists;reflexivity);injection Choice as <- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err & E).
pose proof(read_cell_word _ _ _ _ (Qz1.increment_eval x _ _ (n2w 160) Cx) E) as Cell.
assert(NZ:err<>n2w 0)by(intro Z;subst err;exact(Flag Cell)).
assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn [eval];rewrite E;cbn [ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity).
rewrite T in Choice.
exact(Arm x v eq_refl Cx Choice).
Qed.

Theorem failed_descriptor_dispatch (s t:S) child empty r:
mapped s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160<>panSem.Word(n2w 0) ->
frame_record parent ->active_child s parent ->
(forall x u o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
evaluate(failed_message_arm,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(dispatch_before_release,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(failed_descriptor_choice s u child empty o K Ch Empty Flag
(fun x z E C R=>Arms x z o E C R F) B F). }
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[out|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(descriptor_release base parent prev q Gap Limit u t _ Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qz25d1.

Module Qz25d2.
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
Import Qzd6b Qzefc Qzf0a Qz47e Qz3 Qz1 Qzf16 Qze5 Qz17 Qz47f Qz1c2f Qz1aa7 Qz10 Qzd6c Qz5 Qz67b Qzc.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Lemma rollback_early_word {F}(s t:state 64 F) child bound account storage bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M Ch Fr Access Links Call C a L H.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

pose proof(child_access_rows_frame s en bound child account storage eq_refl Access)as Ra.
pose (O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(E:O(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
destruct(source_work_total statement_steps (function_body guestFn_rollback_child_access)en)as(k & Debit).
destruct(owned_access_rollback en last bs tx msg fence first O child bound account storage ret k M Name Fr Ra Links (owning_state_frame s en bs tx msg fence first O eq_refl C) BsR TxR MsgR Body Debit)
as(_ & Own & Keep & _).
refine(Keep _ _ a E _).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz25d2.

Module Qz25d3.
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
Import Qz245f Qz2469 Qz2467 Qz25d0 Qz25c9 Qz25d1 Qz1979 Qz1a55 Qz245e Qz2014 Qz2468 Qz1a6b Qz25cb Qz25d2 Qz246c Qz24f2 Qz2304 Qzd62 Qzefc Qzf0a Qzdb Qz120d Qz34d Qz46 Qzd8a Qz113c Qz11f8 Qzd57 Qz1ad0 Qz17 Qz1208 Qz47a Qzed4 Qz47f Qzef9 Qz50 Qzf0b Qz5 Qz1197 Qze1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem failed_creation_early (before s z head:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
@beacon_live HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
return_bank s parent prev ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
evaluate(Qz34d.finish_body,s)=(Some result,z) ->
~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
forall q,88<=w2n q ->w2n q+8<=w2n bs ->memory z q=memory s q.
Proof.
intros M Gs Ls Fit Before After LowLog Ord Bank (Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & _)
(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & Cur & EnLink) Flow Run Fail q Lq Bound.
pose proof Cur as R.
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
destruct(creation_cut s z child rec parent prev message result (proj1 M) Flow Cur A EnLink Run)
as(en & mid & Path & Frame & K & Ch & Ms & Pre & Next).
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s en Frame Ls)as Le.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
pose proof(f_equal (@memory _ _)Frame:memory en=memory s)as Men.
assert(Ae:active_child en child)by(change(active_child(state_frame en)child);rewrite Frame;exact A).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal (@globals _ _)Frame:globals en=globals s);exact Empty).
destruct(deposit_outcome head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en mid child message ew (proj1 M) Me Ge Le Fit Before After LowLog Ord Fc Ae Ee Path K Ch Ms Pre)
as[Normal|(Gm & Protection & Records & Flag & Pres & Replay)].
{ exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))). }
assert(LimitQ:w2n bs<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & oa & fa & wa & _ & _ & Cap & BT & TF & FM & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
destruct(deposit_early head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en mid child message ew (proj1 M) Me Ge Le Fit Before After LowLog Ord Fc Ae Ee Path K Ch Ms Pre LimitQ)
as[Normal|Early].
{ exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))). }
assert(R8:gas_cell mid rec 8=panSem.Word prev).
{ rewrite <-L8;unfold gas_cell;rewrite <-Men;apply(proj1 Protection).
- rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia.
- apply(recovery_away child _ Fc);left;rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia. }
destruct(Next R8)as(u & last & At & Ev & Rc & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer).
pose proof(recovery_from_frame s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep & Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a H(recovery_away child a Fc(or_intror L)))).
assert(St:startup_stack mid child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(recovery_stack s mid child child Safe Fc (or_introl eq_refl) Pl). }
set(builder:=BuilderKeyBuffer buf)in *.
destruct(replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay
(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:joint_live bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_buffer s mid child child Safe Fc (or_introl eq_refl) B).
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_links s mid child child Safe Fc (or_introl eq_refl) msg Cells Links). }
pose proof(recovery_links s mid child parent Safe Fr (or_intror Above) msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(mapped_preserved _ _ _ _ Pre ltac:(change(mapped(state_frame en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160<>panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Flag. }
rewrite <-(f_equal (@memory _ _) End:memory last=memory z).
refine(failed_descriptor_dispatch s parent prev q Gap ltac:(lia) u last child ew result
Um Ku Cu Eu Fu Fr Ev _ Flow Dispatch).
intros x y o Eq Name Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:placed_frame_buffer x parent).
{ apply(buffer_fields_transfer mid x parent);[rewrite(f_equal (@globals _ _)X:globals x=globals(switch_parent mid parent prev));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr (or_intror Above) Buf). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:gas_cell x parent 216=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal (@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal (@be _ _)X:be x=be mid);reflexivity. }
destruct(failed_arm_result_entry mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
rewrite(result_early bs pl rows n bo arr tx log builder msg fence first c y failed_message_result parent prev o
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC Tail Ok q Bound).
pose proof(mapped_preserved _ _ _ _ Roll Mx)as Ma.
assert(Ac:active_child a parent).
{ unfold active_child;rewrite <-(failed_accounting_key a c None _ (proj1 Ma) Account);exact(proj1(proj1 Ic)). }
rewrite(failed_accounting_frame a c parent None (proj1 Ma) Ac Account q).
2:{ intros i I;apply scratch_frame_slot_disjoint;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia]. }
destruct Jm as(_ & (ev & rec0 & aa & ak & Fch & _ & _ & (Ev0 & _) & _ & (limit & Rows) & Links) & _).
unfold active_child in Ev0;rewrite(proj1 St)in Ev0;injection Ev0 as <-.
injection View as Mem0 Dom Byte.
assert(Ru:child_access_rows x limit child aa ak).
{ destruct Rows as(A0 & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite MemX;exact(conj A0(conj B(conj Wa(conj Wb
(conj(truncate_row_data mid x limit aa MemX Dom Byte Ra)(conj(truncate_row_data mid x limit ak MemX Dom Byte Rb)Sep)))))). }
rewrite(rollback_early_word x a child limit aa ak bs pl rows n bo arr tx log builder msg fence first
Mx Name Fc Ru (child_message_links_frame mid x child msg MemX Links) Roll (proj1(proj1(proj2 Ix))) q Lq Bound).
rewrite MemX,Early by assumption;now rewrite Men.
Qed.
End Qz25d3.

Module Qz25d4.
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
Import Qzd6b Qz1ef0 Qz1eee Qz3 Qz1 Qz436 Qz1aa8 Qz1aa4 Qz60f Qz7e Qz12f9 Qz1a3 Qzd6c Qzf0b Qz5 Qz67b Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Definition setter_band {F}(x y:state 64 F)(ws bs:word 64):Prop:=
forall q,w2n ws<=w2n q ->w2n q+8<=w2n bs ->memory y q=memory x q.

Lemma band_owns {F}(s:state 64 F) ws bs pl rows n bo arr tx log builder msg fence first:
88<=w2n ws ->w2n ws+40<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning s bs tx msg fence first
(fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ (b=ws /\len=40)).
Proof.
intros Low End RM.
destruct RM as(h & os & fs & warm & Ptr & A & Cap & BT & TF & FM & MF & FH & B & T & Old & Fresh & Warm & (Each & Pair) & N & Fit).
exists h,os,fs,warm;do 13(split;[assumption|]).
split;[split;[|exact Pair]|split;[exact N|]].
- intros r I;destruct(Each r I)as(R & Away);split;[exact R|].
intros b len c size [Own|(-> & ->)] Seg;[exact(Away _ _ _ _ Own Seg)|].
pose proof(Away (n2w 88)(w2n bs+80-88) c size ltac:(left;left;right;right;right;right;right;split;reflexivity) Seg)as Clear.
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
- intros b len [Own|(-> & ->)];[exact(Fit b len Own)|lia].
Qed.

Theorem get_account_band input ctxt initial k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
setter_band s t ws bs.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Low End RM.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose (O:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ (b=ws /\len=40)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;split;reflexivity).
pose proof(band_owns s ws bs pl rows n bo arr tx log builder msg fence first Low End RM)as Tables.
destruct(ProofBatch0088.Qz1ef0.tracked_account ws input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(cache_witness_tri ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)
as(_ & _ & Keep).
intros q L H;apply Keep;split;[exact L|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz25d4.

Module Qz25d5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e5b Qz993 Qzd6b Qz2525 Qz1979 Qz1a55 Qz1a69 Qz25d4 Qzd62 Qzdb Qz3 Qz1 Qz17e Qz16f4 Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz50 Qzefa Qzdeb Qz1e7c Qz15f0 Qz11a1 Qz5 Qz67b Qz1227 Qz9fd Qz1d Qz9ec Qz1612 Qz6b7 Qz6b0 Qz162 Qzd66 Qz889 Qze55 Qze1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem clear_buffer_band (ws:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
88<=w2n ws ->setter_band s t ws bs.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf) PL After Bo Arr Floor (Lo & Hi) Gap Key Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _).
pose proof(w2n_lt hp)as Dim.
destruct(storage_key_range s t (block_key_address bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl & W).
intros Low a Lw End;apply W;lia.
Qed.
Theorem clear_mark_band (ws:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped s ->G s ->Live s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
88<=w2n ws ->setter_band s t ws bs.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf) After Order K Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & Ts & _ & Tx & _).
set(builder:=BuilderKeyBuffer buf).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx (table_address item) key (proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(clear_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm _ Lay (proj2 Slot))
as(r & Addr & Ready & Apart).
rewrite <-Addr in T.
pose proof(reusable_ready_frame s en hp r Entry Ready)as Re.
intros Low a Lw End.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
apply(separated_row_set_word en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
exists (n2w 88),(w2n bs+80-88).
refine(conj _ (conj _ (conj _ (conj (proj1(apart_as_segments _ r)Apart (n2w 88) (w2n bs+80-88) (or_introl E)) _))));
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem clear_delete_band (ws:word 64) {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
gas_cell s tx 32=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached Qz1d.entry_call start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
88<=w2n ws ->setter_band s t ws bs.
Proof.
intros G Live Ms Gs Ls.
pose proof Ls as
(prior & (rn & L & N & C & D & Tg & R & O & E & Cv) & Pf).
intros PL Before After Bo Arr Floor Slot T K At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:base log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
pose proof(Fields spec tab Member Slot)as Gap.
pose proof D as(h0 & outer & rws & _ & _ & Id & (_ & Sl & _ & _ & H0 & _ & J & Cap & (Tr & LogO & _) & _) & _).
pose proof(heap_fold s hp h0 H H0)as Eq;subst h0.
pose proof(proj2 Sl)as S0;rewrite Slot in S0;injection S0 as Eq;subst tab.
assert(Bound:w2n tx+72<=w2n address)by congruence.
assert(FitLog:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(returning_jdel_writer_frame Qz1d.entry_call start s t hp log (table_address outer) key rn ret M H Lim FitLog J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
{ intros _ q _ _;now rewrite(f_equal fst Same:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
assert(Rs:truncate_row en next outer).
{ apply(truncate_row_raise_bound en hp next outer);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp outer Tr De Be).
intros b len a Seg C0.
pose proof(row_segments_below s hp outer b len Tr Seg).
pose proof(journal_before_linked_row s hp log outer Tr LogO log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
destruct(replay_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L (table_address outer)
Lay E Cv ltac:(left;exists 32;split;[cbn;tauto|exact Slot]))as(r & Addr & Ready & Apart).
assert(r=outer)by(exact(reusable_address_unique s hp hp r outer Ready(proj1 Tr)Addr));subst r.
pose proof(runtime_delete_writes en fin outer next rv (proj1 Rs)(proj1 Me)Te Ev)as W.
intros Lws a Lw End.
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c & k & Hit & Aw).
pose proof(Apart (n2w 88)(w2n bs+80-88) c k (or_introl Early) Hit)as Clear.
unfold contained_word,segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
- apply Jf;[left;lia|lia].
Qed.
End Qz25d5.

Module Qz25d6.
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
Import Qz993 Qz25d5 Qz2523 Qz2529 Qz2520 Qz2526 Qz2521 Qz2509 Qz1979 Qz1a55 Qz25d4 Qz2508 Qzdb Qz3 Qz1 Qzd57 Qz17 Qzdfe Qz7e Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz6b7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear := (function_body guestFn_destroy_storage).

Theorem clear_band_effects (ws:word 64) input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Write:=fun x y=>Step x y /\gas_cell y tx 32=gas_cell x tx 32 /\setter_band x y ws bs in
mapped start ->mapped s ->reached Qz1d.entry_call start clear s ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->storage_key_order bs tx ->
evaluate(clear,s)=(Some(panSem.Return ret),t) ->
88<=w2n ws ->Step s t /\setter_band s t ws bs.
Proof.
intros D start G Live Step Write Map M Site Gs Ls PL Before After Output Array Floor Order Body Base.
assert(Buf:forall x y v,mapped x ->G x ->Live x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
evaluate(function_body guestFn_sk_make,x)=(Some(panSem.Return v),y) ->
w2n(block_key_address bs)+64<=w2n log ->Write x y).
{ intros x y v Mx Gx Lx Key Run Gap.
destruct(clear_buffer head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia) Array ltac:(lia) Order Gap Key Run)as(A & B & _).
exact(conj A(conj B(clear_buffer_band ws head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia) Array ltac:(lia) Order Gap Key Run Base))). }
assert(Mark:forall x y,mapped x ->G x ->Live x ->has_word x(strlit "k")(block_key_address bs) ->
evaluate(mark_read_call 24 "k",x)=(None,y) ->Write x y).

{ intros x y Mx Gx Lx K Run.
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(A & B & _).
exact(conj A(conj B(clear_mark_band ws head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run Base))). }
assert(Delete:forall x y v tab key,reached Qz1d.entry_call start(function_body guestFn_jdel)x ->
mapped x ->G x ->Live x ->gas_cell x tx 32=Word tab ->
has_word x(strlit "t")tab ->has_word x(strlit "key")key ->
evaluate(function_body guestFn_jdel,x)=(Some(panSem.Return v),y) ->Write x y).
{ intros x y v tab key Hit Mx Gx Lx Slot T K Run.
destruct(clear_delete start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run)as(A & B & _).
exact(conj A(conj B(clear_delete_band ws start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run Base))). }
pose proof(proj1(proj1 Gs))as(_ & _ & _ & _ & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof Ls as(_ & (_ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & _) & _) & _) & _).
destruct(clear_storage_key input ctxt s0 k s clear s bs tx log D Site (reached_root _ _) Bs Ts J BT)as(Key & Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A & I & Wx)(B & K & Wy);exact(conj(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)(fun a L C=>eq_trans(Wy a L C)(Wx a L C)))). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx & Lx & _) & _).
apply(Join x y W);split.
- exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia) Array ltac:(lia) x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
intros a L C;now rewrite(f_equal fst E:memory y=memory x). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Buf x y v Mx Gx Lx K Run Gap))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Mark x y Mx Gx Lx K Run))).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & Eq & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Delete x y v tab key (reached_trans _ _ _ _ _ _ Site Hit) Mx Gx Lx (eq_trans Eq Sl) T K Run))).
- exact(Lift s M(conj(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl (fun _ _ _=>eq_refl)))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S & _ & W);exact(conj S W).
Qed.
End Qz25d6.

Module Qz25d7.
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
Import Qz2509 Qz1979 Qz1a55 Qz25d4 Qz2508 Qzd62 Qzdb Qz3 Qz18f1 Qz18f2 Qz1 Qzd57 Qz17 Qz2ff Qz7e Qz50 Qz51 Qz1eb5 Qz5.
Open Scope N_scope.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).
Local Lemma lookups:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.

Theorem commit_band (ws:word 64) (s t:state 64 F) key ret:
mapped s ->G s ->Live s ->has_word s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->
gas_cell x tx 16=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")key ->has_word x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y /\setter_band x y ws bs) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y /\setter_band x y ws bs) ->
Step s t /\setter_band s t ws bs.
Proof.
intros M Gs Ls Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step s y /\setter_band s y ws bs).
assert(Lift:forall x,mapped x ->Step s x ->setter_band s x ws bs ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx & Lx & _).
split;[|intros a L C;rewrite(f_equal fst E:memory y=memory x);exact(Wx a L C)].
exact(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(returning_indexed_commit_frame s t ret P(proj1 M) _ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx & Wx).
assert(Next:Step x y /\setter_band x y ws bs ->P(state_frame y)).
{ intros (Sy & Wy).
pose proof(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx Sy)as St.
exact(Lift y(mapped_preserved _ _ _ _ Eval Mx)St (fun a L C=>eq_trans(Wy a L C)(Wx a L C))). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+ rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof Sx as(Gx & _);destruct(proj1(proj1 Gx))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands s x tx(proj1 M)Site Ts)as(tab & k & value & _ & Slot & T & _ & V).
exact(Journal x y v tab value Site Mx Sx Slot T(modify_state_commit_journal_key s x key(proj1 M)Addr Site)V Eval).
+ rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;split;[|intros a L C;now rewrite(f_equal fst E:memory y=memory s)];exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End Qz25d7.

Module Qz25d8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz1979 Qz1a69 Qzd62 Qzdb Qz3 Qz1 Qzd57 Qz17 Qz2ff Qz7e Qz50 Qzefa Qzddf Qz15f0 Qz11a1 Qz5 Qz67b Qz1227 Qz9fd Qz1d Qz162 Qze55 Qze1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem owner_band {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first (packet:word 64) address off tab key value ret:
let builder:=BuilderKeyBuffer buf in
mapped start ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In off [16;48;64] ->gas_cell s tx off=Word tab ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz1d.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros builder Ms (prior & (rn & L & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & Cv) & _)
Before After Field Slot T K V At Run.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz1d.entry_call start s t hp log tab key value ret M H Lim Fit Journal Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(replay_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv ltac:(left;exists off;split;[cbn in Field;cbn;tauto|exact Slot]))as(r & Addr & Ready & Apart).
destruct(O hp rn H N off Field)as(q & Sq & Tr & Far & _).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1 Tr)Ready);congruence).
subst q.
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Rs:truncate_row en next r).
{ apply(truncate_row_raise_bound en hp next r);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp r Tr De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp r b len Tr Seg).
pose proof(Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
rewrite <-Addr in Te.
intros a Low High.
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply(separated_row_set_word en fin next r key value rv a (proj1 Rs) Hen (proj2 Span) Me Te Ke Ve Ev).
exists (n2w 88),(w2n bs+80-88).
refine(conj _ (conj _ (conj _ (conj (proj1(apart_as_segments _ r)Apart (n2w 88) (w2n bs+80-88) (or_introl E)) _))));
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- apply Jf;[left;lia|lia].
Qed.
End Qz25d8.

Module Qz25d9.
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
Import Qz1cb5 Qzd6b Qz2f9 Qz2a0 Qz1eee Qz2335 Qz25d4 Qz9b7 Qz3 Qz1 Qz250e Qz437 Qz436 Qz22 Qzea5 Qz186f Qz17 Qz946 Qz1aa8 Qz195 Qz1aad Qz2ff Qz60f Qz60 Qz7e Qz12f9 Qzf17 Qz50 Qzc2c Qza12 Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qzae9 Qz1d Qz162 Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_band input ctxt initial k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\setter_band s t ws bs.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Low End RM.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose (O:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ (b=ws /\len=40)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;split;reflexivity).
pose proof(band_owns s ws bs pl rows n bo arr tx log builder msg fence first Low End RM)as Tables.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz22.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qz1a3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(Qz186f.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
rewrite Bs in B;injection B as <-.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia) Hq Aq ltac:(lia) Sponge Nb Prior Read)
as(other & Hother & _ & _ & _ & _ & _ & _ & BK).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(resident_frozen (function_body guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as(Post & _ & Keep).
split;[exact Post|].
intros q L H;apply Keep;split;[exact L|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).
Theorem resident_getter_band input ctxt s0 k lower sys s t ws bs pl rows n bo arr tx log builder msg fence first key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
88<=w2n ws ->w2n ws+40<=w2n bs ->G s ->witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->setter_band s t ws bs.
Proof.
intros D start G main Map Sys Path U P Low EndWs Tables Work Sponge Phase Block Addr Run Time.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E;exact(runtime_msg_state_frame a b bs pl rows n bo arr tx log builder msg fence first E). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last /\setter_band en last ws bs).
{ intros en last v At E Ad GE Get.
pose proof(table_resident_key_frame s en tx 8 20 key E Phase)as Tx.
pose proof(table_resident_key_frame s en bs 72 20 key E Block)as Bs.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(optional_band input ctxt s0 k sys en last v lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys (Qz1a3.reached_trans _ _ _ _ _ _ Path At) U P Get ltac:(lia) Work Sponge key Tx Bs (Ad _ Addr) Low EndWs GE). }
pose proof(reached_root (function_body guestFn_get_account)s)as Visit.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid /\setter_band s mid ws bs).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
destruct Tm as(Tm & Kept).
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
intros q L H.
rewrite (f_equal (@memory _ _) (eq_trans Frame(direct_return_frame _ _ _ _ End)):memory t=memory u).
transitivity(memory b q);[|exact(Kept q L H)].
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|reflexivity].
assert(At:reached (function_body guestFn_get_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(hp & os & fs & warm & Ptr & A & Hi & BT & TF & FM & MF & FH & _).
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site Ptr A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
exact(Keep q ltac:(lia)).
Qed.
End Qz25d9.

Module Qz25da.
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
Import Qz1cb5 Qz22b1 Qz225b Qz1a68 Qz25d9 Qz25d4 Qz3 Qz1 Qz436 Qz1ebf Qz1192 Qz17 Qz60f Qz7e Qz12f9 Qzd6c Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem readable_band input ctxt s0 k lower sys s t bs pl rows n bo arr tx log builder msg fence first ws key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
beacon_reads s bs tx msg ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->setter_band s t ws bs.
Proof.
intros D start main Map Sys Path U P RM Reads Low End Work [Sep|Held] Addr Body Time;
assert(SB:w2n sponge_frontier<=w2n bs)by(pose proof(proj1 Work);lia).
- destruct Reads as(Cache & Idx & _).
assert(Mode:lookup_key s bs tx key).
{ destruct Sep as[L|H];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key (conj RM(conj Cache Idx)) L)|now left]. }
destruct(key_facts_of_lookup s bs tx key Idx Mode)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Body Time Work SB key Kp Kb Addr Low End RM).
- destruct(created_key_reads s bs tx msg fence first key Held (proj1(proj2 Reads)))as(Tk & Bk).
exact(resident_getter_band input ctxt s0 k lower sys s t ws bs pl rows n bo arr tx log builder msg fence first key ret
D Map Sys Path U P Low End RM Work SB Tk Bk Addr Body Time).
Qed.
End Qz25da.

Module Qz25db.
Import Qz46.
Import Qz436 Qz1a4a.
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
Import Qz66d Qz21e4 Qz2512 Qz2513 Qz2502 Qz1979 Qz1a55 Qz212d Qz1a6b Qz25d4 Qz2508 Qz2515 Qzd62 Qzdb Qz3 Qz1 Qz1853 Qz16f4 Qzd57 Qz400 Qz17 Qz2ff Qz7e Qz9ff Qz50 Qz1a3 Qzf0b Qz5 Qz67b Qz1e86 Qzde9 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Theorem hash_entry_band (s t:state 64 F)ptr len key st pad frontier ret:
mapped s ->G s ->Live s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
reached(function_body guestFn_set_code)s set_code_updates en /\
mapped en /\G en /\Live en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")len /\
has_word en(strlit "code")ptr /\has_word en(strlit "addr")key /\
(forall a,query_words hp 32 a ->contained_word hp 32 a) /\
hash_reservations s en bs tx msg fence first hp /\call_records s en tx msg /\replay_extension s en bs tx msg /\
epilogue_protected s en /\setter_band s en pl bs /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp & os & fs & ws & H & Al & Cap & BT & TF & FM & MF & FH & _).
destruct(hash_before_updates s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en & fin & Visit & Hash & Narg & Loc & Top & Span & Gl & D & B & W & Updates & End).
set(next:=heap_next hp(n2w 32))in *.
assert(Align:aligned 3 next)by exact(aligned_heap_next _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(beacon_read_heap head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
M Gs PL Before ltac:(lia) Output Array Floor H Top Align ltac:(lia) _ _ _ _ D B _).
5:{ intros a [Lo|[E|(_ & _ & Sfront & _)]] EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
- apply W;[lia|now left]. }
all:try intros [];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L;apply Band;lia).
pose proof(hash_live s en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) hp next
Before After H Align ltac:(lia) Gl D B Above Ls)as Le.
destruct(hash_resources s en bs pl rows n bo arr tx log builder msg fence first hp next
(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))
(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))
H Top Align Span Gl D B Above)as(P & C & R).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj (fun q L (U:w2n q+8<=w2n bs)=>Band q L ltac:(lia))(conj Updates End))))))))))))))).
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
End Hash.

Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(function_body guestFn_set_code).

Context (ws:word 64).
Let Q:=(fun x y:state 64 F=>setter_band x y ws bs).
Theorem setter_band_rule (Start:w2n pl<=w2n ws) (s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->G s ->Live s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(function_body guestFn_jset)x ->
mapped x ->Progress s x hash ->(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\Q x y) ->
(forall b x y v hash,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->Progress s x hash ->has_word x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\Q x y) ->
Step s t /\Q s t.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run Time Publish Account.
destruct(hash_entry_band head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor s t ptr len key st pad frontier ret M Gs Ls Code Len Addr Scratch Low Run)
as(en & fin & hp & Visit & Me & Ge & Le & Hash & Narg & Ptr & Key & Words & Own & C & R & High & Preserved & Updates & Back).
pose proof(setter_hash_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);exact T. }
assert(AfterCall:forall b x y v,reached set_code_updates en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x /\mapped x /\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose (I:=fun x=>Progress s x hp /\Q s x).
assert(Next:forall x y,I x ->Step x y /\Q x y ->I y).
{ intros x y (Px & X) (E & Y).
exact(conj(setter_advance head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)(fun q L U=>eq_trans(Y q L U)(X q L U))). }
assert(Move:forall x y,mapped y ->state_frame y=state_frame x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
- exact(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- intros a L W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(setter_updates en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates (conj Initial(fun q (L:w2n ws<=w2n q) U=>Preserved q ltac:(lia) U))).
- intros x (((Gx & _) & _) & _);destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
+ exact(setter_effect_alloc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+ intros q _ Bound;apply(table_older_words _ _ _ _ Frame).
destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as PtrHeap.
rewrite (heap_fold x h p H PtrHeap);lia.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Publish x y v tab desc hp Site Mx (proj1 Px) Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Account b x y v hp Which Site Mx (proj1 Px) (Inh key Key) Body Ty)). }
destruct(Move fin t (mapped_preserved _ _ _ _ Run M) Back Pfin)as((Eff & _) & Last);auto.
Qed.

End Rule.
End Qz25db.

Module Qz25dc.
Import Qz9e3 Qz891.
Import Qz436 Qz1a4a.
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
Import Qz66d Qz22b1 Qz1979 Qz1a55 Qz25da Qz2518 Qz25d4 Qz25db Qz24ff Qz2508 Qzd62 Qzdb Qz3 Qz1 Qz436 Qze5 Qz1ebf Qzd57 Qz400 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz12f9 Qz1a3 Qzf0b Qz5 Qz67b Qz1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_band_writers ws input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
witness_cache_after_workspaces start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab desc hash,reached main sys(function_body guestFn_jset)x ->
mapped x ->Progress s x hash ->setter_child x child rec bs tx msg ->
(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\setter_band x y ws bs) ->
(forall x y v hash,reached main sys(function_body guestFn_modify_state_commit)x ->
mapped x ->Progress s x hash ->setter_child x child rec bs tx msg ->has_word x(strlit "addr")key ->
evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\setter_band x y ws bs) ->
Step s t /\setter_band s t ws bs.
Proof.
intros D start G Live main Step Progress Work Base Prior Fit Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Publish Commit.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->setter_child x child rec bs tx msg).
{ intros x h ((_ & _ & Safe & _ & _ & Replay) & _);exact(setter_child_frame s x child rec bs tx msg Fr Safe Replay Child). }
refine(setter_band_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor ws Prior s t ptr len key st pad frontier ret lower M Gs Ls Code Len Addr Scratch Low Body (N.le_trans _ _ _ Time End) _ _).
- intros x y v tab desc h Hit Mx Px.
exact(Publish x y v tab desc h (reached_trans _ _ _ _ _ _ Path Hit) Mx Px (Keep x h Px)).
- intros b x y v h Which Hit Mx Px Key Run Ty.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Cx Key Run Ty)].
destruct Cx as(St & Buf & Links & Reads);destruct Px as((Gx & Lx & _ & Pass & _) & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(created_key_keep s x bs tx msg fence first key Pass K)]. }
split;[exact(proj1(readable_setter_get_account input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Lx Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run))|].
exact(readable_band input ctxt s0 k lower sys x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws key v
D Map Sys Site U P (runtime_tables_with_packet x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop (proj1(proj1 Gx)))
Reads Base Fit Work Ready Key Run Ty).
Qed.
End Qz25dc.

Module Qz25dd.
Import Qz9e3 Qz891.
Import Qz436 Qz1a4a.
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
Import Qz251e Qz25d6 Qz25d7 Qz22b1 Qz250b Qz250d Qz1979 Qz25d8 Qz24fe Qz1a55 Qz25d4 Qz25dc Qz24ff Qz2508 Qz244a Qz3 Qz1 Qz436 Qze5 Qz1ebf Qzd57 Qz400 Qz17 Qzdfe Qz60f Qz7e Qz12f9 Qz1a3 Qz5 Qz1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_band_complete ws input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
witness_cache_after_workspaces start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
Step s t /\setter_band s t ws bs.
Proof.
intros D start G Live main Step Progress Work Base Prior Fit Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body.
refine(setter_band_writers ws input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Work Base Prior Fit Map Sys Path U P Time Gs Ls Child PL Before After ltac:(lia) Array ltac:(lia) Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ _).
{ intros x y v tab desc hash Site Mx ((Gx & Lx & _) & Hash) _ Q T K V Slot Run _.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(hash_publication start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy & Regions & Records).
pose proof(hash_history start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q Before After Slot T K V At Run)as Ly.
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto) Slot T K V At Run)as(Safe & Replay & Preserved).
split;[|intros q L H;exact(owner_band start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto) Slot T K V At Run q ltac:(lia) H)].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
}
intros en fin rv hash Site Me ((Ge & Le & _ & ToEntry & _) & _) Ce Ke Run _.
assert(Keep:forall x,Step en x ->setter_child x child rec bs tx msg).
{ intros x (_ & _ & Safe & _ & _ & Replay);exact(setter_child_frame en x child rec bs tx msg Fr Safe Replay Ce). }
refine(commit_band head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) ws en fin key rv Me Ge Le Ke Run _ _).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx & Lx & _ & ToJournal & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(created_key_keep en x bs tx msg fence first key ToJournal
(created_key_keep s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(account_publication start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Gy & Ly & Regions & Records).
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto) Slot T K V (reached_trans _ _ _ _ _ _ Sys Here) Eval)as(Safe & Replay & Preserved).
split;[|intros q L H;exact(owner_band start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto) Slot T K V (reached_trans _ _ _ _ _ _ Sys Here) Eval q ltac:(lia) H)].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx & Lx & _).
exact(clear_band_effects ws input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Map Mx (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site Hit)) Gx Lx PL Before After Output Array Floor Order Eval Base).
Qed.
End Qz25dd.

Module Qz25de.
Import Qz9e3 Qz891.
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
Import Qz22b1 Qz252c Qz2467 Qz1979 Qz1a55 Qz242d Qz2468 Qz25d4 Qz25dd Qz24ff Qz252b Qzdb Qz3 Qz34d Qz436 Qze5 Qzd57 Qz17 Qzdfe Qz60f Qz7e Qz12f9 Qz1a3 Qz5 Qz1d Qz162 Qzde9 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem deposit_band ws input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
witness_cache_after_workspaces start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped en ->G en ->Live en ->setter_child en child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first en child ->gas_cell en child 112=panSem.Word message ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->

returned_deposit s en mid child message ->
setter_band en mid ws bs.
Proof.
intros D start G Live main Work LowWs Prior FitWs Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Loc Msg Fr Rlo Gap Ret.
destruct Child as((A & Cur & (ew & Empty) & Stack) & Buf & Links & Reads).
destruct(deposit_heap_entry head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) s en mid child message M A Fr Ge Le Ret)
as(x & y & rv & hp & len & key & At & Heap & Mx & Gx & Lx & Ax & H & Code & Len & Addr & Cell & _ & _ & Res & Calls & R & Safe & Zero & Body & Back & Dom & Byte).
assert(Sep:readable_key bs tx msg fence first x key).
{ destruct Loc as(pm & addr & Ptr & Field & Held & Where).
rewrite Msg in Ptr;injection Ptr as <-.
assert(E:gas_cell x message 32=gas_cell en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold gas_cell;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(recovery_away _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as <-.
destruct Held as[K|K];[now left|right;exact(created_key_keep en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(setter_sponge start x y rv Map Base (reached_trans _ _ _ _ _ _ Sys Hit) Body)as Scratch.
destruct(R Reads)as(Rx & Cells).
assert(Cx:setter_child x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(recovery_stack en x child child Safe Fr(or_introl eq_refl) Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl) Buf).
- split;[exact(recovery_links en x child child Safe Fr(or_introl eq_refl) msg Cells Links)|exact Rx]. }
pose proof(setter_band_complete ws input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key
sponge_state_address sponge_pad_address sponge_frontier rv D Work LowWs Prior FitWs Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch (conj Sponge (N.le_refl _)) Body)as(Effect & Wxy).
intros q L Uq;rewrite(f_equal fst Back:memory mid=memory y),(Wxy q L Uq).
apply(table_older_words _ _ _ _ Heap).
destruct(proj1(proj1 Ge))as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Heap)as H0.
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-;lia.
Qed.
End Qz25de.

Module Qz25df.
Import asm.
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
Import Qz2329 Qz25cd Qz1a55 Qz246c Qz24f2 Qz1f4d Qz1f4e Qz22fe Qzd62 Qzdb Qzd9 Qz485 Qz2f5 Qz1 Qz120d Qz488 Qz352 Qz151 Qz2be Qz2bc Qz46 Qze5 Qz1b09 Qzd8a Qz11f8 Qz45f Qz47d Qz11fc Qz17 Qz1af8 Qzef9 Qz50 Qz1b90 Qz5 Qz13e9 Qz1ad9 Qz2328 Qz131.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_tail_early (s t:S) ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall q,w2n q+8<=scratchStart ->memory t q=memory s q.
Proof.
intros M Fr (Act & Cur & (empty & Emp) & Stack) Low Gap Bank Run Flow.
destruct(creation_tail_run s t r ev empty (proj1 M) Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i [8;16;232] ->gas_cell x ev i=gas_cell s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !frame_slot_offset in Eq by lia;lia. }
pose proof(return_bank_frame s x ev rec Slots Bank)as Bk.
assert(Sx:startup_stack x ev rec).
{ split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite frame_slot_offset in A by lia;lia. }
intros q L;rewrite(f_equal (@memory _ _) End:memory t=memory z);exact(W q L).
Qed.
Theorem normal_arm_early (head u v:state 64 HostMemory.HostMemory) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(successful_create_result,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
forall q,w2n q+8<=w2n fence ->w2n q+8<=scratchStart ->memory v q=memory u q.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(cleanup_step_then incorporate_success_call create_success_tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
intros q L Cap.
rewrite(creation_tail_early c v parent previous o (mapped_preserved _ _ _ _ Succ Mu)
Fr (proj1 Ic) Low Gap Bc Tail Ok q Cap).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L0).
apply(protected_success_word u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm
(conj (proj1 L0)(proj2 Iu)) Succ).
left;right;lia.
Qed.
Section Dispatch.
Context (base:S)(parent prev q:word 64).
Context (Gap:w2n prev+104<=w2n parent)(Limit:w2n q+8<=scratchStart).
Let Good:=fun s:S=>memory s q=memory base q.
Lemma normal_descriptor_choice (s t:S) child empty o:
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
(forall x u,state_frame x=state_frame s ->has_word x(strlit "child")child ->
has_word x(strlit "empty")empty ->evaluate(successful_create_result,x)=(o,u) ->Good u) ->
evaluate(dispatch_before_release,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s create_dispatch_guard=Some(ValWord(n2w 1))) by(unfold create_dispatch_guard;cbn [eval];rewrite Kind;reflexivity).
let other:=eval cbv delta [dispatch_before_release finish_dispatch] iota beta zeta in (match dispatch_before_release with If _ _ b=>b|_=>panLang.Skip end) in change(evaluate(If create_dispatch_guard create_dispatch other,s)=(o,t)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite G in Body.
change(evaluate(create_dispatch,s)=(o,t)) in Body;rewrite(proj1 create_choice_shape) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body.
change(eval s(Var Global(strlit "evm_empty"))) with (FLOOKUP(globals s)(strlit "evm_empty")) in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals (locals s |+ (strlit "empty", ValWord empty)) s) with x in Body.
destruct(evaluate(create_choice,x)) as[r v] eqn:Choice;injection Body as <- <-.
assert(Cx:has_word x(strlit "child")child) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0)):exp 64).

rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn [evaluate_body] in Choice;fold test in Choice.
assert(Read:exists err,eval x(child_gas_load 160)=Some(ValWord err)).
{ unfold test in Choice;cbn [eval] in Choice;destruct(eval x(child_gas_load 160)) as[[[w]| | ]|] eqn:R;try(eexists;reflexivity);injection Choice as <- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err & E).
pose proof(read_cell_word _ _ _ _ (Qz1.increment_eval x _ _ (n2w 160) Cx) E) as Cell.
change(gas_cell s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as <-.
assert(T:eval x test=Some(ValWord(n2w 0))) by(unfold test;cbn [eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(successful_create_result,x)=(r,v)) in Choice.
assert(Ex:has_word x(strlit "empty")empty)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exact(Arm x v eq_refl Cx Ex Choice).
Qed.

Theorem normal_descriptor_dispatch (s t:S) child empty r:
mapped s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
frame_record parent ->active_child s parent ->
(forall x u o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
has_word x(strlit "empty")empty ->evaluate(successful_create_result,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(dispatch_before_release,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(normal_descriptor_choice s u child empty o K Ch Empty Flag
(fun x z E C Emp R=>Arms x z o E C Emp R F) B F). }
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[out|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(descriptor_release base parent prev q Gap Limit u t _ Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qz25df.

Module Qz25e0.

Import Qz9e3 Qz891.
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
Import HostMemory.
Import asm.
Import extra.
Import Qz1219 Qz21e4 Qz24fc Qz2469 Qz25de Qz252d Qz2463 Qz1979 Qz25df Qz1a55 Qz245e Qz2014 Qz242d Qz2468 Qz1a59 Qz1f4f Qz1a6b Qz245d Qz245b Qz246c Qz24f2 Qz2304 Qz25d4 Qz24ff Qz244a Qz244b Qz13e7 Qzd62 Qzdb Qz3 Qz1 Qz34d Qz151 Qz436 Qz46 Qzd8a Qz11f8 Qzd57 Qz17 Qz1208 Qz47a Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz50 Qz40a Qz13e8 Qz843 Qz1a3 Qzf0b Qz5 Qze5f Qz1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_switch_band ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
witness_cache_after_workspaces start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first s child ->gas_cell s child 112=panSem.Word message ->
bank_excludes_record s child rec ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
exists mid u last,setter_band s mid ws bs /\setter_words s mid bs tx msg fence first /\
memaddrs mid=memaddrs s /\(forall low,allocated_through low(globals s) ->allocated_through low(globals mid)) /\
G mid /\Live mid /\setter_child mid child rec bs tx msg /\gas_cell mid child 160=panSem.Word(n2w 0) /\
mapped mid /\call_records s mid tx msg /\replay_extension s mid bs tx msg /\
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) /\
(forall name,List.In name [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\
reached finish_body s finish_dispatch u /\
has_word u(strlit "child")child /\has_word u(strlit "kind")(n2w 2) /\has_word u(strlit "msg")message /\
state_frame u=state_frame(switch_parent mid parent prev) /\
evaluate(finish_dispatch,u)=(Some result,last) /\state_frame last=state_frame z /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\
saved_exit s u parent prev bs tx msg fence first.
Proof.
intros D start G Live main Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
(_ & _ & sp & _ & _ & Sp & Low & _)
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
(en & mid & Site & Frame & _ & _ & _ & Pre & Le & Ge & Ret & Next).
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
pose proof(f_equal (@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal (@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev & Rc0 & _);unfold active_child in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Rc0;injection Rc0 as <-.
pose proof(joint_to_reads s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first J)as Reads.
assert(Child:setter_child s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-;exact B.
- destruct J as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-;exact Links. }
pose proof(setter_child_frame s en child rec bs tx msg Fc (setter_full s en(epilogue_frame s en Frame))
(replay_frame s en bs tx msg Frame) Child)as Ce.
assert(Loce:readable_target bs tx msg fence first en child)by exact(readable_target_frame bs tx msg fence first s en child Frame Loc).
destruct(deposit_complete input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi ltac:(rewrite Gl;exact Sp) Low Ret)
as(Kept & Dm & Grow & Gm & Lm & Cm & Zero & Pres & Records & Replay & High & Keys).
assert(Hi:forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite <-Mem;exact(High a H(recovery_away child a Fc L)). }
destruct Fp as(Lp & Roof & _).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:gas_cell mid rec 8=panSem.Word prev).
{ rewrite <-(proj1(proj2 Link));unfold gas_cell;apply Hi;rewrite frame_slot_offset by lia;lia. }
destruct(Next R8)as(u & last & At & Ev & Rc & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer).
pose proof(deposit_band ws input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message
D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi Ret)as Band.
exists mid,u,last.
split;[intros q L H;rewrite (Band q L H);now rewrite Mem|].
split.
{ refine(setter_words_trans s en mid bs tx msg fence first (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _ Kept).
intros owns Rt b size Own L a C;now rewrite Mem. }
split;[exact(eq_trans Dm(f_equal (@memaddrs _ _)Frame))|].
split;[rewrite Gl in Grow;exact Grow|].
refine(conj Gm(conj Lm(conj Cm(conj Zero(conj (mapped_preserved _ _ _ _ Pre Me)
(conj (call_records_trans s en mid tx msg (call_records_frame s en tx msg Frame) Records)
(conj (replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay)
(conj _(conj _(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _)))))))))))))))))).
{ intros a B Out;rewrite(High a B Out);exact(f_equal(fun z=>z a)Mem). }
{ intros name I;rewrite(Keys name I),Gl;reflexivity. }
assert(Mu0:memory u=memory mid)by exact(f_equal (@memory _ _) U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a ([(i & Small & ->)|HighA] & _);rewrite Mu0;apply Hi;try rewrite frame_slot_offset by lia;lia.
- refine(preserve_reservations_trans s en u _ _ _ _ _ (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _).
refine(preserve_reservations_trans en mid u _ _ _ _ _ Pres _).
exact(preserve_reservations_trans _ _ _ _ _ _ _ _ (proj1(switch_keeps_reservations mid parent prev bs tx msg fence first))
(preserve_reservations_frame _ _ _ _ _ _ _ U)).
- intros i I;unfold gas_cell;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
exact(proj2(Replay(proj1(replay_frame s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold gas_cell;rewrite Mu0;apply Hi;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem normal_finish_band ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
witness_cache_after_workspaces start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first s child ->gas_cell s child 112=panSem.Word message ->
bank_excludes_record s child rec ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
setter_band s z ws bs.
Proof.
intros D start G Live main Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(normal_switch_band ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid & u & last & Band & LowCells & Domain & Grow & Gm & Lm & (St & Bm & Links & Reads) & Zero & Mid &
Records & Replay & High & Keys & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(recovery_away child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Zero. }
intros q Lq Hq.
assert(FitF:w2n bs<=w2n fence).
{ destruct Tables as(h0 & _ & _ & _ & _ & _ & _ & BT & TF & _);lia. }
assert(Qlow:w2n q+8<=scratchStart).
{ destruct Tables as(h0 & _ & _ & _ & _ & _ & Cap & BT & TF & FM & MF & FH & _).
change(w2n h0<=scratchStart)in Cap;lia. }
rewrite <-(f_equal (@memory _ _) End:memory last=memory z).
refine(normal_descriptor_dispatch s parent prev q Gap Qlow u last child ew result
Um Ku Cu Eu Fu Fr (proj1 Initial) _ Flow Dispatch).
intros x y o Eq Name _ Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal (@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal (@be _ _)X).
assert(Names:forall name,List.In name (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply beacon_heap_transfer;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(saved_exit_frame s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,allocated_through low(globals s) ->allocated_through low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(creation_packet s x bs tx msg fence first parent prev Fr (eq_trans Dom Domain) GrowX
(proj1(proj2(proj2(proj2 Ix0)))) Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns & Rt & Seg);destruct(Seg parent prev (or_introl eq_refl)b len Rel)as(O & Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx & Px & Lx).
pose proof Tables as(h & os & fs & warm & _ & _ & _ & _ & _ & FM & _).
destruct(reserved_log_facts x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia) Lx)as(Own & Fl).
rewrite(normal_arm_early head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok q ltac:(lia) Qlow).
rewrite MemX;exact(Band q Lq Hq).
Qed.
End Qz25e0.

Module Qz25e1.
Import Qz9e3 Qz891.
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
Import HostMemory.
Import asm.
Import extra.
Import Qz21e4 Qz2469 Qz1979 Qz25e0 Qz1a55 Qz245e Qz242d Qz1a59 Qz1a6b Qz246c Qz2304 Qz25d4 Qz1f55 Qzdb Qz3 Qz34d Qz436 Qz46 Qzd8a Qzd57 Qz17 Qzdfe Qz60f Qz7e Qz12f9 Qz5 Qz1d Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_at_selection_band ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
witness_cache_after_workspaces start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
readable_target bs tx msg fence first before child ->gas_cell before child 112=panSem.Word message ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
setter_band s z ws bs.
Proof.
intros D start G Live main Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
pose proof Return as((Ev & Cur & _) & _ & _ & Fr & _).
destruct Bank as(e & r & tail & root & stack & ((A & C & _) & Ex & _) & _).
unfold active_child in A;rewrite Ev in A;injection A as <-.
rewrite Cur in C;injection C as <-.
destruct Protection as(High & Keys & _).
assert(WordKeep:forall i,i<=232 ->gas_cell s child i=gas_cell before child i).
{ intros i Small;unfold gas_cell;apply High.
destruct Fr as(Lo & Hi & _);change(w2n heap_limit)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
assert(LocS:readable_target bs tx msg fence first s child).
{ refine(readable_target_regions bs tx msg fence first before s child _ _ (WordKeep 112 ltac:(lia)) Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n heap_limit)with scratchStart;pose proof(proj1 Fr);lia. }
refine(normal_finish_band ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg) _ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qz25e1.

Module Qz25e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1cb6 Qz1cba Qz230d Qz1f39 Qz25c0 Qz2f5 Qz13d2 Qz13cd Qz1bf Qz46 Qze5 Qz2e3 Qzd8a Qz17 Qz13a3 Qz90 Qz1911 Qzef9 Qz5 Qz67b Qz2cd Qz2db Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Lemma observed_safe (s t:S) ev rec tail root stack r p pl bs msg:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
startup_stack t ev rec ->observed_equal s t ev rec ->cache_step s t pl bs msg ->
parked_edge t r p ->~suspended_writer s t pl bs msg r p.
Proof.
intros C N (Et & Ct & _) Obs Cache (e & top & rest & (E & R & Chain) & Edge) Bad.
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
destruct Bad as[New|[(q & Act & W)|No]].
- apply New;exists ev,rec,tail;auto.
- unfold active_child in Act;rewrite(proj1 C)in Act;injection Act as <-;exact(W High).
- exact(No Cache).
Qed.

Lemma priced_cache_step (s t:S) ev rec hp ws item pl bs msg (op:word 8):
live_cache s ws item ->cache_locations pl bs msg item ->heap_ptr_at s hp ->
priced_stack_at s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->cache_step s t pl bs msg.
Proof.
intros Live Loc H Price Fetch M Fr Low Gap Exec Run.
exists hp,ws,item,item;split;[exact H|split;[exact Live|split;[exact Loc|split;[intros X Away _;exact Away|]]]].
destruct Live as(h & Ptr & A & Max & Floor & Ready).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(priced_dispatch_footprint s t ev rec hp op Price Fetch M Fr Low Gap Exec H Max Run)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists hp;split;[unfold heap_ptr_at;rewrite K by(cbn;tauto);exact H|].
refine(conj A(conj Max(conj Floor _))).
refine(cache_regions_frame s t hp hp ws item Ready (N.le_refl _) _ D B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s) (proj1 M) eq_refl _ _ Run).
- intros b len a Region Fit;apply W.
pose proof(cache_regions_fit s hp ws item Floor Ready b len Region);unfold contained_word in Fit;lia.
Qed.
End Qz25e2.

Module Qz25e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz2390 Qz2199 Qz1cba Qz20c8 Qz24dc Qz2097 Qz2064 Qz2063 Qz21a7 Qz24e2 Qz230d Qz24e4 Qz2312 Qz1f41 Qz21ae Qz25c0 Qz25e2 Qz1f55 Qzd62 Qz3 Qz13d2 Qz1b19 Qz436 Qz1bf Qz1c5 Qz1c2 Qz2e3 Qzd8a Qz1ba9 Qzd57 Qz1ad0 Qz1c9a Qz90 Qz1c3f Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Definition suspended_safe (s t:S) pl bs msg:Prop:=
forall r p,parked_edge t r p ->~suspended_writer s t pl bs msg r p.

Lemma move_edge (s t:S) r p:state_frame t=state_frame s ->parked_edge s r p ->parked_edge t r p.
Proof.
intros Frame(e & top & tail & (A & B & Ch) & Edge).
exists e,top,tail;split;[|exact Edge].
unfold current_chain;rewrite(f_equal globals Frame:globals t=globals s).
exact(conj A(conj B(spill_chain_memory s t _ _ _ (f_equal (@memory _ _) Frame) Ch))).
Qed.

Lemma suspended_exclude (x t:S) j pl bs msg r p (R:S->word 8->Prop)(test:N->Prop):
let s:=dec_clock x in
parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending s t j R ->
(forall en u op,state_frame en=state_frame s ->clock en<=clock s ->reached frame_iteration s frame_dispatch_call en ->
R en op ->test(w2n op) ->eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->suspended_safe en u pl bs msg) ->
saved_pending s t j (fun en op=>R en op /\~test(w2n op)).
Proof.
intros s Edge Bad [Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)] Step;[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply(Step en u op eq_refl (N.le_refl _) Site Other Test Fetch Call r p (move_edge t u r p (eq_sym End) Edge)).
destruct Bad as[No|[(ev & Act & Fail)|Fail]].
- left;intro E;exact(No(move_edge en x r p eq_refl E)).
- right;left;exists ev;split;[exact Act|].
intro Hi;apply Fail;intros q Above;rewrite(f_equal memory End:memory t=memory u);exact(Hi q Above).
- right;right;intro Keep;apply Fail;change(cache_step x (state_frame t) pl bs msg);rewrite End;exact Keep.
Qed.

Theorem suspended_account_dispatch input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
((op=49 \/op=63 \/op=59) \/ (op=60 /\copy_ready s)) ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
suspended_safe s t pl bs msg.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
(ws & item & items & Work & _ & Placed & Loc & Prefix & _ & Rows) Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(Both:Qz1b19.xinv ev rec tail l t /\observed_equal s t ev rec /\live_cache t ws item).
{ destruct Kind as[Kind|(-> & Copy)].
- destruct(account_dispatch_packet input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt & _ & Obs) & _) & _).
destruct(balance_dispatch_placed input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work (conj Placed Prefix))as(_ & Ct).
exact(conj Xt(conj Obs(proj1 Ct))).
- destruct(extcopy_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt & _ & Obs) & _) & _).
destruct(extcopy_dispatch_placed input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work (conj Placed Prefix))as(_ & Ct).
exact(conj Xt(conj Obs(proj1 Ct))). }
destruct Both as(Xt & Obs & Late).
intros q v Edge.
refine(observed_safe s t ev rec tail root stack q v pl bs msg (conj Ev(conj Cur Spill)) N (proj1(proj1 Xt)) Obs _ Edge).
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.

Theorem suspended_after_accounts input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
metered_head x ->parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending s t j log_writer_filter ->saved_pending s t j saved_extcopy_left.
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Layout Fuel Edge Bad Pending.
assert(Step:forall en u op,state_frame en=state_frame s ->clock en<=clock s ->
reached frame_iteration s frame_dispatch_call en ->
((op=49 \/op=63 \/op=59) \/op=60) ->eval en frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->suspended_safe en u pl bs msg).
{ intros en u op Eq Clock Site Kind Fetch Call.
assert(Cut:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(suspended_account_dispatch input ctxt s0 k sys en u op lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D _ Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After Key
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Cut Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) Fetch Call).
destruct Kind as[K|K];[now left|right;exact(conj K(proj1(meter_ranges x en Fuel Eq)))]. }
refine(suspended_exclude x t j pl bs msg r p saved_accounts_left (fun v=>v=60) Edge Bad _ _).
- refine(suspended_exclude x t j pl bs msg r p log_writer_filter (fun v=>v=49 \/v=63 \/v=59) Edge Bad Pending _).
intros en u op Eq Clock Site _ Kind;exact(Step en u (w2n op) Eq Clock Site (or_introl Kind)).
- intros en u op Eq Clock Site _ Kind;exact(Step en u (w2n op) Eq Clock Site (or_intror Kind)).
Qed.
End Qz25e3.

Module Qz25e4.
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

Import Qzf61 Qz1cb6 Qz1cba Qz2319 Qz231f Qz2318 Qz2063 Qz2061 Qz242f Qz22f6 Qz25be Qz230d Qz230e Qz25e3 Qz25c0 Qz25bf Qzdb Qz3 Qz2f5 Qz13cd Qz1bf Qz46 Qz1c5 Qz1c2 Qz1b09 Qz2e3 Qzd8a Qz473 Qz17 Qz13a3 Qz50 Qz1c99 Qz5 Qz67b Qz2cd Qz2db Qz162 Qz1b08.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma suspended_refund_back (start s t:S) ev rec bs pl rows n bo arr tx log buf address msg fence first lo r0 p:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo t ->
active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
local_refund ev rec s t ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
parked_edge t r0 p ->suspended_loss t p msg ->
parked_edge s r0 p /\suspended_loss s p msg.
Proof.
intros (((B & Xs) & _) & (owns & Rt & _) & _) A C ((((Et & Ct & _) & _) & Obs) & Ptr & Extra & Dom & Be & Glob & Low) W
(e0 & rt & tl & (E0 & R0 & Sp) & Edge) Loss.
destruct B as(e & r & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
unfold active_child in Ev,Et;rewrite Et in Ev;injection Ev as <-.
rewrite Ct in Cur;injection Cur as <-.
destruct(Xs ev rec tail(conj Et(conj Ct Spill)))as((l & X) & _).
pose proof(proj1(proj2(proj1(proj2 X))))as Full.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct Rt as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi.
assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by(apply Glob;now left).
assert(Chain:current_chain s ev rec tail).
{ exact(conj A(conj C(transport_spill_links t s ev rec _ _ Spill
(proj1(nested_link_cells _ _ _ _ _ N))(fun a H=>eq_sym(Obs a H))))). }
assert(Prev:tail_full s tail).
{ refine(tail_full_frame t s root stack ev rec tail hp N Full Hp (eq_sym Dom) _ _ _).
- intros low (h & PH & Bound);exists h;rewrite <-Key;auto.
- intros a Above;symmetry;apply Obs;split;[now right|].
intro Eq;rewrite Eq,frame_slot_offset in Above by(pose proof(w2n_lt ev);lia);lia.
- intros p1 r1 a _ _ Bound;symmetry;apply Low;lia. }
unfold active_child in E0;rewrite Et in E0;injection E0 as <-;rewrite Ct in R0;injection R0 as <-.
pose proof(chain_determined t ev rec _ Spill _ Sp)as Eq;injection Eq as <-.
split;[exists ev,rec,tail;auto|].
destruct(saved_position root stack ev rec tail r0 p N Edge)as(prev & I & Fit & Bound & Pos).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Above0 & Fp).
assert(High:above_active_frame s t ev).
{ intros q H;apply Obs;split;[now right|].
intro Eq1;rewrite Eq1,frame_slot_offset in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Prev p prev I)as Pk.
destruct Loss as[(ws & item & b & len & c & j & Cache & Alloc & Rest)|(l0 & Slot & Tiny)].
- left;exists ws,item,b,len,c,j;split;[|exact(conj(parked_allocations_high s t ev p prev High Fp Above0 Pk b len Alloc)Rest)].
destruct Cache as(h & H & Aligned & Cap & Floor & Ready).
unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
exists hp;split;[unfold heap_ptr_at;rewrite <-Key;exact Hp|].
refine(conj Aligned(conj Cap(conj Floor _))).
refine(cache_regions_frame t s hp hp ws item Ready (N.le_refl _) (eq_sym W) (eq_sym Dom) (eq_sym Be) _).
intros base bytes q Region Within;symmetry;apply Low.
pose proof(cache_regions_fit t hp ws item Floor Ready base bytes Region);unfold contained_word in Within;lia.
- destruct Pk as(tab & k & n1 & o & cap & size & stride & Tab & _ &
(A1 & B1 & D & E & F) & (v & data & count & max & V & _ & _ & Room & _) & Lower & Above & _).
specialize(Above v V).
pose proof Fp as(_ & Roof & _);change(w2n p+280<=2965299200)in Roof.
assert(Keep:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->gas_cell t q i=gas_cell s q i).
{ intros q i H End;unfold gas_cell;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Keep in Slot by lia;rewrite V in Slot;injection Slot as <-.
rewrite Keep in Tiny by lia;right;exists v;auto.
Qed.

Lemma suspended_handler (start x y:S) bs pl rows n bo arr tx log buf address msg fence first lo r0 p:
mapped x ->record_launch x y ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
parked_edge y r0 p ->suspended_loss y p msg ->
launch_handler x y (fun _ _ t _=>parked_edge t r0 p /\suspended_loss t p msg).
Proof.
intros M Launch Post Edge Loss.
destruct(launch_handler_run x y M Launch)as(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & En & Hr & _ & Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj _ Suffix))))))))).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
destruct Suffix as[(v & _ & Fin)|(exn & z & u & _ & Z & Err & Catch & Fin)].
- split;[exact(move_edge y t r0 p (eq_sym Fin) Edge)|].
change(suspended_loss(state_frame t)p msg);rewrite <-Fin;exact Loss.
- pose proof(mapped_preserved _ _ _ _ Hr Mh)as Mt.
destruct(catch_refund start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Post)as(ev & rec & A & C & W).
refine(suspended_refund_back start t y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r0 p
Post A C W _ Edge Loss).
rewrite(f_equal globals Fin:globals y=globals u),<-(f_equal globals Z:globals z=globals t).
assert(Mz:mapped z)by(change(mapped(state_frame z));rewrite Z;exact Mt).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_error_call,z)(proj1 Mz) eq_refl _ _ Catch).
Qed.

Lemma suspended_launch (start a y:S) bs pl rows n bo arr tx log buf address msg fence first lo r0 p:
mapped a ->record_launch (dec_clock a) y ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
reserved_full_head start a bs tx msg fence first ->readable_saved bs tx msg fence first a ->
suspended_clear a msg ->parked_edge y r0 p ->suspended_loss y p msg ->
launch_handler (dec_clock a) y (fun _ h t _=>
parked_edge t r0 p /\suspended_loss t p msg /\suspended_writer h t pl bs msg r0 p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws")).
Proof.
intros M Launch Post Res Saved Clear Edge Loss.
destruct(suspended_handler start (dec_clock a) y bs pl rows n bo arr tx log buf address msg fence first lo r0 p
M Launch Post Edge Loss)as(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & En & Hr & (Park & Damage) & Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj (conj Park(conj Damage(conj _ _))) Suffix))))))))).
- destruct(first_suspended_writer start a t r0 p bs pl tx msg fence first Res Saved Clear Damage)
as[No|[(ev & Act & Fail)|Fail]].
+ left;intro E;exact(No(move_edge h a r0 p (eq_sym En) E)).
+ right;left;exists ev;split.
* unfold active_child;rewrite(f_equal globals En:globals h=globals a);exact Act.
* intro Hi;apply Fail;intros q Above;rewrite <-(f_equal memory En:memory h=memory a);exact(Hi q Above).
+ right;right;intro Keep;apply Fail;change(cache_step (state_frame h) t pl bs msg)in Keep;rewrite En in Keep;exact Keep.
- assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body(opcode_decl(w2n b)),h) (proj1 Mh)
(proj1(reached_keeps_key _ _ (proj1 ws_pointer_after_init) frame_dispatch_call (frame_call_state(before_selection(dec_clock a))pc) _ _ (proj1 M) eq_refl Path)) _ _ Hr).
Qed.
End Qz25e4.

Module Qz25e5.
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

Import Qz1cb6 Qz2216 Qz2319 Qz2063 Qz25be Qz230d Qz25e3 Qz25e4 Qz454 Qz2f5 Qz34d Qz44c Qz25f Qz1bf Qz1c5 Qz17 Qz2ff Qz7e Qz50 Qz1a3 Qz5 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The child catch and opcode catch differ only in the name of the
   local passed to frame_exception. A discarded return restores locals. *)
Lemma child_catch_as_handler (h u:S):
evaluate(child_catch,h)=(None,u) ->
exists z v exn,state_frame z=state_frame h /\FLOOKUP(locals z)(strlit "err")=Some exn /\
evaluate(frame_error_call,z)=(None,v) /\state_frame v=state_frame u.
Proof.
intros Run.
destruct(ordinary_call_exit _ _ h u None Run Logic.I)as(vs & p & ls & rt & rv & last & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval h)[Var Local(strlit "err2")]=Some vs)in Args.
pose proof Args as Original.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
set(z:=set_locals(FUPDATE(locals h)(strlit "err",ex))h).
assert(Arg:FLOOKUP(locals z)(strlit "err")=Some ex).
{ unfold z;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]. }
exists z,(set_locals(locals z)last),ex;split;[reflexivity|split;[exact Arg|split;[|reflexivity]]].
assert(V:extra.OPT_MMAP(eval z)[Var Local(strlit "err")]=Some[ex])by(cbn[extra.OPT_MMAP eval];rewrite Arg;reflexivity).
unfold frame_error_call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
change(code z)with(code h);change(clock z)with(clock h).
unfold child_catch in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite Original,Look in Run;rewrite Look.
destruct(clock h=?0);[discriminate Run|].
rewrite fix_clock_evaluate in Run|-*.
change(set_locals ls(dec_clock z))with(set_locals ls(dec_clock h)).
rewrite Body in Run|-*.
destruct(negb _);[discriminate Run|reflexivity].
Qed.

Definition suspended_child_exit (x y:S) r p msg (Q:S->S->Prop):Prop:=
exists mid ep en z result,
reached frame_iteration x frame_finish_select mid /\
state_frame mid=state_frame x /\evaluate(epilogue_call,mid)=(None,ep) /\
eval ep kind_test=Some(ValWord(n2w 0)) /\state_frame en=state_frame ep /\
reached frame_iteration x Qz34d.finish_body en /\
evaluate(Qz34d.finish_body,en)=(Some result,z) /\
((exists rv,result=panSem.Return rv /\state_frame y=state_frame z) \/
exists exn,result=Exception(strlit "EvmErr")exn) /\
(forall a,w2n a+8<=scratchStart ->memory y a=memory z a) /\
Q en z /\parked_edge z r p /\suspended_loss z p msg.

Lemma suspended_cleanup (start x y:S) bs pl rows n bo arr tx log buf address msg fence first lo r p:
mapped x ->child_cleanup x y ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
parked_edge y r p ->suspended_loss y p msg ->
suspended_child_exit x y r p msg (fun _ _=>True).
Proof.
intros M (mid & fin & ep & en & z & At & X & Done & End & Go & Y & Epi & Test & Arm & Eval & Same & Visit & Exit)
Post Edge Damage.
assert(Fy:state_frame y=state_frame fin)by(rewrite Y;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Arm Visit))as Hit.
exists mid,ep,en,z.
destruct Exit as[(rv & Return & Frame)|(exn & Throw & h & u & Hz & Catch & U)].
- pose proof(eq_trans Fy Frame)as F.
exists(panSem.Return rv);do 5(split;[assumption|]);refine(conj Hit(conj Return(conj (or_introl(ex_intro _ rv(conj eq_refl F))) _))).
split;[intros a _;rewrite(f_equal memory F:memory y=memory z);reflexivity|].
split;[exact Logic.I|].
split;[exact(move_edge y z r p (eq_sym F) Edge)|].
change(suspended_loss(state_frame z)p msg);rewrite <-F;exact Damage.
- exists(Exception(strlit "EvmErr")exn);do 5(split;[assumption|]);refine(conj Hit(conj Throw(conj (or_intror(ex_intro _ exn eq_refl)) _))).
destruct(child_catch_as_handler h u Catch)as(q & v & err & Q & Arg & Call & V).
pose proof(eq_trans Q Hz)as Z.
pose proof(eq_trans (eq_trans Fy U)(eq_sym V))as F.
pose proof(mapped_preserved _ _ _ _ Throw (path_mapped _ _ _ _ M Hit))as Mz.
destruct(catch_refund start z y q v err bs pl rows n bo arr tx log buf address msg fence first lo
Mz Z Arg Call F Post)as(ev & rec & A & C & W).
split;[exact(proj2(proj2(proj2(proj2(proj2(proj2 W))))))|].
split;[exact Logic.I|].
refine(suspended_refund_back start z y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p
Post A C W _ Edge Damage).
rewrite(f_equal globals F:globals y=globals v),<-(f_equal globals Z:globals q=globals z).
assert(Mq:mapped q)by(change(mapped(state_frame q));rewrite Z;exact Mz).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_error_call,q)(proj1 Mq) eq_refl _ _ Call).
Qed.
End Qz25e5.

Module Qz25e6.
Import Qz9e3 Qz891.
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

Import Qz21e4 Qz25bd Qz25c5 Qz25c7 Qz25c8 Qz2216 Qz2313 Qz2469 Qz25cf Qz2532 Qz25d3 Qz25c6 Qz2319 Qz1979 Qz21b4 Qz21b1 Qz21b3 Qz25e1 Qz2063 Qz1a55 Qz245e Qz2430 Qz1a6b Qz25cb Qz2304 Qz1f41 Qz25c0 Qz25e5 Qz25ce Qzdb Qz454 Qz3 Qz34d Qz44c Qz436 Qz25f Qz1bf Qz46 Qz1c5 Qz31c Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz1830 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The child catch and opcode catch differ only in the name of the
   local passed to frame_exception. A discarded return restores locals. *)
Lemma child_catch_as_handler (h u:S):
evaluate(child_catch,h)=(None,u) ->
exists z v exn,state_frame z=state_frame h /\FLOOKUP(locals z)(strlit "err")=Some exn /\
evaluate(frame_error_call,z)=(None,v) /\state_frame v=state_frame u.
Proof.
intros Run.
destruct(ordinary_call_exit _ _ h u None Run Logic.I)as(vs & p & ls & rt & rv & last & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval h)[Var Local(strlit "err2")]=Some vs)in Args.
pose proof Args as Original.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
set(z:=set_locals(FUPDATE(locals h)(strlit "err",ex))h).
assert(Arg:FLOOKUP(locals z)(strlit "err")=Some ex).
{ unfold z;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]. }
exists z,(set_locals(locals z)last),ex;split;[reflexivity|split;[exact Arg|split;[|reflexivity]]].
assert(V:extra.OPT_MMAP(eval z)[Var Local(strlit "err")]=Some[ex])by(cbn[extra.OPT_MMAP eval];rewrite Arg;reflexivity).
unfold frame_error_call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
change(code z)with(code h);change(clock z)with(clock h).
unfold child_catch in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite Original,Look in Run;rewrite Look.
destruct(clock h=?0);[discriminate Run|].
rewrite fix_clock_evaluate in Run|-*.
change(set_locals ls(dec_clock z))with(set_locals ls(dec_clock h)).
rewrite Body in Run|-*.
destruct(negb _);[discriminate Run|reflexivity].
Qed.

Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Definition scan_child_exit (x y:S) (Q:S->S->Prop):Prop:=
exists mid ep en z result,
reached frame_iteration x frame_finish_select mid /\
state_frame mid=state_frame x /\evaluate(epilogue_call,mid)=(None,ep) /\
eval ep kind_test=Some(ValWord(n2w 0)) /\state_frame en=state_frame ep /\
reached frame_iteration x Qz34d.finish_body en /\
evaluate(Qz34d.finish_body,en)=(Some result,z) /\
((exists rv,result=panSem.Return rv /\state_frame y=state_frame z) \/
exists exn,result=Exception(strlit "EvmErr")exn) /\
(forall a,w2n a+8<=scratchStart ->memory y a=memory z a) /\
Q en z.

Lemma scan_cleanup (start x y:S) bs pl rows n bo arr tx log buf address msg fence first lo:
mapped x ->child_cleanup x y ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->

scan_child_exit x y (fun _ _=>True).
Proof.
intros M (mid & fin & ep & en & z & At & X & Done & End & Go & Y & Epi & Test & Arm & Eval & Same & Visit & Exit)
Post.
assert(Fy:state_frame y=state_frame fin)by(rewrite Y;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Arm Visit))as Hit.
exists mid,ep,en,z.
destruct Exit as[(rv & Return & Frame)|(exn & Throw & h & u & Hz & Catch & U)].
- pose proof(eq_trans Fy Frame)as F.
exists(panSem.Return rv);do 5(split;[assumption|]);refine(conj Hit(conj Return(conj (or_introl(ex_intro _ rv(conj eq_refl F))) _))).
split;[intros a _;rewrite(f_equal memory F:memory y=memory z);reflexivity|].
exact Logic.I.
- exists(Exception(strlit "EvmErr")exn);do 5(split;[assumption|]);refine(conj Hit(conj Throw(conj (or_intror(ex_intro _ exn eq_refl)) _))).
destruct(child_catch_as_handler h u Catch)as(q & v & err & Q & Arg & Call & V).
pose proof(eq_trans Q Hz)as Z.
pose proof(eq_trans (eq_trans Fy U)(eq_sym V))as F.
pose proof(mapped_preserved _ _ _ _ Throw (path_mapped _ _ _ _ M Hit))as Mz.
destruct(catch_refund start z y q v err bs pl rows n bo arr tx log buf address msg fence first lo
Mz Z Arg Call F Post)as(ev & rec & A & C & W).
split;[exact(proj2(proj2(proj2(proj2(proj2(proj2 W))))))|].
exact Logic.I.
Qed.

Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qz34d.finish_body).

Theorem scan_creation_only x y:
mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->
readable_launcher bs tx msg fence first x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->
scan_child_exit (dec_clock x)y (fun _ _=>True) ->
scan_child_exit (dec_clock x)y (fun en z=>
cache_header_write en z pl bs /\
exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\gas_cell en ptr 16=panSem.Word(n2w 2)).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache
(mid & ep & en & z & result & At & X & Epi & Test & Same & Hit & Run & Exit & Tail & _).
exists mid,ep,en,z,result;do 9(split;[assumption|]);
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x (dec_clock x) eq_refl GoodX)as Old.
destruct(cleanup_epilogue start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
assert(Write:cache_header_write en z pl bs).
{ refine(pop_header_write start x y en z bs pl rows n bo arr tx log buf address msg fence first lo kb Mx Iter Cx Cy Cache _ NoCache).
intros q End;apply Tail.
destruct(proj1(proj1(proj1(proj2(proj2 Bx)))))as(hp & _ & _ & _ & _ & _ & Cap & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Cap;lia. }
split;[exact Write|].
destruct Rows as(child & rec & parent & prev & kind & message & rest & Chain & Link & Nk & Ahead & Cur & Tag & JointRows).
destruct(classic(kind=n2w 2))as[->|Kind];[exists rec;auto|].
destruct(protected_continuation start bs pl rows n bo arr tx log buf msg fence first packet address
x en child rec _ parent prev kind message Bx H Chain Link)as(Act & LinkEn).
exfalso;refine(ordinary_descriptor_safe bs pl rows n bo arr tx log buf address msg fence first lo
start head x en z child rec parent prev kind message rest result cell dir floor packet stop kb
Bx Chain H Before After Me Ge _ Act Cur LinkEn Ahead Fence Pl Bo Ce Kind _ Run Write).
2:{ destruct Exit as[(rv & T & _)|E];[left;now exists rv|now right]. }
assert(L:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) mid X).
destruct Old as((_ & Active) & _).
destruct(Active child (proj1 Chain))as(prior & Reg & Fl & _);exists prior;exact(conj Reg Fl). }
pose proof(path_clock_bound _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep & Bank & Joint).
destruct(cleanup_entry start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en (path_mapped _ (dec_clock x) _ _ Mx At)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same)
as[(Entry & Live)|(ptr & Rc & Two)].
- exact Entry.
- rewrite Cur in Rc;injection Rc as <-;rewrite Tag in Two;exfalso;apply Kind;now injection Two.
Qed.
End Cleanup.

Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qz34d.finish_body).

Definition scan_successful_pop x en z:Prop:=
cache_header_write en z pl bs /\
exists child rec parent prev message result rest,
return_parent x en child rec parent prev (n2w 2) message rest /\
parked_return_entry bs pl rows n bo arr tx log buf msg fence first en /\
evaluate(body,en)=(Some result,z) /\
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en z child rec parent prev message result.

Theorem scan_success_only x y:
mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->
readable_launcher bs tx msg fence first x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->
scan_child_exit (dec_clock x)y (fun _ _=>True) ->
scan_child_exit (dec_clock x)y (scan_successful_pop x).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost.
destruct(scan_creation_only start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x y Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost)
as(mid & ep & en & z & result & At & X & Epi & Test & Same & Hit & Run & Exit & Tail & (Write & ptr & Rc & Two)).
exists mid,ep,en,z,result;do 9(split;[assumption|]);
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x (dec_clock x) eq_refl GoodX)as Old.
destruct(cleanup_epilogue start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
split;[exact Write|].
destruct(selected_parent start x ep en (proj1(proj2 Bx)) Test Same H)
as(child & rec & parent & prev & kind & message & rest & Target).
pose proof Target as(Chain & Link & Nk & Fc & Rlo & Rhi & Ahead & Fr & Gap & Act & Cur & Lk).
rewrite Cur in Rc;injection Rc as <-;rewrite(proj1(proj2(proj2 Lk)))in Two;injection Two as ->.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv & T & _)|E];[left;now exists rv|now right]. }
pose proof(switched_return_bank start x en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain H eq_refl Fr)as Bank0.
assert(L:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) mid X).
destruct Old as((_ & Active) & _).
destruct(Active child (proj1 Chain))as(prior & Reg & Fl & _);exists prior;exact(conj Reg Fl). }
pose proof(path_clock_bound _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep & Bank & Joint).
pose proof(cleanup_parked start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en (path_mapped _ (dec_clock x) _ _ Mx At)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same)
as Entry.
exists child,rec,parent,prev,message,result,rest;refine(conj Target(conj Entry(conj Run _))).
apply NNPP;intro Fail.
assert(Le:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(w & t & ls & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Floor).
exists prior;split;[now exists rn,ls|exact Floor]. }
pose proof(failed_creation_early x en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest Me Ge Le Fit Before After Low Addr Bank0 Entry Target Flow Run Fail)as Keep.
destruct Write as(ws & item & (hp & _ & _ & _ & Base & _) & Early & Tab & EndTab & Bad).
unfold sourceBase in Base.
destruct Bad as[Change|(i & I & Change)];apply Change;unfold gas_cell;apply Keep;
try (cbn in I);rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Cleanup.

Theorem no_scan_pop_write input ctxt s0 k lower sys head pre t
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let lo:=w2n packet+96 in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->
reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start pre ->
readable_launcher bs tx msg fence first pre ->
log_packet_head pre bs pl rows n bo arr tx log buf address msg fence first lo ->
~scan_child_exit (dec_clock pre) t
(scan_successful_pop head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre).
Proof.
intros D start main lo M0 Base Sys SysIter U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder
Fit Low Addr Pl Bo G Layout Bx Ready GoodX
(mid & ep & en & z & result & At & X & Epi & Test & Same & Hit & Run & Exit & Tail & Q).
destruct Q as(Write & child & rec & parent & prev & message & ret & rest & Target & Entry & Finish & Normal).
rewrite Run in Finish;injection Finish as <-.
pose proof Target as(Chain & Link & Nk & Fc & Rlo & Rhi & Ahead & Fr & Gap & Act & Cur & Lk).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M0 Sys) SysIter)as Mp.
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo pre (dec_clock pre) eq_refl GoodX)as Old.
destruct(cleanup_epilogue start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
pre mid ep en Mp G Layout Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
pose proof(switched_return_bank start pre en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain H eq_refl Fr)as Bank0.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv & T & _)|E];[left;now exists rv|now right]. }
destruct Layout as(w & t0 & items & Work0 & _ & _ & _ & _ & _ & prior & (rn & Data) & Base0).
assert(L:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo pre).
{ exists prior;split;[now exists rn,items|exact Base0]. }
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address lo mid ep (path_mapped _ _ _ _ Mp At)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo pre mid X L)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
assert(Matched:gas_cell pre child 112=panSem.Word message).
{ apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct Write as(ws & item & C & Early & Tab & EndTab & Bad).
destruct Ce as(w1 & t1 & ls & Work & _ & _ & _ & Pref & _).
destruct(live_cache_unique en ws item w1 t1 C (proj1 Pref))as(-> & ->).
assert(BaseWs:88<=w2n ws).
{ destruct C as(_ & _ & _ & _ & Bound & _);unfold sourceBase in Bound;lia. }
pose proof(normal_at_selection_band ws input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Work BaseWs ltac:(lia) ltac:(lia) M0 Base Sys (reached_trans _ _ _ _ _ _ SysIter Hit)
U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder (proj1(proj2 Bx)) H Calls R
(proj1 Ready child (proj1 Chain)) Matched Entry Target Normal Bank0 Pl Bo Flow)as Keep.
destruct Bad as[Change|(i & I & Change)];apply Change;unfold gas_cell;apply Keep;
try (cbn in I);rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Qz25e6.

Module Qz25e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1be6 Qz217c Qz1cb6 Qz1cba Qz22dd Qz24d7 Qz230d Qz2312 Qz1f39 Qz1f41 Qz25c0 Qz25e2 Qz2f5 Qz1403 Qz13d6 Qz1bf Qz1c5 Qz1c2 Qz17 Qz13a3 Qz90 Qz1911 Qz7e Qz50 Qz51 Qz1c99 Qz1a3 Qz5 Qz67b Qzd2f Qz1d Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Lemma cursor_cache_step (s t:S) hp ws item pl bs msg:
w2n pl<=w2n msg ->w2n pl<=w2n ws ->live_cache s ws item ->cache_locations pl bs msg item ->
heap_ptr_at s hp ->heap_ptr_at t hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
cache_step s t pl bs msg.
Proof.
intros PM PW Cache Loc Ptr Top W D B Words.
exists hp,ws,item,item;split;[exact Ptr|split;[exact Cache|split;[exact Loc|split;[intros X Away _;exact Away|]]]].
destruct Cache as(h & H & Al & Max & Low & Ready).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists hp;refine(conj Top(conj Al(conj Max(conj Low _)))).
refine(cache_regions_frame s t hp hp ws item Ready (N.le_refl _) W D B _).
intros base bytes a Region Fit.
pose proof(cache_regions_fit s hp ws item Low Ready base bytes Region).
change(w2n heap_limit)with scratchStart in Max.
unfold contained_word in Fit;apply Words;[|lia].
destruct Region as[(-> & _)|I];[lia|destruct(Loc base bytes I);lia].
Qed.

Lemma interval_cache_step (s t:S) hp ws item pl bs msg:
w2n pl<=w2n msg ->w2n pl<=w2n ws ->live_cache s ws item ->cache_locations pl bs msg item ->
heap_ptr_at s hp ->heap_ptr_at t hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n pl<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a) ->
cache_step s t pl bs msg.
Proof.
intros PM PW Cache Loc H Top W D B Keep.
refine(cursor_cache_step s t hp ws item pl bs msg PM PW Cache Loc H Top W D B _).
destruct Cache as(h & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
change(w2n hp<=scratchStart)in Max;intros a L R;apply Keep;lia.
Qed.

Theorem suspended_after_arith input ctxt s0 k (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->mapped x ->reached Qz1d.entry_call start frame_iteration (dec_clock x) ->
digit_workspace_before start pl ->w2n pl+64<=w2n bs ->
reserved_full_head start x bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending (dec_clock x) t j after_load_filter ->saved_pending (dec_clock x) t j after_arith_filter.
Proof.
intros D start M Mx At Digits PL (((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & Chain)
(ws & item & _ & _ & PW & _ & Loc & (Cache & _) & _) Edge Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Ar.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Chain ev rec tail(conj Ev(conj Cur Spill)))as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct(log_arith_checks op Ar)as(Check & Price).
pose proof(arithmetic_frame_banks input ctxt s0 k en u ev rec (w2w op) D Hit Price Fetch Mx Fr Gap Live Call)as Bank.
assert(Bt:bank_words x t ev rec).
{ refine(bank_words_data x u t ev rec _ Bank).
change(memory_globals(state_frame t)=memory_globals(state_frame u));now rewrite End. }
refine(observed_safe x t ev rec tail root stack r p pl bs msg (conj Ev(conj Cur Spill)) Nest
(proj1(proj1 Bt))(proj2 Bt) _ Edge Bad).
change(cache_step x (state_frame t) pl bs msg);rewrite End.
assert(Placed:driver_stack_placed en)by(exists ev,rec;exact(conj Fr(conj Low(conj Gap(proj1 Live))))).
destruct(arithmetic_interval input ctxt s0 k en u op pl D M Hit Ar Fetch Call Digits Placed)as(_ & Keys & _ & _ & Mem).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Cache as(hp & H & _).
refine(interval_cache_step en u hp ws item pl bs msg ltac:(lia) ltac:(lia) Cache Loc H _ _ Dom Be Mem).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,en) (proj1 Mx) eq_refl _ _ Call).
Qed.
End Qz25e7.

Module Qz25e8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20a0 Qz217c Qz1cb6 Qz22dd Qz24d7 Qz24d8 Qz24db Qz21b1 Qz24dc Qz20c9 Qz2097 Qz2063 Qz205f Qz2312 Qz1f41 Qz21ae Qz25e7 Qz25c0 Qz25e2 Qz1f55 Qz2f5 Qz437 Qz160b Qz1403 Qz13d6 Qz436 Qz1bf Qz250 Qz1c5 Qz1c2 Qzd8a Qzd57 Qz13ff Qz2069 Qz17 Qz1bfd Qz1bff Qz13a3 Qz90 Qz1c0b Qz10 Qz1911 Qz1bec Qz1be8 Qz7e Qz50 Qz1c99 Qz1a3 Qz5 Qzd2f Qz1d Qzc Qz162 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem scan_after_load input ctxt s0 clock0 (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock clock0 s0 in
let s:=dec_clock x in
reached Qz1d.entry_call start frame_iteration s ->
mapped x ->reserved_full_head start x bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
~cache_step x t pl bs msg ->saved_pending s t k after_load_filter.
Proof.
intros D start s At M (((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & _)
(ws & item & _ & _ & _ & _ & Loc & (Cache & _) & _) Run Work Bad.
pose proof(proj1 Live)as(Ev & Cur & _).
pose proof Cache as(hp & H & A & Max & _).
destruct(classic(cleanup_step s t k))as[Finish|Go];[now left|right].
destruct(frame_iteration_split s t k(proj1 M)Run Work)as[Finish|(pc & u & op & j & Pc & Fetch & Call & Grade & End & Cost)];[contradiction|].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj
(reached_iteration_dispatch frame_iteration s s t k pc(proj1 M)(reached_root _ _)Run Work Go Pc)
(conj Call(conj End _))))).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor x ev rec Live)as Low.
assert(Fail:~priced_stack_at en op).
{ intro Price;apply Bad.
change(cache_step x (state_frame t) pl bs msg);rewrite End.
exact(priced_cache_step en u ev rec hp ws item pl bs msg op Cache Loc H Price Fetch M Fr Low Gap(proj1 Live) Call). }
split.
- destruct(extended_bank_byte(w2n op))eqn:C;[|exact(outside_bank op C)].
exfalso;exact(Fail(or_introl(bank_priced op C))).
- split;[intro E;exact(Fail(or_intror(or_introl E)))|].
split;[intro E;exact(Fail(or_intror(or_intror E)))|].
assert(No:~(w2n op=53 \/exists c,w2n op=jump_byte c)).
{ intro Test;apply Fail;left;right;right;right;destruct Test as[Hit|Hit];[now left|right;now left]. }
exact(conj(fun E=>No(or_introl E))(conj(fun E=>No(or_intror(ex_intro _ false E)))(fun E=>No(or_intror(ex_intro _ true E))))).
Qed.

Theorem scan_after_arith input ctxt s0 k (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->mapped x ->reached Qz1d.entry_call start frame_iteration (dec_clock x) ->
digit_workspace_before start pl ->w2n pl+64<=w2n bs ->
reserved_full_head start x bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cache_step x t pl bs msg ->
saved_pending (dec_clock x) t j after_load_filter ->saved_pending (dec_clock x) t j after_arith_filter.
Proof.
intros D start M Mx At Digits PL (((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & Chain)
(ws & item & _ & _ & PW & _ & Loc & (Cache & _) & _) Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Ar.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Chain ev rec tail(conj Ev(conj Cur Spill)))as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct(log_arith_checks op Ar)as(Check & Price).
apply Bad.
change(cache_step x (state_frame t) pl bs msg);rewrite End.
assert(Placed:driver_stack_placed en)by(exists ev,rec;exact(conj Fr(conj Low(conj Gap(proj1 Live))))).
destruct(arithmetic_interval input ctxt s0 k en u op pl D M Hit Ar Fetch Call Digits Placed)as(_ & Keys & _ & _ & Mem).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Cache as(hp & H & _).
refine(interval_cache_step en u hp ws item pl bs msg ltac:(lia) ltac:(lia) Cache Loc H _ _ Dom Be Mem).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,en) (proj1 Mx) eq_refl _ _ Call).
Qed.

Theorem scan_after_memory input ctxt s0 k (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped x ->reached Qz1d.entry_call start frame_iteration (dec_clock x) ->
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->guest_arenas x ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n pl+64<=w2n bs ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->banked_buffer_head start x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cache_step x t pl bs msg ->
saved_pending (dec_clock x) t j after_arith_filter ->saved_pending (dec_clock x) t j after_memory_filter.
Proof.
intros D start M At Key Arena Before After PL ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & _) & Pre & _)
BufHead Layout Bad [Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj (conj Other _) _)))))).
all: pose proof(proj1 Live)as(Ev & Cur & _);
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _);
pose proof(executing_stack_floor x ev rec Live)as Low;
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit;
change(eval en frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;
intro Test.
all: apply Bad;change(cache_step x (state_frame t) pl bs msg);rewrite End.
- destruct(lookup_keeps_cache input ctxt s0 k en u ev rec (w2n op) bs pl rows n bo arr tx log buf address msg fence first lo kb
D Hit Test Fetch M Fr Gap Live (owned_packet_frame x en _ _ _ _ _ eq_refl Pre)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) Key Call)
as(ws & item & Cache & Late).
destruct Layout as(w & q & _ & _ & _ & _ & Loc & (Old & _) & _).
destruct(live_cache_unique en ws item w q Cache Old)as(-> & ->).
pose proof Cache as(h & H & _).
exists h,ws,item,item;split;[exact H|split;[exact Cache|split;[exact Loc|split;[intros X Away _;exact Away|exact Late]]]].
- destruct BufHead as(e & a0 & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
destruct Pre as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
destruct Layout as(ws & item & _ & _ & PW & _ & Loc & (Cache & _) & _).
pose proof Cache as(hp & H & _).
pose proof Hit as HitSite;clear Hit.
assert(Facts:bank_words en u ev rec /\
(forall key,List.In key [strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)key=FLOOKUP(globals en)key) /\
forall a,w2n a+8<=scratchStart ->memory u a=memory en a).
{ destruct Test as[Hit|(rev & Hit)];rewrite Hit in Fetch.
- exact(conj(mload_dispatch_bank en u ev rec Fetch M Fr Gap Live Buf Arena Call)
(proj2(mload_low_dispatch en u ev rec Fetch M Fr Low Gap(proj1 Live)Buf Arena Call))).
- exact(conj(output_dispatch_bank input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Gap Live Buf Arena Call)
(proj2(output_low_dispatch input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Low Gap Live Buf Arena Call))). }
destruct Facts as(Bank & Keys & Keep).

destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
refine(interval_cache_step en u hp ws item pl bs msg ltac:(lia) ltac:(lia) Cache Loc H _ _ Dom Be _).
+ unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,en) (proj1 M) eq_refl _ _ Call).
+ intros a _;apply Keep.
Qed.

Theorem scan_after_range input ctxt s0 k (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->mapped x ->reached Qz1d.entry_call start frame_iteration (dec_clock x) ->
guest_arenas x ->metered_head x ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->banked_buffer_head start x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cache_step x t pl bs msg ->
saved_pending (dec_clock x) t j after_memory_filter ->saved_pending (dec_clock x) t j log_writer_filter.
Proof.
intros D start M Mx At Arena Meter Sponge PL ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & _) & Pre & _)
BufHead (ws & item & _ & _ & PW & _ & Loc & (Cache & _) & _) Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(read_memory_code en (w2n op)))as[Test|No].
2:{ destruct(memory_partition en (w2n op) No (log_read_case _ _ Other))as[In|(_ & Fail)];[exact In|].
exfalso;exact(proj2(proj2(meter_ranges x en Meter eq_refl)) _ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct BufHead as(e & r0 & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
pose proof Cache as(hp & H & _ & Max & _).
pose proof(keccak_ready_at_dispatch start en M (declaration_base guestAst _ s0 D) Hit)as KR.
destruct(memory_read_interval input ctxt s0 k en u (w2n op) ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap H Max Call)
as(_ & Keys & Keep).
apply Bad.
change(cache_step x (state_frame t) pl bs msg);rewrite End.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
refine(cursor_cache_step en u hp ws item pl bs msg ltac:(lia) ltac:(lia) Cache Loc H _ _ Dom Be _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,en) (proj1 Mx) eq_refl _ _ Call).
- intros a A Bound;apply Keep;lia.
Qed.
End Qz25e8.

Module Qz25e9.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1cb6 Qz2101 Qz1cba Qz24a7 Qz2549 Qz254b Qz255d Qz255f Qz2292 Qz20b0 Qz20b3 Qz21b4 Qz2102 Qz21b2 Qz21b1 Qz21b3 Qz2316 Qz2097 Qz1d7c Qz2064 Qz2063 Qz21c8 Qz1a55 Qz248f Qz2430 Qz2541 Qz254c Qz1a6b Qz1f58 Qz24ed Qz24e8 Qz2312 Qz24ea Qz24ec Qz25c3 Qz20cd Qz22be Qz228a Qz1f1f Qz1f41 Qz21ae Qz25c0 Qz1f42 Qz1f55 Qzd62 Qz3 Qz2f5 Qz160b Qz1b19 Qz436 Qz191e Qz2016 Qz1f52 Qzfad Qzd91 Qz1bf Qz46 Qz1c5 Qz2e3 Qzd8a Qz113c Qzd57 Qz1ad0 Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz115a Qz50 Qz1b90 Qz1a3 Qz5 Qz1d Qz9ec Qz162 Qz1830 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import SourceSemantics Parameters.
Import Ast.
Import Parameters.
Import SourceSemantics.

Theorem scan_sload_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first s ->

storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
cache_step s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time (((Bank & Xs) & Chain) & _) Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target Layout.
destruct Bank as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & SlotSafe & Account).
destruct(readable_sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib HeadPath (or_intror Early) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl SlotSafe) Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)
as(_ & _ & RowsT & Pt & next & Ct & GapT & LocT & Carry).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.

destruct(initialized_sload_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)
as((Xt & Obs) & _).
exists hp,ws,cache,next;exact(conj Hp(conj (proj1 Prefix)(conj Loc(conj (Carry hp Hp)(proj1 Ct))))).
Qed.

Theorem scan_after_sload input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cache_step x t pl bs msg ->
saved_pending s t j saved_self_left ->saved_pending s t j saved_sload_left.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib HeadPath PL B After O BA Low KeyGap Early Before Key Ready Layout Bad Pending.
refine(scan_exclude x t j pl bs msg saved_self_left (fun v=>v=84) Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(scan_sload_dispatch input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys (reached_trans _ _ _ _ _ _ At Site) Time
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(proj1(meter_ranges x en Fuel Eq))
(joint_frame bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)
SP Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before) _
(readable_same bs tx msg fence first x en Eq Ready)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.

Theorem located_sstore_scan_cache input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->target_location s ev msg bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
cache_step s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout ((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_target_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) Target)
as(cm & target & Ptr & Cell & SlotSafe & Lookup).
destruct Target as(pm & addr & Ep & Ec & K0 & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(reserve_active_packet s bs tx msg fence first ev rec tail C (Res ev E))as RX.
destruct(located_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s ev) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q I=>Safe q(proj2(Both q I))) Off112 ltac:(lia) Lev)
as(Stt & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
destruct(located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia) Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
exists hp,ws,cache,next;exact(conj Hp(conj (proj1 Prefix)(conj Loc(conj (Carry hp Hp)(proj1 Ct))))).
Qed.

Theorem created_sstore_scan_cache input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->created_target s ev bs tx msg fence first ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
cache_step s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout ((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
pose proof Target as(pm0 & addr0 & P0 & C0 & K0 & Linit).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)Linit))))))
as(cm & target & Ptr & Cell & SlotSafe & Account).
rewrite Ptr in P0;injection P0 as <-;rewrite Cell in C0;injection C0 as <-.
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(reserve_active_packet s bs tx msg fence first ev rec tail C (Res ev E))as RX.
destruct(created_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s ev) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q I=>Safe q(proj2(Both q I))) Off112 ltac:(lia) Lev)
as(Stt & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
destruct(created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia) Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
exists hp,ws,cache,next;exact(conj Hp(conj (proj1 Prefix)(conj Loc(conj (Carry hp Hp)(proj1 Ct))))).
Qed.

Theorem readable_sstore_scan_cache input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
cache_step s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Saved.
pose proof(proj1(proj1 X))as(E & _).
pose proof(proj2(proj2(proj1(proj1 Joint))))as Reads.
destruct(proj1 Saved ev E)as(pm & addr & Ptr & Cell & [K|K] & Place).

- refine(located_sstore_scan_cache input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved)) Reads Older Above Packet _).
exists pm,addr;auto.

- refine(created_sstore_scan_cache input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved)) Reads Older Above Packet _).
exists pm,addr;auto.
Qed.

Theorem scan_after_sstore input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cache_step x t pl bs msg ->
saved_pending s t j saved_sload_left ->saved_pending s t j saved_sstore_left.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Good Ready Layout Bad Pending.
refine(scan_exclude x t j pl bs msg saved_sload_left (fun v=>v=85) Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)as(((H & Xs) & C) & _).
destruct H as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l & X) & _).
refine(readable_sstore_scan_cache input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys (reached_trans _ _ _ _ _ _ At Site) Time Chain N X (C ev rec tail Chain)
(proj1(meter_ranges x en Fuel Eq))
(joint_frame bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)
SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before) _ Older Above Stop
(readable_same bs tx msg fence first x en Eq Ready)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.

Theorem scan_after_log (start x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
mapped start ->reached Qz1d.entry_call start frame_iteration s ->
guest_arenas x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->
~cache_step x t pl bs msg ->
saved_pending s t j saved_sstore_left ->saved_pending s t j saved_log_left.
Proof.
intros s M At Ax Good La Before After Sep Bank Fuel Bad Pending.
refine(scan_exclude x t j pl bs msg saved_sstore_left (fun v=>160<=v<=164) Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
pose proof(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq La)as Layout.
assert(Arena:guest_arenas en)by(change(guest_arenas(state_frame en));rewrite Eq;exact Ax).
pose proof(proj1(meter_ranges x en Fuel Eq))as Copy.
assert(Ready:log_layout_ready en bs pl rows n bo arr tx log buf address msg fence first lo).
{ destruct(classic(log_layout_ready en bs pl rows n bo arr tx log buf address msg fence first lo))as[Yes|No];[exact Yes|].
exfalso;apply(active_packet_clear en bs pl rows n bo arr tx log buf address msg fence first lo (proj1 Head)(proj1(proj2 Head))).
refine(log_layout_obstruction start en bs pl rows n bo arr tx log buf address msg fence first lo kb Layout _ No).
intro Scr;apply No;exact(scratch_log_layout en bs pl rows n bo arr tx log buf address msg fence first lo Scr). }
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(selected_buffer start x en Eq Le Bank)as Bn.
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)
as(((B & Xs) & _) & (P & Rt & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Buf:placed_frame_buffer en ev).
{ destruct Bn as(e & rr & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold active_child in E,Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
destruct(copy_cells en ev Buf Arena (Copy ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(load_cell_word en ev 16)as H16.
pose proof(ex_intro _ _ (conj H32 Align):len_aligned en ev)as Al.
destruct(log_meter_dispatch start en u root stack ev rec tail l (w2n op) _ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St & Obs) & _).
destruct Layout as(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Rows).
destruct Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep0).
pose proof X as(_ & (Act & _) & _ & L88).
pose proof(log_cache_storage en ev rec l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm ws item Act L88 Ev (proj1 Ready) Cache Lay)as Storage.
destruct(log_protected_dispatch start en u root stack ev rec tail l (w2n op) _ _ hp _ Storage
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_ & Bs & Ts & Keep & _ & stop & Ptr & A & Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Be & _).
exists hp,ws,item,item;split;[exact(proj1 Lay)|split;[exact Cache|split;[exact Loc|split;[intros F Away _;exact Away|]]]].
destruct Cache as(h & H & _ & _ & Low & C).
pose proof(proj1 Lay)as H0;unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
exists stop;split;[exact Ptr|split;[exact A|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(cache_regions_frame en u hp stop ws item C (proj1 Bounds) _ D Be _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,en)(proj1 Men) eq_refl _ _ Call).
- intros base len a Region Fit;apply Keep;right;exists base,len;auto.
Qed.
End Qz25e9.

Module Qz25ea.
Import Qzea5.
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
Import Qz25bd Qz2216 Qz21b4 Qz21b3 Qz2097 Qz2064 Qz2063 Qz1a55 Qz2430 Qz22f6 Qz24f1 Qz25c3 Qz25e6 Qz25e8 Qz25e9 Qz1f41 Qz21ae Qz25c0 Qzd62 Qz3 Qz437 Qz160b Qz34d Qz436 Qz250 Qz1c5 Qz1c6 Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf Qz17 Qz2a3 Qzdfe Qz2c4 Qz2ff Qz60f Qz10 Qz7e Qz1a3 Qz5 Qzd2f Qz1d Qzc Qz9ec Qz1830 Qz5f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qz34d.finish_body).

Local Abbreviation Valid:=(fun x:S=>Layout x /\G x /\Good x /\Boundary x /\
readable_launcher bs tx msg fence first x /\guest_arenas x /\metered_head x /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb)).

Lemma scan_boundary input ctxt s0 k sys lower (a b:S) j:
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n(block_key_address bs)+64<=w2n log ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1d.entry_call start driver head ->mapped head ->mapped start ->digit_workspace_before start pl ->w2n pl+64<=w2n bs ->w2n sponge_frontier<=w2n pl ->w2n kb+128<=w2n pl ->
input_nibble_order start pl ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
storage_key_order bs tx ->lo<=w2n stop ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n address ->
Qzf43.driver_prefix head a ->enters_loop frame_guard a=true ->
evaluate(frame_iteration,dec_clock a)=(None,b) ->source_work statement_steps frame_iteration(dec_clock a)=Some j ->
Valid a ->joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock b) ->
~cache_step a b pl bs msg ->cleanup_step (dec_clock a) b j \/record_launch (dec_clock a) b.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Fit Before After Addr P O I W Va Post Writer.
apply saved_boundary.
pose proof Va as(La & Ga & GoodA & (Sep & Bank & Joint) & Ready & Arena & Fuel & Key).
pose proof(proj1(proj2(proj2 Ready)))as Read.
pose proof(proj2(proj1(proj2 Ga)))as Fields.
pose proof(proj1 Sep)as ReservedHead.
destruct(frame_loop_enter a O)as(w & Enter & Pos & Cl).
pose proof(reached_trans _ _ _ _ _ _ Seen(buffer_prefix_reached head a P))as Loop.
assert(AtA:reached Qz1d.entry_call start frame_iteration(dec_clock a))
by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl)).
pose proof(path_mapped _ _ _ _ Mh (buffer_prefix_reached head a P))as Ma.
rewrite Start in AtA,ReservedHead,La,Sep,Bank,Mstart,Digits,Sys,Unpaired,Pairs,Nib.
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head a P))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
refine(scan_after_destruct input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)
(readable_same bs tx msg fence first a (dec_clock a) eq_refl Ready)
(proj1(proj2 Ga))
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo a (dec_clock a) eq_refl GoodA)
Before After (storage_layout_frame _ a (dec_clock a) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl La)
Post
(separated_tick (set_clock k s0) bs pl rows n bo arr tx log buf address msg fence first lo a Sep)
(selected_buffer _ a (dec_clock a) eq_refl ltac:(change(clock a-1<=clock a);lia) Bank) Joint Writer _).
refine(scan_after_log (set_clock k s0) a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
Mstart AtA Arena GoodA La Before After Sep Bank Fuel Writer _).
refine(scan_after_sstore input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D Mstart (declaration_base guestAst _ s0 D) Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path) (ex_intro _ driver Path) PL Before After
OutOrder BA Limit KeyGap Kpl Ga Key Addr ltac:(lia) Len GoodA Ready La Writer _).
refine(scan_after_sload input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D Mstart (declaration_base guestAst _ s0 D) Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib (ex_intro _ driver Path) PL Before After
ltac:(lia) BA ltac:(lia) KeyGap Kpl Ga Key Ready La Writer _).
refine(scan_after_self input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys MainIter Unpaired Pairs TimeSys ltac:(lia) Fields Before After La Sep Bank Joint Ready Writer _).
refine(scan_after_tstore input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys MainIter Unpaired Pairs TimeSys Before After Fields Key Kpl PL La Sep Bank Joint Fuel Writer _).
refine(scan_after_accounts input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys (reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))
Unpaired Pairs TimeSys ltac:(lia) Before After KeyGap Sep Bank Joint La Fuel Writer _).
refine(scan_after_range input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Mstart Ma AtA Arena Fuel SP PL Sep Bank La Writer _).
refine(scan_after_memory input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Ma AtA Key Arena Before After PL Sep Bank La Writer _).
refine(scan_after_arith input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Mstart Ma AtA Digits PL ReservedHead La Writer _).
exact(scan_after_load input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb j D AtA
(path_mapped _ _ _ _ Mh (buffer_prefix_reached head a P)) ReservedHead La I W Writer).
Qed.
Lemma scan_launch_only input ctxt s0 k sys lower (a b:S):
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n(block_key_address bs)+64<=w2n log ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1d.entry_call start driver head ->mapped head ->mapped start ->digit_workspace_before start pl ->w2n pl+64<=w2n bs ->w2n sponge_frontier<=w2n pl ->w2n kb+128<=w2n pl ->
input_nibble_order start pl ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
storage_key_order bs tx ->lo<=w2n stop ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n address ->
Qzf43.driver_prefix head a ->enters_loop frame_guard a=true ->
evaluate(frame_iteration,dec_clock a)=(None,b) ->enters_loop frame_guard b=true ->
Valid a ->Layout b ->Boundary b ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
~cache_step a b pl bs msg ->record_launch (dec_clock a) b.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Fit Before After Addr P O I N Va Lb PostB Low Pl Bo NoCache.
destruct(source_work_total statement_steps frame_iteration(dec_clock a))as(j & W).
destruct(scan_boundary input ctxt s0 k sys lower a b j Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits
PL SP Kpl Nib OutOrder BA Limit OrderK Len Fit Before After Addr P O I W Va (proj2(proj2 PostB)) NoCache)
as[Finish|Launch];[|exact Launch].
pose proof Va as(La & Ga & GoodA & (Sep & Bank & Joint) & Ready & Arena & Fuel & Key).
destruct(frame_loop_enter a O)as(w & Enter & Pos & Cl).
pose proof(path_mapped _ _ _ _ Mh (buffer_prefix_reached head a P))as Ma.
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head a P))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
exfalso;pose proof(Qz2216.continuing_cleanup (dec_clock a) b j Ma I N Finish)as Clean.
assert(Fence:w2n bs<=w2n fence).
{ destruct(proj1(proj1 Ga))as(_ & _ & _ & _ & _ & _ & _ & BT & TF & _);lia. }
subst start.
apply(no_scan_pop_write input ctxt s0 k lower sys head a b
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb
D Mstart (declaration_base guestAst _ s0 D) Sys MainIter Unpaired Pairs TimeSys
PL Before After OutOrder BA Limit SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path) OrderK Fit Low Addr Pl Bo Ga La
(conj Sep(conj Bank Joint)) Ready GoodA).
refine(scan_success_only (set_clock k s0) head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
a b Ma Ga (proj1 Va) Lb GoodA (proj1(proj2(proj2(proj2 Va)))) Ready
Fit Before After Low Addr Fence Pl Bo I NoCache _).
exact(scan_cleanup (set_clock k s0) (dec_clock a) b bs pl rows n bo arr tx log buf address msg fence first lo
Ma Clean (proj1 PostB)).
Qed.
End Cleanup.
End Qz25ea.

Module Qz25eb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz1cc3 Qz1cba Qz1cc4 Qz1f39 Qzd62 Qz1bf9 Qzd68 Qzdfe Qzf0b Qz67b Qz9fd Qz9ec Qz162 Qz9f7 Qzc31.
Open Scope N_scope.
Import alignment.

Import Parameters.

(* Only the relocated segments need dynamic separation. The original
   storage cache and the ws record lie in the protected input prefix. *)
Definition scan_high_arrays (msg:word 64) item p k:=
instance_segments item p k /\w2n msg+176<=w2n p.

Lemma scan_cache_from_high {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop ws item h:
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=add_interval base packet stop in
sourceBase<=w2n ws ->w2n ws+40<=w2n bs ->storage_key_order bs tx ->
heap_ptr_at s h ->witness_storage_cache s h ws item ->cache_locations pl bs msg item ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning s bs tx msg fence first(scan_high_arrays msg item) ->
cache_prefix s ws item (block_key_address bs) bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros base owns Low End (L & U) H Ready Loc Base High.
destruct(combine_runtime_regions s bs tx msg fence first _ _ Base High)
as(hp & os & fs & ws0 & Ptr & Al & Max & Bt & Tf & Fm & Mf & Fh & Bs & Ts & Bl & Tx & Warm & Gr & ND & Bounds).
assert(hp=h)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
assert(Band:forall b k,cache_regions ws item b k ->
(88<=w2n b /\w2n b+k<=w2n bs) \/scan_high_arrays msg item b k).
{ intros b k [(-> & ->)|J];[left;unfold sourceBase in Low;lia|].
destruct(Loc b k J)as[(_ & E)|After];[|right;exact(conj J After)].
destruct Ready as(_ & _ & _ & _ & Start & _ & Wide & Live).
pose proof(table_contents_segments s h _ _ _ _ Live Start Wide b k J);left;lia. }
assert(Key:cache_key_apart ws item bs).
{ intros b k I;specialize(Band b k I);unfold scan_high_arrays,segment_apart in *;lia. }
refine(conj(ex_intro _ h(conj H(conj Al(conj Max(conj Low Ready)))))(conj Key(conj _ _))).
- intros b k J;specialize(Key b k J);unfold segment_apart in *;lia.
- exists h,os,fs,ws0;split.
+ do 13(split;[assumption|]);split;[|split;[exact ND|intros b k J;exact(Bounds b k(or_introl(or_introl J)))]].
split;[|exact(proj2 Gr)];intros q I;split;[exact(proj1(proj1 Gr q I))|].
intros b k p len J;exact(proj2(proj1 Gr q I)b k p len(or_introl(or_introl J))).
+ intros q I b k p len J S.
destruct(Band b k J)as[(B & E)|A];[|exact(proj2(proj1 Gr q I)b k p len(or_intror A)S)].
assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
pose proof(proj2(proj1 Gr q I)_ _ p len(or_introl Q)S)as Apart.
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Apart;lia.
Qed.
End Qz25eb.

Module Qz25ec.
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
Import Qz1cb6 Qz1cba Qz21b1 Qz1f41 Qz25c0 Qzdb Qz2f5 Qz46 Qz1c5 Qz17 Qzefa Qz9fa Qz5 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz25ce Qz25eb Qz20fc Qzc31 Qz1c6 Qzf43 Qz2c4 Qzf Qz50 Qz1cc4 Qz162 Qz1 Qzc Qzf0b Qzd68 Qz67b.

Definition packet_clear (s:S) (packet:word 64):Prop:=
forall ws item,live_cache s ws item ->forall b len,instance_segments item b len ->segment_apart b len packet 96.

Lemma packet_clear_initial (s:S) bs packet ws item:
witness_storage_cache s bs ws item ->w2n bs<=w2n packet ->packet_clear s packet.
Proof.
intros C Bound w next (hp & _ & _ & _ & Low & K & (_ & Slot) & _ & _ & B & W & St & T).
pose proof C as(Key & (_ & At) & _ & _ & B' & W' & S' & T').
rewrite K in Key;injection Key as <-.
rewrite Slot in At;injection At as Same.
pose proof(read_reusable_instance s bs item
(conj B'(conj W'(conj S'(fresh_contents_reusable _ _ _ _ _ _ T')))))as X.
pose proof(read_reusable_instance s hp next
(conj B(conj W(conj St(fresh_contents_reusable _ _ _ _ _ _ T)))))as Y.
rewrite Same in Y;rewrite X in Y;subst next.
intros b len Seg;left;pose proof(cache_regions_fit s bs _ item Low C b len(or_intror Seg));lia.
Qed.

Lemma packet_clear_step (s t:S) bs tx msg fence first owns packet stop pl:
runtime_tables_owning s bs tx msg fence first (add_interval owns packet stop) ->
w2n packet+96<=w2n stop ->packet_clear s packet ->cache_step s t pl bs msg ->packet_clear t packet.
Proof.
intros(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
Size Old (hp & ws & item & next & Ptr & C & Loc & Carry & New) w q Live b len Seg.
destruct(live_cache_unique t ws next w q New Live)as(-> & ->).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl))).
assert(A:apart_from(fun c k=>c=packet /\k=96)item).
{ intros c k d j (-> & ->) Sg;specialize(Old ws item C d j Sg);unfold segment_apart in *;lia. }
destruct(Carry _ A ltac:(intros c k (-> & ->);lia) packet 96 b len(conj eq_refl eq_refl)Seg);unfold segment_apart;auto.
Qed.

Lemma packet_clear_prefix (start head:S) bs pl rows n bo arr tx log buf address msg fence first owns packet stop lower:
packet_clear head packet ->w2n packet+96<=w2n stop ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
mapped x /\runtime_tables_owning x bs tx msg fence first (add_interval owns packet stop) /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb) ->
(forall x y,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<clock y ->
packet_clear x packet ->cache_header_write x y pl bs ->~cache_step x y pl bs msg ->packet_clear y packet) ->
forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->packet_clear x packet.
Proof.
intros Seed Size Ready Write x Pr;induction Pr as[|a b P IH On Step];intros Again Lt.
- exact Seed.
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(M & Tables & kb & A).
destruct(classic(cache_step a b pl bs msg))as[Keep|Fail].
+ exact(packet_clear_step a b bs tx msg fence first owns packet stop pl Tables Size IH Keep).
+ apply(Write a b P On Step Again Lt IH);[|exact Fail].
destruct(Ready b (prefix_next _ _ _ P On Step) Again Lt)as(_ & _ & kb' & B).
destruct A as(ws & item & L & W & PW & Placed & Loc & C & Rest).
destruct B as(w & next & _ & _ & _ & _ & _ & (New & _) & _).
pose proof(proj1 C)as Cache.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & (_ & At) & _ & Base & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_iteration,dec_clock a) (proj1 M) eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in At;rewrite Id in At;injection At as ->.
exists ws,item;refine(conj Cache(conj PW(conj Base(conj End _)))).
apply NNPP;intro Same;apply Fail.
pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exists hp,ws,item,item;refine(conj Ptr(conj Cache(conj Loc(conj _ New)))).
intros X Away _;exact Away.
Qed.
End Qz25ec.

Module Qz25ed.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1157 Qz1d6c Qz2181 Qz1ef0 Qz2235 Qz2192 Qz2197 Qz2253 Qz1f41 Qzd62 Qz3 Qz1 Qz13ce Qz1d75 Qz436 Qz22 Qz1170 Qz116d Qzd57 Qz1192 Qz1155 Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz115a Qzf17 Qz50 Qz1a3 Qzd6c Qz5 Qz1d Qz9ec Qz1a2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem ext_code_lookup_placed input ctxt s0 k sys ex ef v lower ws row kb bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->placed_prefix ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
placed_prefix ef ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Work Prefix RM C Idx Order Addr Mode Run.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys Visit)as At.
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
assert(Get:reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)en).
{ eapply Qz1a3.reached_trans;[exact Visit|rewrite Sh;exact In]. }
assert(CacheZ:placed_prefix z ws row kb bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(placed_frame_eq ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)as Cen.
split.
- exact(get_account_placement input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia) Work Sponge target Kp Kb Kaddr (proj2 Cen)(proj1 Cen)).
- exact(get_account_cache input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia) Work Sponge target Kp Kb Kaddr (proj2 Cen)). }
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(placed_frame_eq last1 ef ws row kb bs pl rows n bo arr tx log builder msg fence first Ft1).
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
pose proof(get_code_placed en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2 (placed_frame_eq z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
apply(placed_frame_eq last2 last1 ws row kb bs pl rows n bo arr tx log builder msg fence first Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(placed_frame_eq u2 last2 ws row kb bs pl rows n bo arr tx log builder msg fence first Final(placed_frame_eq z2 u2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache2)).
Qed.

Theorem setup_lookup_storage address lo kb input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64) buf msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
executing_stack_state ex ev rec ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
storage_layout start ex bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start ef bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start builder Sys Visit U P Time Sponge Gap After Stack RM C Idx Order Addr Mode Run
(ws & row & items & Work & PW & Placed & Loc & Cache & Sep & Rows).
destruct(setup_lookup_frames input ctxt s0 k sys ex ef v lower ev rec bs pl rows n bo arr tx log builder msg fence first target
D Sys Visit U P Time Sponge Gap After Stack RM C Idx Order Addr Mode Run)as(_ & _ & R & _).
destruct(ext_code_lookup_placed input ctxt s0 k sys ex ef v lower ws row kb bs pl rows n bo arr tx log builder msg fence first target
D Sys Visit U P Time Sponge Work (conj Placed Cache) RM C Idx Order Addr Mode Run)as(Pt & Ct).
exists ws,row,items;exact(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Sep (R _ _ _ _ _ Rows))))))).
Qed.
End Qz25ed.

Module Qz25ee.
Import Qz21b1.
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
Import asm.
Import Ast HostMemory.
Import extra.
Import alignment.
Import lemmas.
Import SourceSemantics Parameters.
Import Qzd6b Qz1cba Qz1ef2 Qz1cc4 Qz2579 Qz1f40 Qz20fd Qz2255 Qz253a Qz25ec Qz25d4 Qz223f Qz2253 Qz25ed Qz1f39 Qz1d6e Qz1f1f Qz1f41 Qz2157 Qzd62 Qz3 Qz1 Qz13ce Qz16f4 Qz436 Qz1a85 Qzd57 Qz1192 Qz260 Qz1155 Qz1ccc Qz11fa Qzdfe Qz60f Qz14f4 Qz7e Qz12f9 Qz115a Qz50 Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz162 Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition scan_storage_layout {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb :=
exists ws item L,witness_cache_after_workspaces start ws /\w2n pl+64<=w2n ws /\
cache_placed s ws bs /\(cache_locations pl bs msg item /\forall b len,instance_segments item b len ->w2n b+len<=lo-96 \/lo<=w2n b) /\
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L item /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L.

Lemma scan_layout_base {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros(ws & item & L & Work & PW & Placed & (Loc & _) & Rest).
exists ws,item,L;exact(conj Work(conj PW(conj Placed(conj Loc Rest)))).
Qed.
Section ScanStorageLayoutPrefix.
Lemma scan_storage_layout_frame {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->state_frame y=state_frame x ->
scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Eq (ws & item & L & Work & PW & Placed & Loc & C & Sep & Rows).
exists ws,item,L;refine(conj Work(conj PW(conj (cache_placed_eq x y ws bs Eq Placed)(conj Loc(conj _(conj Sep _)))))).
- exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Eq C).
- exact(rows_frame_step x y bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo L Before After Eq Rows).
Qed.
End ScanStorageLayoutPrefix.

Section ScanFreshStorage.
Lemma scan_fresh_storage {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fresh_step x y ->scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After (hp & stop & Frame & Keys & Hi) (ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
pose proof Cache as(_ & _ & _ & top & _ & _ & _ & (Ht & _ & _ & BT & TF & FM & MF & FH & _) & _).
unfold heap_ptr_at in H,Ht;rewrite H in Ht;injection Ht as <-.
apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
intros q _ Bound;apply Keep;lia.
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
exact(cache_prefix_heap_only x y ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp stop Cache H Ptr Al Bounds Keys D B Keep).
- refine(rows_heap_step x y hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Frame _ Before After).
intros k [<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.
End ScanFreshStorage.

Section ScanSetupStorage.
Lemma scan_setup_storage (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb:
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
setup_data s bs pl rows n bo arr tx log buf address msg fence first lo t ->
(forall ws,88<=w2n ws ->w2n ws+40<=w2n bs ->setter_band s t ws bs) ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros (ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows) (R & C) Band.
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj (C ws item kb Cache)(conj Gap (R items Rows))))))).
destruct(cache_slot_below_block s ws bs item (proj1 Cache) Placed)as(Low & Top).
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
intros q Bound;apply(Band ws Low Top q);lia.
Qed.
End ScanSetupStorage.

Section ScanSetupLookupStorage.
Theorem scan_setup_lookup_storage address lo kb input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64) buf msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
executing_stack_state ex ev rec ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
scan_storage_layout start ex bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start ef bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start builder Sys Visit U P Time Sponge Gap After Stack RM C Idx Order Addr Mode Run
(ws & row & items & Work & PW & Placed & Loc & Cache & Sep & Rows).
destruct(setup_lookup_frames input ctxt s0 k sys ex ef v lower ev rec bs pl rows n bo arr tx log builder msg fence first target
D Sys Visit U P Time Sponge Gap After Stack RM C Idx Order Addr Mode Run)as(_ & _ & R & _).
destruct(ext_code_lookup_placed input ctxt s0 k sys ex ef v lower ws row kb bs pl rows n bo arr tx log builder msg fence first target
D Sys Visit U P Time Sponge Work (conj Placed Cache) RM C Idx Order Addr Mode Run)as(Pt & Ct).
exists ws,row,items;exact(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Sep (R _ _ _ _ _ Rows))))))).
Qed.
End ScanSetupLookupStorage.

Section ScanWorldStorage.
Lemma scan_world_storage {F}(start x z:state 64 F)hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall ws item,live_cache x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep
(ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows).
pose proof(Keep ws item (proj1 Cache))as Mem.
destruct(cache_slot_below_block x ws bs item (proj1 Cache) Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & _).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h & H & _ & _ & Base & Ready) & Clear & Buf & _).
pose proof(heap_fold x hp h P H)as E;subst h.
split.
+ exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(cache_regions_frame x z hp stop ws item Ready (proj1 Span) (Keys (strlit "ws")ltac:(cbn;tauto)) D B0 _).
intros b len a R C.
destruct(cache_regions_fit x hp ws item Base Ready b len R)as(_ & _ & End).
unfold contained_word in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(instance_segment_after_header x hp item Re b len Seg);lia.
+ refine(conj Clear(conj Buf _)).
destruct Cache as (_ & _ & _ & q & o & f & w & L & Sep).
pose proof(heap_fold x hp q P(proj1 L))as E;subst q.
exists stop,o,f,w;split;[|exact Sep].
refine(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop o f w L T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A);lia|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)].
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
refine(fresh_row_frame x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm items
Rows Lay After D B0 _ Bs Ts _ (ex_intro _ stop(conj T(conj Al Span)))).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a [[B|[Tx|[M|(r & b & len & I & Seg & Cell)]]]|J];apply Mem;
try solve[unfold contained_word in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold contained_word in Cell;unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End ScanWorldStorage.

Lemma scan_layout_intro (start s:S)bs pl rows n bo arr tx log buf address msg fence first packet kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
packet_clear s packet ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb.
Proof.
intros (ws & item & L & Work & PW & Placed & Loc & C & Rest) Clear.
exists ws,item,L;refine(conj Work(conj PW(conj Placed(conj (conj Loc _) (conj C Rest))))).
intros b len Seg;destruct(Clear ws item(proj1 C)b len Seg);lia.
Qed.

Lemma scan_layout_clear (start s:S)bs pl rows n bo arr tx log buf address msg fence first packet kb:
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
packet_clear s packet.
Proof.
intros (ws & item & L & Work & PW & Placed & (Loc & Gap) & C & Rest) w q Live b len Seg.
destruct(live_cache_unique s ws item w q(proj1 C) Live)as(-> & ->).
unfold segment_apart;destruct(Gap b len Seg);lia.
Qed.
End Qz25ee.

Module Qz25ef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c3f BBCopy Qz20b5 Qz20ff Qz20fe Qz2097 Qz3 Qz1cad Qz1b19 Qz1bf Qz1c6 Qz2e3 Qz113c Qz13c1 Qz17 Qz2a3 Qz13a3 Qz90 Qz60f Qz62f Qz7e Qz50 Qz1b90 Qz1a3 Qz5 Qz1d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import Qz2100 Qz1ad0 Qzd62 Qz2094 Qz2068.

(* A dispatch only spends the facts from its own preceding loop head. *)
Lemma dispatch_layout_at start head x y lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
lower<=cut ->cut<=clock y ->read_origin head x y ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Le Time (pre & next & Prefix & On & _ & _ & Frame & _ & _ & Strict) Prior Credit.
exists cut,pre;exact(conj Le(conj Prefix(conj On(conj (N.le_lt_trans _ _ _ Time Strict)(conj Frame(conj Prior Credit)))))).
Qed.

Lemma layout_dispatch_inputs start head x lower bs pl rows n bo arr tx log buf address msg fence first lo:
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x /\
copy_ready x /\(forall op,~packet_range_failure x op).
Proof.
intros (cut & pre & _ & Prefix & On & Cut & Eq & Pre & Meter).
destruct(Pre pre Prefix On Cut)as(_ & _ & Joint).
pose proof(Meter pre Prefix On Cut)as Bound.
split;[exact(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) x Eq Joint)|].
change(state_frame x=state_frame pre)in Eq.
destruct(meter_ranges pre x Bound Eq)as(Copy & _ & Safe);exact(conj Copy Safe).
Qed.

Theorem layout_funded_chain start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo:
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call a ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head a lower bs pl rows n bo arr tx log buf address msg fence first lo ->
guest_arenas a /\copy_ready a /\
exists root stack ev rec tail l,nested_frames root stack ((ev,rec)::tail) /\xinv ev rec tail l a /\
reserved_chain a bs tx msg fence first ((ev,rec)::tail) /\placed_frame_buffer a ev /\current_chain a ev rec tail.
Proof.
intros main M Base U P Sys Path At Time (cut & pre & Le & Prefix & On & Strict & Frame & Before & Past).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct(Before pre Prefix On ltac:(lia))as(((Full & C) & _) & (ev & rec & tail & root & stack & X & N & Spill & _ & _ & Buffer & _) & _).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame pre a pre root stack ev rec tail l bs tx msg fence first N Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix))as Visit.
pose proof(consumer_arenas start pre frame_loop lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Frame;exact Buffer).
assert(Aa:guest_arenas a)by(change(guest_arenas(state_frame a));rewrite Frame;exact Arena).
pose proof(proj1(meter_ranges pre a (Past pre Prefix On ltac:(lia)) Frame))as Span.
split;[exact Aa|split;[exact Span|]].
exists root,stack,ev,rec,tail,l;refine(conj N(conj Xa(conj Ca(conj Buf _)))).
exact(conj(proj1(proj1(proj1 Xa)))(conj(proj1(proj2(proj1(proj1 Xa))))
(spill_chain_memory pre a ev rec _ (f_equal memory Frame) Spill))).
Qed.
End Qz25ef.

Module Qz25f0.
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
Import Qz1b21 Qzecc.
Theorem quiet_transfer_journal_count {F}(s t:state 64 F) ev msg r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 112=panSem.Word msg ->quiet_transfer s msg ->
evaluate(prologue,s)=(r,t) ->r<>Some Error ->
FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C E Ptr Q Run Good.
destruct(quiet_prologue_dispatch s t ev msg r C E Ptr Q Good Run)as[(_ & Same)|(mid & last & Prefix & _ & Same & Dispatch & End)].
{ now rewrite(f_equal snd Same:globals t=globals s). }
rewrite(f_equal snd End:globals t=globals last),<-(f_equal snd Same:globals mid=globals s).
exact(run_keeps_key _ _ (proj1 dispatch_journal_check)(prologue_dispatch,mid)
(eq_trans(evaluate_code_invariant _ _ _ _ Prefix) C)(proj2 dispatch_journal_check) r last Dispatch).
Qed.
Theorem quiet_transfer_start_count {F}(s t:state 64 F) ev msg ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 112=panSem.Word msg ->quiet_transfer s msg ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run.
destruct(frame_start_bound_result _ _ _ C Run)as(en & z & before & last & Entry & Code & Inside & Path & Tail & End).
set(J:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "journal_n")).
assert(Same:forall u v,state_frame u=state_frame v ->J u=J v)by(intros u v E;exact(f_equal J E)).
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->r<>Some Error ->J z=J s).
{ intros r B Good;rewrite <-(Same _ _ Entry);apply(quiet_transfer_journal_count en z ev msg r Code);try assumption.
- rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- unfold gas_cell;rewrite(f_equal memory Entry:memory en=memory s);exact Ptr.
- change(quiet_transfer(state_frame en)msg);rewrite Entry;exact NoTransfer. }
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
End Qz25f0.

Module Qz25f1.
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
Import Qz238c Qz2388 Qz239a Qzdb Qz3 Qz2f5 Qz2a5 Qz13ce Qz1717 Qzd91 Qz150 Qz46 Qz2b2 Qze5 Qz2e3 Qzd8a Qz1b1a Qz4aa Qz260 Qz17 Qz13a3 Qz2b4 Qzef7 Qz2ff Qz50 Qz51 Qz4b7 Qzeba Qz5 Qz96d Qzf53 Qz5f Qz25f0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Definition stable:= [strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"].
Local Example stable_keys:forallb(fun key=>forallb(Qz2f5.entry_ok key no_fresh_tx)(functions guestAst) &&
keeps_key key no_fresh_tx begin_generic)stable=true.
Proof. vm_compute;reflexivity. Qed.

Lemma quiet_launch_keys (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->message_site s t ev rec ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
forall key,List.In key (journal_key::stable) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0 ((Ev & Old & Emp0 & _) & _) Between
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len) Run key [<-|Other].
2:{ pose proof(proj1(forallb_forall _ _)stable_keys key Other)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(run_keeps_key _ _ Closed(begin_generic,s)(proj1 Ms)Checked _ _ Run). }
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S0;injection S0 as <-.
destruct(output_open_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:ordered_arenas hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply ordinary_aligned_cell;rewrite(proj2 Ms)in Valid;exact Valid).
unfold ordered_arenas;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(returned_frame_open_length en opened ev msg fp msg _ frame Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:continuation_word en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(frame_open_separation en opened ev fp msg frame (proj1 Me) Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(mapped_preserved _ _ _ _ Open Me)as Mo.
pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(resume_output_marks begin_generic s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(frame_open_saved_link en opened ev rec(n2w 1)msg _ (proj1 Me) Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(frame_open_disjoint_memory en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom(load_cell_word en msg 40)(load_cell_word en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite (Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Final:memory_globals t=memory_globals final).
{ transitivity(memory_globals last);[exact(f_equal (@memory_globals _) Outer)|rewrite Last;exact Fin]. }
assert(Ev':active_child entry child)by(unfold active_child;rewrite Gentry;exact Act).
assert(Ptr:gas_cell entry child 112=panSem.Word msg).
{ unfold gas_cell;rewrite Above;[exact Msg|rewrite frame_slot_offset by lia;lia]. }

pose proof(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men) HighCell Qt)as Q.
pose proof(quiet_transfer_start_count entry final child msg out (proj1 Men) Ev' Ptr Q Body)as Count.
assert(Check:call_global_check (strlit "journal_n")(preserves_key (strlit "journal_n") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
unfold journal_key;rewrite(f_equal snd Final:globals t=globals final),Count,Gentry,
(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check en opened _ (proj1 Me) Open),Gen,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz25f1.

Module Qz25f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz20fd Qz21c6 Qz1f41 Qzd62 Qzd57 Qz5 Qz13e9.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table guestAst.

Import panLang.

Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Lemma refund_below_scratch (s t:S):
refund_path s t ->forall q,w2n q+8<=scratchStart ->memory t q=memory s q.
Proof.
intro Path;induction Path as[x y (_ & _ & _ & Keep)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- exact Keep.
- exact(proj2(proj2(stack_phrase_catalog_footprint stmt x y ev rec fuel r Check M Fr St Run Flow))).
- exact Low.
- intros q Bound;exact(eq_trans(J q Bound)(IH q Bound)).
Qed.

Lemma refund_storage start (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->refund_path s t ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Path (ws & item & L & Work & PW & Placed & Loc & Prefix & Gap & Rows).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix Placed).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(refund_below_scratch s t Path);lia.
- exact(refund_cache s t ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Path Prefix).
- exact(refund_rows s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End Transport.
End Qz25f2.

Module Qz25f3.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze82 Qz183 Qz161 Qz1a6 Qz464 Qz7f Qz51.

Import Qz52c Qze83 Qz6b0 Qz681 Qz5c9 Qz5c7 Qz2a0 Qzda Qz152.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
End Qz25f3.

Module Qz25f4.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze82 Qz183 Qz161 Qz1a6 Qz464 Qz7f Qz51.

Import Qz52c Qze83 Qz6b0 Qz681 Qz5c9 Qz5c7 Qz2a0 Qzda Qz152.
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
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fa Qz9fb Qz9f8 Qz9f9 Qz9f7.
Import alignment.
Import Qz9fd Qz9fe Qzdee Qz9fa Qz599 Qze04 Qzded Qzd6b Qzc30.
Import Qzd7b Qz543 Qz564 Qz538 Qze05 Qze06 Qze07 Qz9f8 Qze09 Qz544 Qz328 Qzdeb Qze0f Qz53e.
Import Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qz161 Qz52c.
Import Qze19 Qze1a Qze1d Qze15.
Import Qze1e Qz562.
Import Qze20 Qze3d Qze39 Qze3c Qz66e Qz66d Qz679.
Import Qze44 Qze48 Qz5c5 Qze1f.
Import Qz98d Qzdea Qze49.
Import Qze4c.
Import Qze50 Qze4d.


Import Qzd78 Qz15b9 Qz25f3 Qz1327 Qz67b Qz1326 Qzd6c Qz1ac6 Qz1ac5.


Lemma instance_same_frame {F}(s t:state 64 F)hp r:state_frame t=state_frame s ->reusable_instance_ready s hp r ->reusable_instance_ready t hp r.
Proof.
intros Frame(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _)Width eq_refl
(f_equal (@memaddrs 64 F) Frame)(f_equal (@be 64 F) Frame)).
intros b n a _ _;exact(f_equal(fun z=>memory z a) Frame).
Qed.

(* warm_address with a reusable warm table: every word of a packet below the heap pointer and outside the warm table's
   segments is kept (the registered setter frame applied at the concrete warm_address body). *)
Theorem warm_address_keeps_segment {F}(s t:state 64 F) child hp r key ret base bytes:
let a:=table_arrays_at r in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->leaf_table_slot s child 168(table_address r) ->
has_word s(strlit "addr")key ->reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
table_outside_segment base bytes(table_address r)(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(Qz9fd.table_stride r) ->
forall cell,contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a M Ev(D & Slot) K Ready Hp Lim Run LowBase Len Top Apart cell Own.
change(evaluate(Seq warm_mark (panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s child 168 _ Ev D Slot)in Read.
cbn[eval]in Read;unfold has_word in K;rewrite K in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in * end.
change(memory(state_frame t)cell=memory s cell);rewrite EndFrame,Inner;change(memory fin cell=memory setter_entry cell).
assert(Ready':reusable_instance_ready setter_entry hp r)by exact(instance_same_frame s setter_entry hp r eq_refl Ready).
assert(Hp':heap_ptr_at setter_entry hp)by exact Hp.
assert(M':mapped setter_entry)by exact M.
refine(reusable_set_packet setter_entry fin hp r key(n2w 1)rv Ready' Hp' Lim M' eq_refl eq_refl eq_refl SetCall base bytes cell LowBase _ Top Apart Own).
destruct(segment_packet base bytes cell hp LowBase Len Top Own)as(out & P1 & P2 & P3);exists out;auto.
Qed.

(* A1: the deletion table's heap-resident nodes array, owned apart from the warm table and below the heap pointer,
   is kept by warm_address. *)



(* Growth update for the owned interval: the deletion table's fresh nodes block from a growth crossing lies at or above
   the heap pointer of the crossing's start state, so every segment owned below that pointer stays outside it, and the
   new interval ends at or below the new heap pointer. *)
End Qz25f4.

Module Qz25f5.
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
Import Qz20fd Qz25d4 Qz223f Qz1f41 Qz2157 Qzd62 Qzdb Qz3 Qz1 Qzd91 Qze5 Qzd8a Qzf42 Qz17 Qz2e4 Qzefa Qz1a70 Qz5 Qz67b Qz9fd Qz25f4.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Lemma setup_storage (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
setup_data s bs pl rows n bo arr tx log buf address msg fence first lo t ->
(forall ws,88<=w2n ws ->w2n ws+40<=w2n bs ->setter_band s t ws bs) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros (ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows) (R & C) Band.
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj (C ws item kb Cache)(conj Gap (R items Rows))))))).
destruct(cache_slot_below_block s ws bs item (proj1 Cache) Placed)as(Low & Top).
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
intros q Bound;apply(Band ws Low Top q);lia.
Qed.

Lemma setup_warm_band {F}(y z:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first addr v ws:
mapped y ->active_child y ev ->frame_record ev ->
root_driver_memory y bs pl rows n bo arr tx log builder msg fence first ev ->
has_word y(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,y)=(Some(panSem.Return v),z) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->setter_band y z ws bs.
Proof.
intros Mx Act Fr (a & b & RM & (fl & Rows) & Links) Key Run Low End.
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).

pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_ & Slot) & _).
change(gas_cell y msg 152=Word(table_address peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(reusable_address_unique y hp hp a peer (proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
assert(Away:apart_from (fun c len=>c=(n2w 88:word 64) /\len=w2n bs+80-88)a).
{ intros c len d n0 (-> & ->) Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
left;left;right;right;right;right;right;split;reflexivity. }
intros q L U.
refine(warm_address_keeps_segment y z ev hp a addr v (n2w 88)(w2n bs+80-88) Mx Act
(conj (scalar_frame_access y ev 168 Mx Fr ltac:(lia) eq_refl) S168) Key(proj1 Row)Hp Lim Run
ltac:(now change(w2n(n2w 88:word 64))with 88)
ltac:(lia) ltac:(change(w2n(n2w 88:word 64))with 88;lia)
(proj1(apart_as_segments _ _)Away _ _ (conj eq_refl eq_refl)) q _).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz25f5.

Module Qz25f6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import panLang.
Import asm.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import Parameters SourceSemantics.
Import SourceSemantics Parameters.
Import Qz1cb6 Qz1ef1 Qz21c5 Qz20fd Qz225a Qz2375 Qz2322 Qz232f Qz25f2 Qz21c6 Qz1ef3 Qz25ee Qz223f Qz2240 Qz224f Qz25f5 Qz1918 Qzd62 Qz1ca3 Qz3 Qz2f5 Qz1 Qz1caf Qz1569 Qz2df Qz13ce Qzf95 Qz436 Qz1bf Qze5 Qz248 Qz473 Qz113c Qz22 Qz1bb9 Qzd57 Qz45b Qz1bed Qz1ca8 Qz1f2a Qzf42 Qz11da Qz17 Qzdfe Qz11d3 Qz1c0b Qz2ff Qz60f Qz10 Qz1911 Qzef9 Qz31f Qz7e Qz9ff Qz50 Qz51 Qz13e8 Qz255 Qz1919 Qz1a3 Qz5 Qz1d Qzc Qz9ec Qz1a2 Qz5f Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanRefundStorage.
Lemma scan_refund_storage start (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->refund_path s t ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Path (ws & item & L & Work & PW & Placed & Loc & Prefix & Gap & Rows).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix Placed).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(refund_below_scratch s t Path);lia.
- exact(refund_cache s t ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Path Prefix).
- exact(refund_rows s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End ScanRefundStorage.

Section ScanSetupWriterStorage.
Section Writers.
Context (start:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Layout:=(fun x:S=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma scan_expand_storage (x t:S) ev rec addr site args p ls rt r:
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec addr ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_driver_memory x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev ->
cellP x ev rec addr(memory x addr) ->Layout x ->Layout t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Cell LayoutX.
assert(Seed:setup_live x bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x).
{ split;[split;[intros owns T;exists owns;auto|exact Cell]|split;auto]. }
destruct(setup_expand start x t x ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r
Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Seed)as(_ & _ & Data).
apply(scan_setup_storage start x t bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
pose proof(proj1 Cell)as Sx.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
pose proof LayoutX as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _) & _).
intros ws _ _ q _ Bound;apply Low;change(w2n hp<=scratchStart)in Max;lia.
Qed.

Lemma scan_warm_storage (x z:S) ev rec a args p ls rt r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
placed_frame_buffer x ev ->guest_arenas x ->cellP x ev rec a(memory x a) ->
Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
setup_key (set_locals ls(dec_clock x)) ev ->Layout x ->Layout z.
Proof.
intros M Fr Gap Clear Before After Root Bf Ga Cell Enter Body Fl Key LayoutX.
assert(Seed:setup_context x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(setup_warm_call x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt r
M Fr Gap Clear Before After Seed Enter Body Fl Key)as((_ & Data & _) & _).
apply(scan_setup_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
destruct Key as(addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body). }
intros ws Low Top.
exact(setup_warm_band en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws
M (proj1(proj1(proj1 Cell))) Fr (root_driver_memory_frame x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root) Arg Body Low Top).
Qed.
End Writers.
End ScanSetupWriterStorage.

Section ScanRecordStorage.
Lemma scan_record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\
(scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
split;[exact(record_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run Key)|].
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(scan_setup_lookup_storage address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After (executing_stack_data x en ev rec eq_refl St) RM C Idx Order Addr Mode Run
(scan_storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End ScanRecordStorage.

Section ScanFundsRecordStorage.
Lemma scan_funds_record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\
(scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key.
split;[exact(proj1(funds_record_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run Key))|].
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(scan_setup_lookup_storage address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After (executing_stack_data x en ev rec eq_refl St) RM C Idx Order Addr Mode Run
(scan_storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End ScanFundsRecordStorage.

Section ScanLaunchStorage.
Lemma scan_launch_storage_dispatch (start s u:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let Q:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
(forall h t r,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
finish_or_error r ->(forall v,r=Some(panSem.Return v) ->state_frame u=state_frame t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t)) ->
Q u.
Proof.
intros Q M Before After K Fetch Call Step.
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
exact(scan_storage_layout_frame start t (set_locals (locals s) z) bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin (proj1(Step h t _ At En Hr I (fun _ _=>Fin)))).
- assert(Body:exists h t,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_exception _ s _ z op exn C Cen Hop DL Run)|exact(call_handler_exception4 _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(mapped_preserved _ (dispatch_entry s(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(scan_storage_layout_frame start t entry bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin Layout)
as(ws & item & items & Work & PW & Placed & Loc & Cache & Sep & Rows).
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(scan_storage_layout_frame start last u bs pl rows n bo arr tx log buf address msg fence first lo kb Before After End).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Sep _)))))).
+ apply(cache_placed_slab entry last ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Words;change(w2n heap_limit)with scratchStart in Max;lia.
+ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first entry last _ _ D B _ Cache).
* intros key J0;apply Keys;apply in_or_app;now left.
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Exec).
* intros q Bound;apply Words;lia.
+ apply(rows_dispatch_words bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo items Before After entry last (function_body guestFn_frame_exception) _ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ ((function_body guestFn_frame_exception),entry)(proj1 Mz) _ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros q Bound;apply Words;lia.
Qed.
End ScanLaunchStorage.
End Qz25f6.

Module Qz25f7.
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
Import list.
Import extra.
Import Parameters.
Import Qz72 Qz1cb6 Qz5dc Qz433 Qz2f5 Qz2f4 Qz1d25 Qz160d Qz431 Qz17 Qz31f Qz7e Qz40a Qz160c Qz890 Qz5 Qz1d Qz434 Qz1244 Qz5f.
Open Scope N_scope.
Local Example header_kept:keeps_key header_key(sallow header_key)after_key_startup=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Theorem evm_header_before_world {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->allocates_ws p=true ->
exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\allocated_through(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_header_global s t M A Run)as(key & hp & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;split.
- rewrite(proj2(reached_keeps_key _ _ (stat_closed_g header_key 96 (or_intror(or_intror(or_introl eq_refl)))) _ _ _ _ Ct header_kept At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+96)Ct _ allocates_ws (proj2 ws_key_marks) Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma world_header_spine {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site allocates_ws key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->allocates_ws p=true ->reached(key_spine xs)e p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\allocated_through(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(ws_key_action_before evm_start after_key_startup e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
exact(evm_header_before_world e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(ws_key_action_before a(key_spine rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
exact(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem world_allocation_header {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->allocates_ws p=true ->reached Qz1d.entry_call start p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\allocated_through(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(ws_key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
exact(world_header_spine key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest).
Qed.
End Qz25f7.

Module Qz25f8.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1cb6 Qz4 Qz5dc Qz3 Qz2f5 Qz1cf6 Qz2f4 Qz436 Qz31a Qz316 Qz43b Qz1cf8 Qz17 Qz5dd Qz78e Qz5d6 Qz1b Qz19d Qz31f Qz7e Qz40a Qz435 Qz5 Qz434 Qz1244 Qz9bf Qz162.
Open Scope N_scope.
Import panLang.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.

Import alignment.
Local Definition before_ripe:=fst(split_sequence 6 after_sponge_startup).
Local Definition from_ripe:=snd(split_sequence 6 after_sponge_startup).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=
match p with Seq (panLang.Call _ f _) _=>bool_decide(f=strlit "ripemd160_init")|_=>false end.

Local Example late_checks:
forallb(excluded_entry allocates_ws fork_startup)(functions guestAst)=true /\
init_spine allocates_ws fork_startup 6 after_sponge_startup=true /\
init_spine allocates_ws fork_startup 2 from_ripe=true /\
forallb(excluded_entry ripe_mark writer_family)(functions guestAst)=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)late_sizes=true /\
excludes_site mem_init_mark after_memory_init after_blake=true /\
check_marks [] after_blake=true /\writes_other_heap after_blake=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 main_body)) &&
(snd gc<=?w2n sponge_frontier))late_sizes=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem late_at_world {F}(s u:state 64 F) p:
mapped s ->base_addr s=n2w sourceBase ->
(forall key span,In(key,span)late_sizes ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->
allocates_ws p=true ->reached main_body s p u ->
exists hp,heap_ptr_at u hp /\late_rooms u (w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed & First & Next & Ripe & Keeps & NoInit & Marks & Pure & Old).
change(reached(function_body guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(ws_key_action_before first_initializer _ s u p (proj1 M) eq_refl Mark Path)as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(ws_key_action_before sha_start _ a u p (proj1 Ma) eq_refl Mark T1)as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
destruct(ws_key_action_before sponge_start _ b u p (proj1 Mb) eq_refl Mark T2)as(c & Sponge & T3).
pose proof(post_sponge_cursor s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(mapped_preserved _ _ _ _ Sponge Mb))as Cc.
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d & Before & T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(split_sequence_tail 6 after_sponge_startup c d Before)as ToD.
pose proof(path_code _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem & Early & Mk & Wr).
assert(Heap:allocated_through(w2n sponge_frontier)(globals d)).
{ refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
destruct Heap as(hd & Ptr & Low & High).
assert(Members:forall key span,In(key,span)late_sizes ->In(key,span)statT).
{ unfold late_sizes,statT;cbn[In];tauto. }
assert(Initial:late_rooms d (w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K & Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 main_body),s)=(None,d))by
exact(join_none _ _ _ _ _ Mem (join_none _ _ _ _ _ Sha (join_none _ _ _ _ _ Sponge Before))).
rewrite(run_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) (fst(split_sequence 9 main_body),s) (proj1 M) K _ _ Run)in G;cbn[snd]in G;rewrite (Zero _ _ I)in G.
injection G as <-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e & Both & Tail).
change(evaluate(Seq ripe_start(Seq blake_start panLang.Skip),d)=(None,e))in Both.
destruct(seq_done _ _ _ _ Both)as(mid & R & Rest).
destruct(seq_done _ _ _ _ Rest)as(last & B & Stop).
rewrite evaluate_eqn in Stop;injection Stop as <-.
destruct(late_init_install d mid last hd CodeD Ptr High Initial R B)as(he & Pe & (_ & Max) & Rooms).
pose proof(path_code from_ripe d CodeD _ _ (split_sequence_tail 2 from_ripe d last Both))as Ce.
assert(End:allocated_through(w2n he)(globals u)).
{ refine(runtime_heap_floor after_blake last (w2n he) Ce _ allocates_ws
(proj2 ws_key_marks) Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp & Q & Le & _);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) after_blake last p u Ce
(proj1(forallb_forall _ _)Keeps(key,span)I) Tail))in G.
exact(N.le_trans _ _ _ (Rooms key span v I G) Le).
Qed.
End Qz25f8.

Module Qz25f9.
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
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qz1cb6 Qz25f7 Qz25f8 Qz3 Qz2f5 Qz169c Qz1cf6 Qz437 Qz22 Qz1d25 Qz99a Qz431 Qz5eb Qz1698 Qz7 Qz400 Qz1cf8 Qz43a Qz17 Qz2ff Qz19d Qz12f8 Qz7e Qz9b3 Qz5f2 Qz46c Qz5 Qz1d Qz1244 Qz9b4 Qz162 Qz1a2 Qz8c Qz12f7.
Open Scope N_scope.
Local Opaque evaluate.
Theorem initialized_world_late input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) (allocate_global_bytes(strlit "ws")40) u ->
exists hp,heap_ptr_at u hp /\late_rooms u (w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in *.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(declaration_base _ _ _ D).

destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)late_sizes ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold late_sizes in I;unfold statT;cbn[List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(declared_literal_sound key (n2w 0)guestAst _ _ false
(fun Bad=>False_rect _(Bool.diff_false_true Bad)) D (proj1(proj1(andb_true_iff _ _ )Check))). }
destruct(late_at_world entry u (allocate_global_bytes(strlit "ws")40) M Base Zero eq_refl Tail)as(q & Hq & Room).

exists q;auto.
Qed.

Example workspace_world_checks:
digit_observer_checked allocates_ws=true /\
keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))(function_body guestFn_state_init)=true /\
root_keeps(function_body guestFn_state_init)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem world_workspace_order input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start initialized_attempt_tail st ->
exists ws digits hdr,FLOOKUP(globals st)(strlit "ws")=Some(ValWord ws) /\
FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n ws /\
FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n ws /\
late_rooms st (w2n ws).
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
assert(At:reached Qz1d.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(returned_discard_has_clock _ _ _ _ Returned). }
destruct(state_init_witness_cache_at_frontier (set_locals ls(dec_clock pre)) last v
(path_mapped _ _ _ _ M At) (installed_initializer_arenas input ctxt s0 k D _ At) Run)
as(hp & ws & bs & item & Ptr & Bound & Low & Named & Older & Incoming & Own).

assert(Alloc:reached Qz1d.entry_call start (allocate_global_bytes(strlit "ws")40)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[exact At|apply seq_left_run]. }

destruct workspace_world_checks as(Check & Digit & Stat).
destruct(reached_digit_workspace start _ allocates_ws (allocate_global_bytes(strlit "ws")40) M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) Check eq_refl Alloc)as(dg & _ & GD & base & H & DigitBound & _).
destruct(world_allocation_header start _ (allocate_global_bytes(strlit "ws")40) M (declaration_base _ _ _ D) eq_refl Alloc)
as(hdr & GH & base2 & H2 & Bound2 & _).
destruct(initialized_world_late input ctxt s0 k _ D Alloc)as(base3 & H3 & Rooms).
unfold heap_ptr_at in Incoming,H3;rewrite Incoming in H,H2,H3;injection H as <-;injection H2 as <-;injection H3 as <-.
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
assert(Keep:forall key span,List.In(key,span)statT ->
FLOOKUP(globals last)key=FLOOKUP(globals(set_locals ls(dec_clock pre)))key).
{ intros key span Member.
unfold root_keeps in Stat;rewrite forallb_forall in Stat.
exact(run_keeps_key _ _ (stat_closed_g _ _ Member) (function_body guestFn_state_init,set_locals ls(dec_clock pre)) Code (Stat _ Member) _ _ Run). }
exists ws,dg,hdr;change(globals(set_locals(locals pre)last))with(globals last).
refine(conj(proj1 Own)(conj _(conj DigitBound(conj _(conj Bound2 _))))).
- rewrite(run_keeps_key _ _ ws_closed(function_body guestFn_state_init,set_locals ls(dec_clock pre)) Code Digit _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- intros key span value I G;apply(Rooms key span value I).
rewrite <-Keep with (span:=span);[exact G|unfold statT;cbn[List.In]in I|-*;tauto].
Qed.
End Qz25f9.

Module Qz25fa.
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
Import Qz1cb6 Qz25f9 Qz1cff Qz1d0f Qz1d0a Qz1b77 Qz3 Qz1d02 Qz2f5 Qz169c Qz1cf6 Qz436 Qze5 Qz2b8 Qz46b Qzd8a Qz1d25 Qz169a Qz1cfb Qz99b Qz1698 Qz1d09 Qz1d08 Qz1d24 Qz1d10 Qz1d12 Qz1d1c Qz1d1d Qz1d27 Qz1cf5 Qz1cf1 Qz13a5 Qz1b6f Qz16af Qz1242 Qz1d03 Qz1cec Qz19d Qz31f Qz7e Qz1d13 Qz1d16 Qz16be Qz16bf Qz1a3 Qz5 Qz1cfc Qz1d Qz1244 Qz162 Qz2b7 Qz169f.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma remaining_cases name: List.In name after_bls ->
name=kzg_root \/ List.In name bn_roots \/ name=p256_root \/ name=recovery_root \/ name=pR \/ name=mR.
Proof.
unfold after_bls,kzg_root,bn_roots,p256_root,recovery_root,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.

(* This proof uses only the opcode's initialized prefix. The protected
   word may belong to any of the live tables, including their arrays. *)
Theorem world_interval_word input ctxt s0 k f s head child bs hp a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body f) s ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached (function_body f) s (function_body guestFn_frame_start) head ->
active_child head child -> frame_record child ->
w2n sponge_frontier<=w2n bs ->FLOOKUP(globals head)(strlit "ws")=Some(ValWord bs) ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->precompile_word_at head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Name Ptr High Above Bound.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0084.Qz1cfb.quiet_after_init as(Closed & Init & Static & Delegate & K).
assert(Bad:before_cut tail_marker ProofBatch0084.Qz1cfb.gas_pop ProofBatch0084.Qz1cfb.before_gas (function_body f)=false)
by(destruct Kind as[->| ->];assumption).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & Q & InitAt & Path).
pose proof(reached_selected tail_marker _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(world_workspace_order input ctxt s0 k st D InitAt)as(base & ws & hdr & Bs & Dig & Fit & Header & Limit & Rooms).
pose proof(path_code _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ _ _ _ Cs
(proj2 ws_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as <-.
assert(HeadRooms:late_rooms head (w2n a)).
{ refine(late_rooms_reached _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(portable_interval_word head hp a (path_code _ _ C _ _ Root)
(ex_intro _ hp (conj Ptr (conj (N.le_refl _) High))) _).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:active_child entry child)by(unfold active_child;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:late_rooms handler (w2n a))by(unfold late_rooms;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached Qz1d.entry_call start p entry).
{ eapply reached_trans;[exact Site|];eapply reached_trans;[exact Reach|].
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit
(call_child site u _ args _ ls rt Here Dispatch)) At). }
assert(Mark:portable_precompile_call p=true).
{ destruct p;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(installed_precompile_caller_workspaces input ctxt s0 k p entry D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qz13a5.bodyof(strlit "pre_sha256")=function_body guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_sha_older entry actual als art child _ (w2n hp) M Gsha Enter A Fr Below ltac:(lia) _ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached Qz1d.entry_call start (function_body guestFn_frame_start) head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(reached_ripe_workspace input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(late_rooms_rmd head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:rmd_globals entry h x pad)by(unfold rmd_globals;rewrite G;exact RG).
assert(B:Qz13a5.bodyof(strlit "pre_ripemd160")=function_body guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_rmd_older entry actual als art child _ (w2n hp) h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:table_writes_separate (Qz13a5.bodyof b2R) handler a).
{ refine(blake_separated entry actual als art child a Code Enter A Fr Below ltac:(lia) HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval). }
destruct(after_hash_cases name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n sponge_frontier<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cs (proj2(proj2(proj2 ws_order_checks))) ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,
reached (Qz13a5.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail') z ->
exists ptr,heap_ptr_at z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(kzg_older_checked kzg_contract kzg_in entry actual als art child a (proj1 kzg_check) kzg_fall M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(bn_addmul_apart entry name actual als art child a InBn (proj1 M) Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval).
- exact(p256_older entry actual als art child a ws M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- destruct(initialized_precompile_heap_and_sponge input ctxt s0 k p entry D Caller Mark)as(_ & Layout).
exact(recovery_older entry actual als art child a ws Layout FrontA M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- refine(pairing_older entry actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(initialized_bn_workspaces input ctxt s0 k p entry D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root p entry)
(call_child p entry _ actual _ als art Called Enter)) VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ MemberH) _ _ _ _ Cs (K _ MemberH) ToHead));exact Header. }
refine(modexp_older entry actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros key span v [Eq|[]] V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold apart_span;lia. }
assert(Full:table_writes_separate (Qz13a5.bodyof name) handler a).
{ refine(closed_above entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval).
Qed.
End Qz25fa.

Module Qz25fb.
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
Import Qz1cb6 Qz239c Qz25fa Qzdb Qz3 Qz2f5 Qz436 Qz46 Qz473 Qz22 Qz2f0 Qz17 Qz2ff Qz1cec Qz19d Qz7e Qz843 Qz1a3 Qz5 Qz1d Qz96d Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma world_startup input ctxt s0 k op h en t ev rec tail root stack ws hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) (function_body(opcode_decl op)) h ->
(op=244 \/op=250) ->
reached (function_body(opcode_decl op)) h begin_generic en ->
child_entry en t ev rec tail root stack ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->w2n sponge_frontier<=w2n ws ->
heap_ptr_at en hp ->w2n hp<=scratchStart ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros D Site Op Path (entry & last & child & cr & cm & out & At & Run & Back & Active & Cur &
Fr & Lo & Gap & _ & _ & Ptr & Q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Low)
World Front Heap Hi a Above Below.
rewrite(f_equal fst Back:memory t=memory last),<-(Low a ltac:(lia)).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ _ (strlit "evm_empty") D Root (or_introl eq_refl))as Empty.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).

assert(Hp:heap_ptr_at entry hp)by(unfold heap_ptr_at;rewrite Keys;[exact Heap|left;reflexivity]).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) begin_generic en _ _
(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Site Path)) eq_refl At));exact World. }
pose proof(world_interval_word input ctxt s0 k (opcode_decl op) h entry child ws hp a
D Site Kind Reach Active Fr Front Name Hp Hi Above Below)as Keep.
assert(Link:load_table(memory entry)child 112=cm).
{ unfold load_table;unfold gas_cell in Ptr;rewrite Ptr;reflexivity. }
refine(quiet_start_word_at entry last child cr out a (path_mapped _ _ _ _ M Root)
Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base & Fit & _);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz25fb.

Module Qz25fc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import extra.
Import Ast.
Import alignment.
Import Qz239c Qz238c Qz21c5 Qz1a44 Qz2245 Qz25ef Qz2100 Qz21b1 Qz2372 Qz2241 Qz2316 Qz2388 Qz21c8 Qz225a Qz232e Qz21c1 Qz2251 Qz2256 Qz236d Qz2255 Qz2374 Qz25f1 Qz238d Qz2430 Qz2322 Qz232f Qz2248 Qz21c6 Qz223e Qz223d Qz25ee Qz25f6 Qz223f Qz2240 Qz224f Qz21c7 Qz23d4 Qz2398 Qz2244 Qz224e Qz25fb Qzd62 Qzdb Qz3 Qz1569 Qzf91 Qzf8d Qz13d6 Qz13ce Qz436 Qz1bf Qze5 Qz2bf Qzdf8 Qz2e3 Qzd8a Qz473 Qz113c Qz22 Qz1c39 Qz1c32 Qz1ba9 Qzd57 Qz2f0 Qz45b Qz1ad0 Qz1bed Qz1c3b Qz45f Qz1f24 Qzf1e Qzf42 Qz191 Qz17 Qz946 Qz2a3 Qz971 Qzdfe Qz944 Qz11d3 Qz2ff Qz1c3f Qz60f Qz1911 Qzf54 Qz31f Qz7e Qz9ff Qz50 Qz51 Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz162 Qzf70 Qz1a2 Qz2077 Qz2075 Qz5f Qz4b Qz64.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanQuietStorage.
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

Lemma scan_quiet_storage start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached Qz1d.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
let Layout:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z)) ->
Tables s ->Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
LayoutS Init Safe Price Layout Lookup Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,setup_plain x z ev ->(Links ev x /\Tables x /\target_cells s x ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x z ev msg Saved(target_plain x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>Layout x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(scan_refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(scan_expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX Lx0). }
2:{ exact(record_trans s x z rec Rx (record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply member_name_in in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(started_prefix(function_body f0))h q y ->
Live ev rec a y ->Qz7e.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(quiet_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+ assert(Key:setup_key (set_locals ls(dec_clock x)) ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\launch_fn opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0).
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ rewrite <-Fn0 in Visit.
refine(remaining_warm_site opcode h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(setup_masked_argument opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init) site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj (fun _=>Cold) _)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga)) Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(scan_warm_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(started_prefix(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\Layout y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(scan_refund_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory u y _) Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(scan_fresh_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(Pass (scan_storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(scan_storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun k _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End ScanQuietStorage.

Section ScanQuietStoragePrefix.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma scan_quiet_storage_prefix input ctxt s0 k sys lower h pre f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\
scan_storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout))as Safe.
pose proof(quiet_priced_sites s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init (proj1 Seed))as Pricing.
refine(scan_quiet_storage s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre f0 r ev rec kb Kind (reached_trans _ _ _ _ _ _ Sys Hit) H Exec Flow
Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
exact(scan_record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap).
Qed.
End Loss.
End ScanQuietStoragePrefix.

Section ScanQuietStorageExit.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma scan_quiet_storage_exit input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall pre en mid,evaluate(started_prefix(function_body f0),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f0)h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->state_frame t=state_frame mid ->Layout mid) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(scan_quiet_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec (ev+n2w 112)%w pre ->Layout pre ->rejection_tail pre t ev ->
Layout t /\driver_stack_placed t).
{ intros pre ((Watch & _) & _) L Tail.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(scan_refund_storage start pre t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Path L)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))Qz1c39.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(checked_call_post op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(scan_storage_layout_frame start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E No)as Depth.
exact(proj1(Reject pre LiveP L (rejection_tail_sound h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:Layout t /\driver_stack_placed t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(checked_throw op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L);exact(Reject t LiveP L(rejection_tail_same t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP L (throw_generic_tail h pre en mid t f0 ev exn Mh Run Data R A (ex_intro _ empty Empty) Ga E F)).
Qed.
End Loss.
End ScanQuietStorageExit.

Section ScanQuietStoragePush.
Theorem scan_quiet_storage_closed op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=244 \/op=250) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n sponge_frontier<=w2n pl ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (_ & Marks & _)
Layout SP (stop & Hstop & Al & Lim).
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(scan_launch_storage_dispatch start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto) Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(scan_quiet_storage_exit s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y (opcode_decl op) r ev rec kb D Root
(reached_trans _ _ _ _ _ _ Site Hit) U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X) Layout (ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)) _).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre (value & Result) ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(lookup_failure_impossible input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(reduce_lookup s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)).
apply(reduce_price s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(quiet_setup_failure s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)
(ex_intro _ aa(ex_intro _ ak L)) h (opcode_decl op) pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Mark) & Msg & High) & _).
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Stack)as St.
assert(Log:log_between en ev rec).
{ unfold log_between,gas_cell;rewrite <-(f_equal fst Data:memory pre=memory en).
exact(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 X))))). }
pose proof(reached_message_site en mid ev rec (proj1 Men) Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:current_chain en ev rec tail).
{ exact(conj (proj1(proj1 St))(conj (proj1(proj2(proj1 St)))
(spill_chain_memory pre en ev rec _ (eq_sym(f_equal fst Data))
(upper_spill s pre ev rec tail root stack Chain N Up)))). }
pose proof(child_entry_at en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(quiet_launch_keys en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w & q & items & _ & PW & _ & _ & Cache & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:heap_ptr_at mid stop).
{ change(heap_ptr_at(state_frame mid)stop);rewrite <-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(child_heap_growth en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
refine(scan_world_storage start pre mid top stop bs pl rows n bo arr tx log buf address msg fence first lo kb
Htop Hz Al (conj Growth Lim) _ _ _ Before After _ LayoutPre).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache) Live)as(-> & ->).
destruct Live as(_ & _ & _ & _ & _ & World & _).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(world_startup input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia) He HighTop a0 Above Below).
Qed.
End ScanQuietStoragePush.
End Qz25fc.

Module Qz25fd.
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
Import Qz1cb5 Qz226f Qz22b1 Qz25d9 Qz25d4 Qz3 Qz1 Qz436 Qz1ebf Qz1192 Qz17 Qz60f Qz7e Qz12f9 Qz115a Qzd6c Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem transfer_read_band input ctxt s0 k lower sys s t bs pl rows n bo arr tx log builder msg fence first ws key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
read_indexes s bs tx ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->setter_band s t ws bs.
Proof.
intros D start main Map Sys Path U P RM Reads Low End Work [Sep|Held] Addr Body Time;
assert(SB:w2n sponge_frontier<=w2n bs)by(pose proof(proj1 Work);lia).
- pose proof Reads as Idx.
assert(Mode:lookup_key s bs tx key).
{ destruct Sep as[L|H];[exact(Qz226f.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key RM Idx L)|now left]. }
destruct(key_facts_of_lookup s bs tx key Idx Mode)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Body Time Work SB key Kp Kb Addr Low End RM).
- destruct(created_key_reads s bs tx msg fence first key Held Reads)as(Tk & Bk).
exact(resident_getter_band input ctxt s0 k lower sys s t ws bs pl rows n bo arr tx log builder msg fence first key ret
D Map Sys Path U P Low End RM Work SB Tk Bk Addr Body Time).
Qed.
End Qz25fd.

Module Qz25fe.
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
Import Qz1cb5 Qzd6b Qz464 Qz1d6c Qz1eee Qz2565 Qz2233 Qz2437 Qz24bb Qz242d Qz1a59 Qz25d4 Qz1f41 Qz25fd Qz109f Qz9b7 Qzd62 Qz3 Qz1 Qz436 Qz46 Qz22 Qzd57 Qz1192 Qzea5 Qz186f Qz17 Qz946 Qzdfe Qz13a3 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz12f9 Qz50 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz100d Qz1d Qz162 Qz1cb2 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_read_band input ctxt initial k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\setter_band s t ws bs.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Low End RM.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose (O:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ (b=ws /\len=40)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;split;reflexivity).
pose proof(band_owns s ws bs pl rows n bo arr tx log builder msg fence first Low End RM)as Tables.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz22.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qz1a3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(Qz186f.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
rewrite Bs in B;injection B as <-.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia) Hq Aq ltac:(lia) Sponge Nb Prior Read)
as(other & Hother & _ & _ & _ & _ & _ & _ & BK).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(cache_tri_optional_account_tables ws (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as(Post & _ & Keep).
split;[exact Post|].
intros q L H;apply Keep;split;[exact L|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_getter_band ws input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>destruct_layout_step o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->setter_band x z ws bs.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Low End Work.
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
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exact(transfer_read_band input ctxt s0 k lower sys y z bs pl rows n bo arr tx log builder msg fence first ws key v
D M0 Sys Path U P (proj1 I) (proj2(proj2 I)) Low End Work
(readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y _ _ _ _ _ eq_refl) Key)
A Run Bound).
Qed.

Theorem alive_band ws input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun x:S=>destruct_layout_step o x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->setter_band en z ws bs.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Low End Work Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_return_time _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
pose proof(proj2(optional_read_band input ctxt s0 k sys x y _ lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia) Work Sponge target Kp Kb eq_refl Low End (proj1 I)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
intros q Lq Hq;refine(eq_trans (f_equal (fun mem=>mem q) (f_equal fst Data:memory last=memory u)) _).
exact(Keep q Lq Hq).
Qed.

Theorem destruct_alive_band ws input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>destruct_layout_step o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz7e.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->setter_band x z ws bs.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Low End Work.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(alive_band ws input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Layout
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) Low End Work Run).
Qed.
End Qz25fe.

Module Qz25ff.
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
Import Qz1f46 Qz1cb6 Qz25f9 Qz1cff Qz1d0f Qz1b77 Qz3 Qz1d02 Qz2f5 Qz169c Qz1247 Qz1cf6 Qz436 Qze5 Qz2b8 Qz46b Qzd8a Qz1d25 Qz39b Qz1d28 Qz169a Qz1cfb Qz99b Qz1698 Qz45b Qz1d09 Qz1d08 Qz1d24 Qz1d12 Qz1d1d Qz1ced Qz1cf5 Qz1cf1 Qz13a5 Qz1b6f Qz1b6e Qz4b3 Qz1699 Qz2ee Qz1242 Qz1d03 Qz19d Qz31f Qz1db0 Qz7e Qz1d16 Qz16be Qz16bf Qz1a3 Qz5 Qz1cfc Qz1d Qz1244 Qz162 Qz2b7 Qz169f.
Open Scope N_scope.
Local Opaque evaluate.
(* A paid prologue may have moved ether before calling the precompile.
   Take the allocation frontier at the dispatch itself. *)
Theorem world_dispatch_word input ctxt s0 k s head child bs hp a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue s ->
reached prologue s precompile_dispatch head ->
active_child head child -> frame_record child ->
w2n sponge_frontier<=w2n bs ->FLOOKUP(globals head)(strlit "ws")=Some(ValWord bs) ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->
evaluate(precompile_dispatch,head)=(r,t) ->finish_or_error r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Name Ptr High Above Bound Run Flow.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0084.Qz1cfb.quiet_after_init as(_ & _ & _ & _ & K).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Init).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Qz1f46.prologue_requires_initialization Site)as(q & st & Q & InitAt & Path).
pose proof(reached_selected tail_marker _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(world_workspace_order input ctxt s0 k st D InitAt)as(base & ws & hdr & Bs & Dig & Fit & Header & Limit & Rooms).
pose proof(path_code _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ _ _ _ Cs
(proj2 ws_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as <-.
assert(HeadRooms:late_rooms head (w2n a)).
{ refine(late_rooms_reached _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(path_code _ _ C _ _ Root)as Code.
refine(dispatch_keeps_assertion head t r (word_points_to a(memory head a)) Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(portable_call_origin head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qz1247.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qz1247.bodyof name=Qz13a5.bodyof name)by(unfold Qz1247.bodyof,Qz13a5.bodyof;reflexivity).
rewrite Alias in Enter |- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,
reached (Qz13a5.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail) z ->
exists hp',heap_ptr_at z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(reached_precompile_heap_fits handler z name (w2n hp) y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:late_rooms handler (w2n a))by exact HeadRooms.
assert(Caller:reached Qz1d.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:portable_precompile_call p=true).
{ destruct p;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(installed_precompile_caller_workspaces input ctxt s0 k p head D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qz13a5.bodyof(strlit "pre_sha256")=function_body guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_sha_older head actual als art child _ (w2n hp) M Gsha Enter A Fr Below ltac:(lia) _ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached Qz1d.entry_call start (precompile_dispatch) head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(reached_ripe_workspace input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(late_rooms_rmd head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:rmd_globals head h x pad)by exact RG.
assert(B:Qz13a5.bodyof(strlit "pre_ripemd160")=function_body guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_rmd_older head actual als art child _ (w2n hp) h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:table_writes_separate (Qz13a5.bodyof b2R) handler a).
{ refine(blake_separated head actual als art child a Code Enter A Fr Below ltac:(lia) HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval). }
destruct(after_hash_cases name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n sponge_frontier<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cs (proj2(proj2(proj2 ws_order_checks))) ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,
reached (Qz13a5.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail') z ->
exists ptr,heap_ptr_at z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0085.Qz1d28.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(kzg_older_checked kzg_contract kzg_in head actual als art child a (proj1 kzg_check) kzg_fall M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(bn_addmul_apart head name actual als art child a InBn (proj1 M) Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
- exact(p256_older head actual als art child a ws M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- destruct(initialized_precompile_heap_and_sponge input ctxt s0 k p head D Caller Mark)as(_ & Layout).
exact(recovery_older head actual als art child a ws Layout FrontA M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- refine(pairing_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(initialized_bn_workspaces input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root p head)
(call_child p head _ actual _ als art Called Enter)) VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ MemberH) _ _ _ _ Cs (K _ MemberH) ToHead));exact Header. }
refine(modexp_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros key span v [Eq|[]] V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold apart_span;lia. }
assert(Full:table_writes_separate (Qz13a5.bodyof name) handler a).
{ refine(closed_above head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz13a5.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
Qed.
End Qz25ff.
