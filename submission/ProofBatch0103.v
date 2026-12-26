From Candidate Require Import ProofBatch0084 ProofBatch0098 ProofBatch0102 ProofBatch0053 ProofBatch0023 ProofBatch0063 ProofBatch0064 ProofBatch0033 ProofBatch0007 ProofBatch0054 ProofBatch0001 ProofBatch0000 ProofBatch0036 ProofBatch0012 ProofBatch0024 ProofBatch0003 ProofBatch0035 ProofBatch0013 ProofBatch0062 ProofBatch0094 ProofBatch0066 ProofBatch0002 ProofBatch0034 ProofBatch0045 ProofBatch0081 ProofBatch0082 ProofBatch0083 ProofBatch0022 ProofBatch0026 ProofBatch0021 ProofBatch0056 ProofBatch0011 ProofBatch0006 ProofBatch0046 ProofBatch0074 ProofBatch0061 ProofBatch0039 ProofBatch0040 ProofBatch0044 ProofBatch0088 ProofBatch0058 ProofBatch0076 ProofBatch0055 ProofBatch0095 ProofBatch0096 ProofBatch0079 ProofBatch0087 ProofBatch0073 ProofBatch0101 ProofBatch0099 ProofBatch0072 ProofBatch0086 ProofBatch0089 ProofBatch0069 ProofBatch0052 ProofBatch0077 ProofBatch0092 ProofBatch0093 ProofBatch0019 ProofBatch0068 ProofBatch0080 ProofBatch0010 ProofBatch0028 ProofBatch0037 ProofBatch0049 ProofBatch0097 ProofBatch0018 ProofBatch0057 ProofBatch0091 ProofBatch0075 ProofBatch0032 ProofBatch0043 ProofBatch0085 ProofBatch0051 ProofBatch0014 ProofBatch0004 ProofBatch0100 ProofBatch0071 ProofBatch0047 ProofBatch0038 ProofBatch0065 ProofBatch0020 ProofBatch0029 ProofBatch0060 ProofBatch0041 ProofBatch0025 ProofBatch0005 ProofBatch0078 ProofBatch0067 ProofBatch0070 ProofBatch0059 ProofBatch0048 ProofBatch0009 ProofBatch0042 ProofBatch0050 ProofBatch0008 ProofBatch0027 ProofBatch0030 ProofBatch0031.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module Qz2600.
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
Import Qz1cb6 Qz239f Qz23e8 Qz23e2 Qz25d4 Qz25ff Qzd62 Qz2f5 Qz1247 Qz12c7 Qz436 Qze5 Qzd8a Qz22 Qz17 Qz4b3 Qz2ee Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Lemma paid_dispatch_band input ctxt s0 k (p:S) child ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue p ->active_child p child ->frame_record child ->
sourceBase<=w2n bs ->w2n sponge_frontier<=w2n ws ->
FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p (fun x=>Ready x /\setter_band pre x ws bs) site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low Front Name site args Here x b ls rt r y At (Init & Band) Enter Run Flow.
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

split.
- exact(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x precompile_dispatch ls rt r y At Init Enter Run Flow).
- assert(World:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) prologue p precompile_dispatch en Cp eq_refl Visit));exact Name. }
intros a Above Below.
exact(eq_trans(world_dispatch_word input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front World Ptr Lim
Above ltac:(lia) Run Flow)(Band a Above Below)).
Qed.
End Prologue.
End Qz2600.

Module Qz2601.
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
Import Qz239f Qz21e7 Qz23e3 Qz23e2 Qz25d4 Qzd62 Qz3 Qz13ae Qz46 Qze5 Qzd8a Qz17 Qz7e Qz5 Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Lemma paid_emit_band input ctxt s0 k (x y:S) child floor rv ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
Ready x ->setter_band pre x ws bs ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y /\setter_band pre y ws bs.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Prior Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).

split;[exact(paid_emit_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k x y child floor rv D M Reach Fr Ev Lo Fresh Init Run)|].
intros a Above Below.
rewrite <-(Prior a Above Below).
assert(Low:w2n a+8<=w2n hp)by lia.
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
Qed.
End Prologue.
End Qz2601.

Module Qz2602.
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
Import Qz239f Qz2601 Qz23e2 Qz23e5 Qz25d4 Qzd62 Qzdff Qz3 Qz2f5 Qz1247 Qz12c7 Qz13ae Qze5 Qz13af Qzd8a Qz22 Qz45b Qz17 Qz2ff Qz945 Qz1b33 Qz467 Qz2ee Qz1b8e Qz19d Qz31f Qz7e Qz461 Qz51 Qz1c44 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Variable ws:word 64.
Local Abbreviation Both:=(fun x:S=>Ready x /\setter_band pre x ws bs).
Lemma paid_band_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B (Init & Old);split.
- exact(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- intros a L U;rewrite(f_equal fst E:memory y=memory x);exact(Old a L U).
Qed.

Lemma paid_prologue_band input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Both t) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof prologue_effect_shared as Check.
refine(checked_effects_sound prologue p Both paid_band_data prologue_mutates _ Mp _ Check p r z (reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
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
exact(paid_emit_band pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv ws D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F
(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x (set_locals ls(dec_clock x)) eq_refl (proj1 Prev)) (proj2 Prev) Body).
Qed.
End Prologue.
End Qz2602.

Module Qz2603.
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
Import Qz239f Qz23e2 Qz23e4 Qz25d4 Qzd62 Qz3 Qz2f5 Qz2df Qz2da Qz2d9 Qz352 Qz46 Qz2b2 Qze5 Qzd8a Qz2f0 Qz45b Qz17 Qz2ee Qz7e Qz50 Qz5 Qz1181 Qz1b1b Qz1b24 Qz2ed Qzed0 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Variable ws:word 64.
Local Abbreviation Both:=(fun x:S=>Ready x /\setter_band pre x ws bs).
Lemma paid_both_frame (x y:S):state_frame y=state_frame x ->Both x ->Both y.
Proof.
intros E (R & W);split.
- exact(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x y E R).
- intros a L U;rewrite(f_equal memory E:memory y=memory x);exact(W a L U).
Qed.
Lemma paid_scratch_band (x y:S) ev rec:
Both x ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k startup_table_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,handler_outside ev rec a ->memory y a=memory x a) ->Both y.
Proof.
intros (R & Old) Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & MF & FH & _).
split;[exact(paid_scratch_post pre bs pl rows n bo arr tx log builder msg fence first x y ev rec R Fr Lo Gap Dom Byte Keys Keep)|].
intros a L Bound;rewrite <-(Old a L Bound).
apply Keep;destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
change(w2n heap_limit)with scratchStart in Lim;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma paid_start_band (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Both z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Both t.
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
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Both before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(paid_both_frame z before S0 (Keep en z _ Site Entry B Logic.I)).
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
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(paid_both_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
exact(paid_scratch_band st u ev rec (paid_both_frame z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R & Prev).
apply(paid_both_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
refine(paid_scratch_band before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qz2603.

Module Qz2604.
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
Import Qz17c Qz1cba Qz239c Qz21b1 Qz25ce Qz25fb Qzdb Qz3 Qz436 Qz46 Qz186 Qz473 Qz7e Qz9f8 Qz9fa Qz5 Qz9fd Qz1d Qz96d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma shared_cache_descriptor (s t:S) ws item:
live_cache s ws item ->live_cache t ws item ->
~descriptor_change s t ws (table_address item).
Proof.
destruct item as[tab size lanes [ks ns ord half]].
intros(hp & _ & _ & _ & _ & _ & (_ & Ptr) & _ & _ & _ & _ & _ & Old)
(stop & _ & _ & _ & _ & _ & (_ & Slot) & _ & _ & _ & _ & _ & New).
destruct(fresh_contents_reusable _ _ _ _ _ _ Old)as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _).
destruct(fresh_contents_reusable _ _ _ _ _ _ New)as(_ & _ & _ & _ & _ & pos' & next' & live' & slots' & Lay' & Head' & _).
change(insertion_table_layout s tab ks ns ord pos size(8*lanes)(2*half))in Lay.
change(insertion_table_layout t tab ks ns ord pos' size(8*lanes)(2*half))in Lay'.
destruct Lay as(_ & _ & _ & _ & _ & (_ & Len) & (_ & Str) & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
destruct Lay' as(_ & _ & _ & _ & _ & (_ & Len') & (_ & Str') & (_ & Keys') & (_ & Nodes') & _ & (_ & Order')).
change(node_header s tab(pool_head slots)next(2*half)(8*lanes))in Head.
change(node_header t tab(pool_head slots')next'(2*half)(8*lanes))in Head'.
pose proof(proj2(Head 80 (n2w(2*half))ltac:(auto)))as Cap.
pose proof(proj2(Head' 80 (n2w(2*half))ltac:(auto)))as Cap'.
intros[Diff|(i & I & Diff)].
- apply Diff;exact(eq_trans Slot(eq_sym Ptr)).
- apply Diff;cbn[table_address];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];congruence.
Qed.

Lemma quiet_cache_stable input ctxt s0 k op h en t ev rec tail root stack ws item (s:S) pl bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) (function_body(opcode_decl op)) h ->
(op=244 \/op=250) ->reached (function_body(opcode_decl op)) h begin_generic en ->
child_entry en t ev rec tail root stack ->w2n sponge_frontier<=w2n ws ->
live_cache s ws item ->live_cache en ws item ->~cache_header_write s t pl bs.
Proof.
intros D Site Op Path Entry Front Old Live (w & q & Other & _ & Base & _ & Change).
destruct(live_cache_unique s ws item w q Old Other)as(-> & ->).
pose proof Live as(hp & Ptr & _ & Hi & Low & Ready).
pose proof(cache_regions_fit en hp ws item Low Ready (table_address item) 88
(or_intror(or_introl(conj eq_refl eq_refl))))as(_ & _ & Fit).
change(w2n hp<=scratchStart)in Hi.
pose proof(world_startup input ctxt s0 k op h en t ev rec tail root stack ws hp D Site Op Path Entry
(proj1 Ready) Front Ptr Hi)as Keep.
apply(shared_cache_descriptor s en ws item Old Live).
assert(Cell:forall b i,w2n ws<=w2n b ->w2n b+i+8<=w2n hp ->gas_cell t b i=gas_cell en b i).
{ intros b i Lo End;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Change as[Slot|(i & I & Diff)].
- left;rewrite <-Cell by lia;exact Slot.
- right;exists i;split;[exact I|];rewrite <-Cell by(cbn in I;lia);exact Diff.
Qed.
End Qz2604.

Module Qz2605.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz17a7 Qz17ad Qzd57 Qz17 Qz2ff Qzd63 Qz7e Qz50 Qzdeb Qzefd Qz17a3 Qzd6c Qzdec Qz1172 Qz67b Qz9fd Qz6b0 Qz162 Qz889.
Open Scope N_scope.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Local Lemma early_interval (bs a:word 64):
88<=w2n a /\w2n a+8<=w2n bs ->
contained_word (n2w 88) (w2n bs+80-88) a.
Proof. unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. Qed.

Theorem returning_clear_storage_mark_keeps_early_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n a /\w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & BlockRows & TxRows & WarmRows & Group & Distinct & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
assert(Low:88<=w2n(n2w 88:word 64))
by(exact(proj1(Bounds _ _ Own))).
exact(reusable_set_segment s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run (n2w 88)(w2n bs+80-88)a
Low ltac:(unfold contained_word in *;lia)ltac:(change(w2n(n2w 88:word 64))with 88;lia)((proj1(apart_as_segments _ _))Apart _ _ Own)
(early_interval bs a Cell)).
Qed.

Theorem returning_clear_storage_delete_keeps_early_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
88<=w2n a /\w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & _).
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep &
hp & stop & Heap & Stop & Align & Span & BsG & TxG & Domain & Byte & Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next & row & Next & Hi & Address & _ & Ready & Apart).
subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
assert(Disjoint:apart_from(fun b len=>b=n2w 88 /\len=w2n bs+80-88)row).
{ intros b len b' len' [-> ->] Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(runtime_delete_writes inside last row next v Ready (proj1(path_mapped _ _ _ _ Map Seen))Table Eval a
(apart_cell row (n2w 88) (w2n bs+80-88)a Disjoint(early_interval bs a Cell))).
apply Writes;[left;lia|lia].
Qed.
End Qz2605.

Module Qz2606.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd6b Qzdf9 Qz464 Qz2605 Qzdb Qz3 Qz1eb2 Qz1ea6 Qz1eaa Qz17ad Qz1 Qz2f4 Qz17e Qz117a Qzd57 Qz17 Qzdfe Qz942 Qz944 Qz1174 Qz2ff Qz945 Qz1179 Qz19d Qz31f Qzeaf Qz7e Qz1eab Qz115a Qz50 Qz51 Qzefa Qzd6c Qz1172 Qz1eac Qz5 Qz9fd Qz9ec Qz1eb3 Qz6b7 Qz6b0 Qzf80 Qz162 Qz9f7 Qz1175 Qz1a2 Qz1173 Qz889 Qz18f4 Qze1d.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qz942.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem indexed_storage_clear_reached_call_with_early {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
R caller /\read_indexes caller bs tx /\transaction_fields_after_record caller tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field caller tx spec) /\
(forall off,off+8<=72 ->gas_cell caller tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a) /\
(forall a,(88<=w2n a /\w2n a+8<=w2n bs) ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,(88<=w2n a /\w2n a+8<=w2n bs) ->memory s a=memory en a)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & EarlyCells);split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,gas_cell t tx off=gas_cell s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(transaction_field_floor_frame s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(EarlyCells a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _)(conj Ready(conj Reads(conj Floor(conj Linked(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & EarlyCells).
assert(Operand:has_word z(strlit "key")(block_key_address bs)).
{ exact(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->truncate_row z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(gas_cell z tx 24=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h hp current row (proj1 L) ReadyRow (eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,heap_ptr_at z hp ->gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->has_word z(strlit "key")key ->truncate_row z hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=block_key_address bs)by(unfold has_word in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row (table_address row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold heap_ptr_at in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(reusable_address_unique z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(installed_storage_key_below_transaction_field z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
destruct(returning_indexed_clear_storage_mark en z t bs pl rows n bo arr tx log builder msg fence first
ret Map Tables Indexes Entered Supported Run)as(Next & ReadNext).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(returning_transaction_set_keeps_linked_fields z t bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query
(path_mapped _ _ _ _ Map Entered)T K V Run)as(_ & RecordCell & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(transaction_field_floor_frame z t tx Ordered);intros spec MemberSpec.
exact(RecordCell(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(or_intror(Links spec MemberSpec))).
* split.
{ intros off FitOff;rewrite RecordCell by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High.
rewrite(returning_clear_storage_mark_keeps_high_cell en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run High).
exact(Scratch a High). }
intros a Cell.
rewrite(returning_clear_storage_mark_keeps_early_cell en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run Cell).
exact(EarlyCells a Cell).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & EarlyCells).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(returning_indexed_storage_key z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(old_owned_region_keeps_transaction_fields z t bs pl rows n bo arr tx log builder msg fence first
hp hp (block_key_address bs)64 Tables Ptr Stop (N.le_refl _)Buffer (proj2 Order)Domain Byte Writes)as(Keep & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(transaction_field_floor_frame z t tx Ordered);intros spec MemberSpec.
exact(Keep(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(Links spec MemberSpec)).
* split.
{ intros off FitOff;rewrite Keep by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High;rewrite Words;[exact(Scratch a High)|right].
change(w2n hp<=scratchStart)in Hi;pose proof(proj2 Order);lia. }
intros a Cell;rewrite Words;[exact(EarlyCells a Cell)|left].
pose proof(proj1 Order);lia.
Qed.

Local Abbreviation journal_del:=(function_body guestFn_jdel).
Theorem returning_indexed_storage_clear_with_early {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,(88<=w2n a /\w2n a+8<=w2n bs) ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
destruct(Same en t Early Domain Byte(conj Ready(conj Reads(conj Floor Links))))as(Live & Indexes & Ordered & Linked).
exact(conj Live(conj Indexes(conj Ordered(conj Linked
(conj(fun a _=>f_equal(fun d=>fst d a)Early)(fun a _=>f_equal(fun d=>fst d a)Early)))))).
- destruct(indexed_storage_clear_reached_call_with_early en caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & EarlyCells).
destruct(Same caller z (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)
(f_equal (@be 64 F) Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:gas_cell z tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Same last t (f_equal (@memory_globals F) Exit)(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit)
(returning_indexed_storage_delete_keeps_fields en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval))
as(Live & IndexesLast & OrderedLast & LinkedLast).
split;[exact Live|split;[exact IndexesLast|split;[exact OrderedLast|split;[exact LinkedLast|]]]].
split.
+ intros a High;change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(returning_clear_storage_delete_keeps_high_cell en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval High).
change(memory(state_frame z)a=memory en a);rewrite Entry;exact(Scratch a High).
+ intros a Cell;change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(returning_clear_storage_delete_keeps_early_cell en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval Cell).
change(memory(state_frame z)a=memory en a);rewrite Entry;exact(EarlyCells a Cell).
Qed.
End Qz2606.

Module Qz2607.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qzd6b Qzdb Qz3 Qz18f1 Qzd57 Qz17 Qz1174 Qz2ff Qzd63 Qz7e Qz115a Qz50 Qzddf Qz1eae Qzd6c Qz1172 Qz67b Qz1227 Qz9fd Qz6b0 Qz162 Qz889.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Theorem transfer_jset_early {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Before After Log Cap Visit Run.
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
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
intros a Low High.
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
change(memory(state_frame t)a=memory s a);rewrite End;change(memory last a=memory s a).
transitivity(memory z a).
- apply(separated_row_set_word z last stop row key value rv a Ready Stop Hi MapZ Tab Key Value Eval).
exists (n2w 88),(w2n bs+80-88).
refine(conj _ (conj _ (conj _ (conj (proj1(apart_as_segments _ row)Apart (n2w 88) (w2n bs+80-88) E) _))));
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- apply Write;[left;lia|lia].
Qed.
End Qz2607.

Module Qz2608.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz2276 Qz22b1 Qz23fd Qz2273 Qz1a59 Qz2606 Qz2607 Qz2272 Qzdb Qz3 Qz18f2 Qz1e71 Qz1eaf Qz1eb6 Qz1 Qzd57 Qz17 Qzdfe Qz2ff Qz1179 Qz7e Qz115a Qz50 Qz51 Qz65a Qz1eb5 Qzd6c Qz1705 Qz5 Qz9fd Qz9ec Qz6b7 Qz6b0 Qz162 Qz1175 Qz1173 Qz889 Qz18f4.
Import Qz256b Qz2572.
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

Theorem transfer_early_commit_reserved {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->(separated_account_commit_key tx ca \/reserved_address_key en bs tx msg fence first ca) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
preserves_reservations en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,(88<=w2n a /\w2n a+8<=w2n bs) ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
preserves_reservations en st bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory st a=memory en a) /\
(forall a,(88<=w2n a /\w2n a+8<=w2n bs) ->memory st a=memory en a)).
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
assert(Step:R v /\read_indexes v bs tx /\transaction_fields_after_record v tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field v tx spec) /\
preserves_reservations u v bs tx msg fence first).
{ destruct CK as[Bounds|CK].
- assert(Supported:(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key)).
{ intros from z hp row k At ArgKey _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en from ca (proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord ca))in Exact.
assert(Eq:k=ca)by(unfold has_word in ArgKey;rewrite Exact in ArgKey;now injection ArgKey).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High. }
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & Ix & Ord & Lk & _).
refine(conj New(conj Ix(conj Ord(conj Lk _)))).
intros X H;exact(proj1(relocation_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval X H)).
- destruct(reserved_address_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr (reserved_address_key_keep en u _ _ _ _ _ _ Pass CK) Eval)
as(New & Ix & Ord & Lk & Rs & _).
exact(conj New(conj Ix(conj Ord(conj Lk Rs)))). }
destruct Step as(New & NewIndexes & NewOrder & NewLinks & Own).
pose proof(transfer_jset_early en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Before After J C Visit Eval)as Early.
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
split.
{ intros a High.
rewrite(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(Early a (proj1 Cell)(proj2 Cell));exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_early u v bs pl rows n bo arr tx log builder msg fence first value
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

Theorem transfer_early_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->(separated_account_commit_key tx ca \/created_key en bs tx msg fence first ca) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
preserves_reservations en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,(88<=w2n a /\w2n a+8<=w2n bs) ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
refine(transfer_early_commit_reserved en t bs pl rows n bo arr tx log builder msg fence first ret ca
Map Ready Reads Floor Links Order Key Before After Log Cap Addr _ Run).
destruct CK as[K|(Al & _ & O)];[now left|right;exact(conj Al O)].
Qed.
End Qz2608.

Module Qz2609.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz22b1 Qz2401 Qz2420 Qz2421 Qz2222 Qz1a59 Qz25d4 Qz25fd Qz3 Qz1eb6 Qz1 Qz12c7 Qz16f4 Qz436 Qz22 Qz1176 Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz1ec6 Qz2ff Qz60f Qz945 Qz19d Qz7e Qz12f9 Qz1a3 Qz5 Qz67b Qz1181 Qz1d Qz9ec Qz6b7 Qzde9 Qz1a2 Qz1eb8 Qz1ec3.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Theorem transfer_move_band ws sys input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys move en ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->R en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/created_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall z t v key,reached move en (function_body guestFn_modify_state_commit) z ->R z ->
has_word z(strlit "addr")key ->
(separated_account_commit_key tx key \/created_key z bs tx msg fence first key) ->
evaluate(function_body guestFn_modify_state_commit,z)=(Some(panSem.Return v),t) ->setter_band z t ws bs) ->
R fin /\preserves_reservations en fin bs tx msg fence first /\setter_band en fin ws bs.
Proof.
intros D start R main Sys Path Floor End Work Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Commit.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\preserves_reservations en x bs tx msg fence first /\setter_band en x ws bs).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
apply(returning_transfer_observed en fin P value M (conj Live(conj(fun _ V=>V)(fun _ _ _=>eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Own & Word);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ split;[intros X V;exact(proj1(relocation_data x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
intros a L U;rewrite(f_equal fst Same:memory y=memory x);exact(Word a L U).
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Fields & Links) & Own & Word) Frame Upper _ _;split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Fields Links Frame).
+ split;[intros X V;exact(proj1(relocation_heap x y bs tx msg fence first hp top Frame X(Own X V)))|].
intros a L U;destruct Tables as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & Top & Limit & _).
pose proof(heap_fold x hp h (table_heap_before _ _ _ _ Frame) Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame a);[exact(Word a L U)|lia].
- intros site args Here x body ls rt r y At (Tables & Own & Word) Enter Run Flow.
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

pose proof(transfer_read_band input ctxt initial k lower sys z y bs pl rows n bo arr tx log builder msg fence first ws key v
D Map Sys (reached_trans _ _ _ _ _ _ Path Seen) Releases Saved (proj1 Tz)(proj1(proj2 Tz)) Floor End Work Safe Addr Run Time)as Band.
intros a L U;exact(eq_trans(Band a L U)(Word a L U)).
- intros u last rv Seen (Ready & Own & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ Own K)]. }
destruct(creation_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Keep & Upper & Words).
split;[exact New|split;[exact(preserve_reservations_trans en u last _ _ _ _ _ Own Keep)|]].

intros a L U;refine(eq_trans _ (Word a L U)).
destruct(Qz1eb8.transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient Seen)as[From|To].
+ exact(Commit u last rv sender Seen Ready From (Lift _ SenderRange) Run a L U).
+ exact(Commit u last rv recipient Seen Ready To (Lift _ RecipientRange) Run a L U).
Qed.
End Qz2609.

Module Qz260a.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz22b1 Qz1a59 Qz25d4 Qz2608 Qz2609 Qz3 Qz1 Qz436 Qz22 Qz1ebf Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz1a3 Qz1181 Qz1d Qz9ec Qz6b7 Qz18f4.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Import Parameters.
Theorem transfer_move_protected ws sys input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys move en ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->R en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/created_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
R fin /\preserves_reservations en fin bs tx msg fence first /\setter_band en fin ws bs.
Proof.
intros D start R main Sys Path Floor End Work Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
refine(transfer_move_band ws sys input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first
sender recipient D Sys Path Floor End Work Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap _).
intros z t v key Entered (Layout & Indexes & Ord & Links) Addr Kind Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(transfer_table_bindings_at_reached en z move (function_body guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(transfer_early_commit z t bs pl rows n bo arr tx log builder msg fence first v key
(path_mapped _ _ _ _ M Entered) Layout Indexes Ord Links Order B Before After J C Addr Kind Run)
as(_ & _ & _ & _ & _ & _ & Early).
intros a L U;apply Early;lia.
Qed.
End Qz260a.

Module Qz260b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e66 Qz1f46 Qz22b1 Qz1f47 Qz1a59 Qz25d4 Qz260a Qz2272 Qz1502 Qzd59 Qzdb Qz3 Qz2f5 Qz437 Qz12c7 Qze5 Qzdf8 Qz46b Qzd8a Qz22 Qz99a Qz1ebf Qzd57 Qzd06 Qzced Qz99b Qz45b Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz2e4 Qz9e5 Qz945 Qz2ee Qz1ec8 Qz19d Qz31f Qz1db0 Qz7e Qz12f9 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem transfer_switch_band ws sys input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys prologue en ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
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
setter_band en t ws bs.
Proof.
intros D start U P Sys ProSite Low Top Work Whole Cut Ev Fr Msg Live Journal From To SR RR.
pose proof(reached_trans _ _ _ _ _ _ Sys ProSite)as Pro.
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
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,separated_block_account_key block key \/created_key en block tx anchor fence first key ->
separated_block_account_key block key \/created_key m block tx anchor fence first key).
{ intros key [K|K];[now left|right;exact(created_key_keep en m _ _ _ _ _ _ Preserve K)]. }
destruct(transfer_move_protected ws sys input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first
sender recipient D Sys (reached_trans _ _ _ _ _ _ ProSite Move) Low Top Work Initial U P Run Time Sponge Sender Recipient
(Lift _ SR) (Lift _ RR) Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0))as(_ & _ & Band).
intros a L U0;rewrite(Band a L U0);exact(f_equal(fun mem=>mem a)(f_equal fst Same)).
Qed.
End Qz260b.

Module Qz260c.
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
Import Qz239f Qz2437 Qz21bc Qz23e2 Qz2444 Qz1a59 Qz25d4 Qz260b Qzd62 Qzdb Qz3 Qze5 Qzd8a Qz22 Qz45b Qz17 Qz2ff Qz60f Qz2ee Qz31f Qz7e Qz12f9 Qz50 Qz51 Qz1957 Qz1a3 Qz5 Qz1181 Qz1d Qz96d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Lemma readable_paid_move_band ws sys input ctxt s0 k lower (en entry p:S) child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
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
setter_band p t ws bs.
Proof.
intros D start U P Sys Main Floor Top Work Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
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
exact(transfer_switch_band ws sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main (reached_trans _ _ _ _ _ _ At Pro)) Floor Top Work Whole Time ltac:(unfold active_child;rewrite G;exact Ev) Fr (eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C) site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End Qz260c.

Module Qz260d.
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
Import Qzd6b Qz1cba Qz2579 Qz20fd Qz1f41 Qz2157 Qzd62 Qz16f4 Qzd57 Qz260 Qz1ccc Qz11fa Qz14f4 Qzdea Qz5 Qz67b Qz162 Qz4b.
Import Qz2565.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

Lemma world_step {F}(origin x z:state 64 F)hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall ws item,live_cache origin ws item ->live_cache x ws item ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
destruct_layout_step origin z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep Old ws item items Placed Gap Seed Prefix.
destruct(Old ws item items Placed Gap Seed Prefix)as(Rows & Cache).
pose proof(Keep ws item (proj1 Prefix)(proj1 Cache))as Mem.
destruct(cache_slot_below_block origin ws bs item (proj1 Prefix) Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & _).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
2:{ pose proof Cache as((h & H & _ & _ & Base & Ready) & Clear & Buf & _).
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
}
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
End Qz260d.

Module Qz260e.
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
Import Qz239f Qz21be Qz21bc Qzd59 Qzdb Qz3 Qz2f5 Qz1176 Qz99a Qz1ebf Qz17 Qz7e Qz51 Qz1957 Qz1a51 Qz5 Qz1181 Qz96d Qz162 Qz889.
Import Qz2ff Qz22 Qzd62 Qz23e0 Qz23e1 Qz1a59 Qze5 Qz45b Qz60f Qz2ee Qz50 Qz31f Qz1a3 Qz1d Qzdf8 Qzd8a.
Import Qz23e2 Qz21e5 Qz21e7 Qz13ae Qz2a5 Qz1aab Qz1adc Qzde9 Qz46.
Import Qz260d Qz2565 Qz172b Qz260 Qzd57.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Definition storage_globals:=[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"].
Example storage_global_check:
forallb(fun k=>forallb(Qz2f5.entry_ok k jn_family)(functions guestAst) &&
keeps_key k jn_family (function_body guestFn_emit_transfer_log) &&
keeps_key k jn_family (function_body guestFn_run_precompile))storage_globals=true.
Proof. vm_compute;reflexivity. Qed.

Lemma paid_emit_layout input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Ready x ->Step x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After Init Old Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(world_step origin x y hp top bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr Stop Align Span Dom Byte _ Before After _ Old).
- intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[C B].
exact(run_keeps_key _ _ C (function_body guestFn_emit_transfer_log,x)(proj1 Mx) B _ _ Run).
- intros ws item _ _ a _ Low.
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
Qed.
End Prologue.
End Qz260e.

Module Qz260f.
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
Import Qz239c Qz238c Qz22b1 Qz21bc Qz2388 Qz239b Qz2399 Qz243b Qz242d Qz2222 Qz239a Qz2387 Qz2398 Qzdb Qz3 Qz4ac Qz2a5 Qz13ce Qz13ae Qzd91 Qz150 Qz46 Qz2b2 Qze5 Qz13af Qzdf8 Qz2e3 Qzd8a Qz39b Qz1176 Qz4aa Qz17 Qz13a3 Qzdc8 Qz2b4 Qz504 Qzef7 Qz2ff Qz1c3f Qz7e Qz50 Qz51 Qz1957 Qz4b7 Qzeba Qz5 Qz1181 Qz2cd Qz1c4b Qz96d Qz1217 Qz162 Qzde9 Qz5f.
Import Qz243d Qz260e Qz2f5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition paid_layout_entry (s t:S) (rec:word 64):Prop:=
exists entry final child cr msg out,
reached begin_generic s(function_body guestFn_frame_start)entry /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final /\
active_child entry child /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
w2n child+280<=w2n msg /\w2n msg+176<=w2n rec /\
gas_cell entry child 112=panSem.Word msg /\readable_start_mode entry child cr msg /\
transfer_arguments s entry msg /\
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a) /\
(forall key,List.In key storage_globals ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key).

Theorem paid_layout_entry_at (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->message_site_mode false s t ev rec ->
readable_launch_rows s ->
paid_layout_entry s t rec.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0 ((Ev & Old & Emp0 & _) & _) Between
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len) Rows.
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
destruct(opening_heap_frame en opened ev (n2w 1) msg hp fp msg _ Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite (Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->gas_cell entry msg i=gas_cell site msg i).
{ intros i I;apply HighCell;rewrite frame_slot_offset by lia;lia. }
assert(Final:memory_globals t=memory_globals final).
{ transitivity(memory_globals last);[exact(f_equal (@memory_globals _) Outer)|rewrite Last;exact Fin]. }
assert(Ev':active_child entry child)by(unfold active_child;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:gas_cell entry child 112=panSem.Word msg).
{ unfold gas_cell;rewrite Above;[exact Msg|rewrite frame_slot_offset by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite (Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i & I & ->);rewrite frame_slot_offset in H by lia;lia. }
pose proof(opening_keeps_registered en opened entry s msg (proj1 Me) Gen Gentry _ Open)as Registered.
assert(Q:readable_start_mode entry child cr msg).
{
- split.
+ apply NNPP;intro Miss.
refine(missing_readable_launch_rows s entry site msg hp _ _ (fun i I=>Fields i ltac:(lia)) Args Miss Rows).
* constructor.
-- exact Hp.
-- unfold heap_ptr_at;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _ (or_intror(or_introl eq_refl))).
-- exact(Registered _ (or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check (strlit "journal")(preserves_key (strlit "journal") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check en opened _ (proj1 Me) Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(opened_child_handle_layout en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3) Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5) Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(fresh_log_fields_memory_frame opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite frame_slot_offset in Later by lia;lia. }
destruct(frame_open_operand_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Cut _))))))))).
split;[lia|];split;[exact Ptr|];split;[exact Q|];split.
- intros a b A B;rewrite !Fields by lia;exact(Args a b A B).
- refine(conj Registered(conj OlderEntry _)).
intros key I0.
assert(Check:forallb(fun k=>forallb(Qz2f5.entry_ok k opening_calls)(functions guestAst) &&
Qz2f5.keeps_key k opening_calls (function_body guestFn_frame_open))storage_globals=true)
by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite Gentry,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,en) (proj1 Me) B _ _ Open).
cbn[snd];rewrite Gen,FLOOKUP_UPDATE.
destruct I0 as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity.
Qed.

Lemma paid_layout_opening (pre en mid:S) ev rec tail root stack:
mapped en ->guest_arenas en ->memory_globals en=memory_globals pre ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state pre ev rec ->
current_chain pre ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
log_between pre ev rec ->readable_launch_rows en ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
paid_layout_entry en mid rec.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(executing_stack_data pre en ev rec Data Stack)as St.
assert(L:log_between en ev rec).
{ unfold log_between,gas_cell;rewrite (f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:current_chain en ev rec tail).
{ exact(conj (proj1(proj1 St))(conj (proj1(proj2(proj1 St)))
(spill_chain_memory pre en ev rec _ (f_equal fst Data) (proj2(proj2 Chain))))). }
exact(paid_layout_entry_at en mid ev rec tail root stack C Nest M Arena Fr Sep St L
(reached_message_site_mode false en mid ev rec (proj1 M) Arena Fr Sep St L Logic.I Gen) Rows).
Qed.
End Qz260f.

Module Qz2610.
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
Import Qz239f Qz23e2 Qz23e4 Qz25d4 Qzd62 Qz3 Qz2f5 Qz2df Qz2da Qz2d9 Qz352 Qz46 Qz2b2 Qze5 Qzd8a Qz2f0 Qz45b Qz17 Qz2ee Qz7e Qz50 Qz5 Qz1181 Qz1b1b Qz1b24 Qz2ed Qzed0 Qz4b.
Import Qz1cb6 Qz1ef1 Qz1ef3 Qz2565 Qz2566 Qz13e8 Qzd57 Qz51.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (origin:S) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma paid_start_frame (x y:S):state_frame y=state_frame x ->Step x ->Step y.
Proof. exact(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y). Qed.

Lemma paid_start_layout (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Step z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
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
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(paid_start_frame z before S0 (Keep en z _ Site Entry B Logic.I)).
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
apply(paid_start_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
intros ws item labels Placed Clear Seed Pfx.
destruct(paid_start_frame z st Hst (Keep en z _ Site Entry B eq_refl) ws item labels Placed Clear Seed Pfx)as(Rows & Cache).
split.
+ apply(rows_dispatch_words bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo labels Before After st u (function_body guestFn_frame_exception) _ Rows Hand).
* intros key I0;apply Keys;apply in_or_app;now left.
* intros key I0;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ ((function_body guestFn_frame_exception),st)(proj1 Mst) _ _ _ Hand);
destruct I0 as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros q Bound;apply Words;lia.
+ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first st u _ _ D Byte _ Cache).
* intros key I0;apply Keys;apply in_or_app;now left.
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,st)(proj1 Mst) eq_refl _ _ Hand).
* intros q Bound;apply Words;lia. }
destruct Pre as(R & Prev).
apply(paid_start_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
apply(layout_move origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After before last);[|exact Prev].
refine(conj G(conj D(conj Byte _))).
intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Prologue.
End Qz2610.

Module Qz2611.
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
Import Qz239f Qz2601 Qz23e2 Qz23e5 Qz25d4 Qzd62 Qzdff Qz3 Qz2f5 Qz1247 Qz12c7 Qz13ae Qze5 Qz13af Qzd8a Qz22 Qz45b Qz17 Qz2ff Qz945 Qz1b33 Qz467 Qz2ee Qz1b8e Qz19d Qz31f Qz7e Qz461 Qz51 Qz1c44 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
Import Qz260e Qz23e3 Qz2565 Qz2566 Qzd57.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Both:=(fun x:S=>Ready x /\Step x).
Lemma paid_layout_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B (Init & Old);split.
- exact(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- apply(layout_move origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.

Lemma paid_prologue_layout input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Both t) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof prologue_effect_shared as Check.
refine(checked_effects_sound prologue p Both paid_layout_data prologue_mutates _ Mp _ Check p r z (reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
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
split.
+ exact(paid_emit_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F TablesX Body).
+ exact(paid_emit_layout pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F Before After TablesX
(proj2(paid_layout_data x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev)) Body).
Qed.
End Prologue.
End Qz2611.

Module Qz2612.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e66 Qz1f46 Qz22b1 Qz1f47 Qz1a59 Qz25d4 Qz260a Qz2272 Qz1502 Qzd59 Qzdb Qz3 Qz2f5 Qz437 Qz12c7 Qze5 Qzdf8 Qz46b Qzd8a Qz22 Qz99a Qz1ebf Qzd57 Qzd06 Qzced Qz99b Qz45b Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz2e4 Qz9e5 Qz945 Qz2ee Qz1ec8 Qz19d Qz31f Qz1db0 Qz7e Qz12f9 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7.
Import Qzd62 Qz257d Qz2566 Qz1f41 Qz2565.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem transfer_switch_layout origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys prologue en ->
storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->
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
Step t.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
pose proof(reached_trans _ _ _ _ _ _ Sys ProSite)as Pro.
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
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,separated_block_account_key block key \/created_key en block tx anchor fence first key ->
separated_block_account_key block key \/created_key m block tx anchor fence first key).
{ intros key [K|K];[now left|right;exact(created_key_keep en m _ _ _ _ _ _ Preserve K)]. }

refine(transfer_layout input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient
D Sys (reached_trans _ _ _ _ _ _ ProSite Move) Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient
(Lift _ SR) (Lift _ RR) Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0)).
apply(layout_move origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
Qed.
End Qz2612.

Module Qz2613.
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
Import Qz239f Qz2437 Qz21bc Qz23e2 Qz2444 Qz1a59 Qz25d4 Qz260b Qzdb Qz3 Qze5 Qzd8a Qz22 Qz45b Qz17 Qz2ff Qz60f Qz2ee Qz31f Qz7e Qz12f9 Qz50 Qz51 Qz1957 Qz1a3 Qz5 Qz1181 Qz1d Qz96d.
Import Qz2612 Qz1f41 Qz2565 Qzd62.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma paid_move_layout sys input ctxt s0 k lower (en entry p:S) child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->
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
Step t.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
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
exact(transfer_switch_layout origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main (reached_trans _ _ _ _ _ _ At Pro)) Layout Old Whole Time ltac:(unfold active_child;rewrite G;exact Ev) Fr (eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C) site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End Qz2613.

Module Qz2614.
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
Import Qz239f Qz21be Qz21bc Qzd59 Qzdb Qz3 Qz2f5 Qz1176 Qz99a Qz1ebf Qz17 Qz7e Qz51 Qz1957 Qz1a51 Qz5 Qz1181 Qz96d Qz162 Qz889.
Import Qz2ff Qz22 Qzd62 Qz23e0 Qz23e1 Qz1a59 Qze5 Qz45b Qz60f Qz2ee Qz50 Qz31f Qz1a3 Qz1d Qzdf8 Qzd8a.
Import Qz23e2 Qz21e5 Qz21e7 Qz13ae Qz2a5 Qz1aab Qz1adc Qzde9 Qz46.
Import Qz23e3 Qzdff Qz467 Qz1b8e Qz1b33 Qz1c44 Qzd8b Qz13af Qz19d Qz12c7 Qz945 Qz944 Qz1247 Qz461.
Import Qz23e6 Qz23e7 Qz1b65 Qz4b3 Qz319 Qz31a Qz437 Qz43d Qz9e5 Qzb06 Qz4b.
Import Qz25ff Qz260e Qz23e8 Qz260d Qz2565 Qz1f41 Qz1cba Qz21b1 Qzd57 Qz172b Qz436.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma paid_dispatch_layout input ctxt s0 k (p:S) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue p ->active_child p child ->frame_record child ->
sourceBase<=w2n bs ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p (fun u=>Ready u /\Step u) site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low Front Layout Before After site args Here x b ls rt r y At (Init & Old) Enter Run Flow.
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

split.
- exact(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x precompile_dispatch ls rt r y At Init Enter Run Flow).
- refine(world_step origin x y hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr End Align Span Dom Byte _ Before After _ Old).
+ intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl _].
exact(run_keeps_key _ _ Cl (precompile_dispatch,en) C B _ _ Run).
+ intros ws item Orig Current a Above Below.
destruct Layout as(w & q & rows0 & _ & PW & _ & _ & Cache & _).
destruct(live_cache_unique origin ws item w q Orig (proj1 Cache))as(-> & ->).
destruct Current as(_ & _ & _ & _ & _ & World & _).
exact(world_dispatch_word input ctxt s0 k p en child ws hp a r y D Root Visit A Fr ltac:(lia) World Ptr Lim Above Below Run Flow).
Qed.
End Prologue.
End Qz2614.

Module Qz2615.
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
Import Qz1cb6 Qz1cba Qz239f Qz21b1 Qz2600 Qz2602 Qz23e2 Qz2603 Qz2604 Qz2445 Qz2444 Qz243e Qz260c Qz243d Qz25d4 Qz25ce Qzdb Qz3 Qz2f5 Qz13ae Qz436 Qz46 Qzdf8 Qzd8a Qz22 Qz2f0 Qz17 Qz2ff Qz60f Qz7e Qz9ff Qz12f9 Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz96d.
Import Qz260f Qz2610 Qz2611 Qz2613 Qz2614 Qz260d Qz1f41 Qz2565 Qz2566 Qzd62 Qzd57 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma paid_child_layout sys input ctxt s0 k lower (en t:S) rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys pre en bs tx msg fence first ->paid_layout_entry en t rec ->
memaddrs t=memaddrs en ->be t=be en ->Step t.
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

apply(layout_move origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final t).
{ refine(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi))) _))).
intros;now rewrite(f_equal fst End:memory t=memory final). }
refine(paid_start_layout origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry final child cr out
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
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & _).
assert(H:heap_ptr_at entry hp).
{ unfold heap_ptr_at;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(world_step origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al
(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte) _ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(paid_move_layout pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(proj2(paid_prologue_layout pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first Before After input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ (conj Seed Initial) Body Flow TimeP _
(paid_dispatch_layout pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first input ctxt s0 k p child D Visit A Fr Low Front Layout Before After))).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
exact(Frame site x args body ls rt Seen Here Enter v y Call Good).
Qed.
End Prologue.
End Qz2615.

Module Qz2616.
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
Import Qz1cb6 Qz1cba Qz239f Qz21b1 Qz2600 Qz2602 Qz23e2 Qz2603 Qz2604 Qz2445 Qz2444 Qz243e Qz260c Qz243d Qz25d4 Qz25ce Qzd62 Qzdb Qz3 Qz2f5 Qz13ae Qz436 Qz46 Qzdf8 Qzd8a Qz22 Qz2f0 Qz17 Qz2ff Qz60f Qz7e Qz9ff Qz12f9 Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz96d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Lemma readable_paid_child_band ws sys input ctxt s0 k lower (en t:S) ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
w2n sponge_frontier<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys pre en bs tx msg fence first ->readable_child_entry_mode en t ev rec tail root stack ->
memaddrs t=memaddrs en ->be t=be en ->Ready t /\setter_band pre t ws bs.
Proof.
intros D start U P Sys Main Floor Top Work Front World Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Older) Dt Bt.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).
apply(paid_band_data pre bs pl rows n bo arr tx log builder msg fence first ws final t End
(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(paid_start_band pre bs pl rows n bo arr tx log builder msg fence first ws entry final child cr out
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
assert(Name:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals E:globals p=globals entry).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) begin_generic en _ _
(proj1 Me) eq_refl At));exact World. }
assert(Initial:setter_band pre p ws bs).
{ intros a L U0;rewrite(f_equal memory E:memory p=memory entry).
rewrite Older by (pose proof(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & BT & TF & FM & MF & FH & _);
change(w2n hp<=scratchStart)in Lim;lia).
now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(readable_paid_move_band pre bs pl rows n bo arr tx log builder msg fence first ws sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Floor Top Work Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(paid_prologue_band pre bs pl rows n bo arr tx log builder msg fence first ws input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ (conj Seed Initial) Body Flow TimeP _
(paid_dispatch_band pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child ws D Visit A Fr Low Front Name)).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
intros a L U0;rewrite(Frame site x args body ls rt Seen Here Enter v y Call Good a L U0);exact(Initial a L U0).
Qed.
End Prologue.

Lemma band_cache_stable (s pre t:S) ws item pl bs:
live_cache s ws item ->live_cache pre ws item ->setter_band pre t ws bs ->~cache_header_write s t pl bs.
Proof.
intros Old Live Keep (w & q & Other & _ & Base & Fit & Change).
destruct(live_cache_unique s ws item w q Old Other)as(-> & ->).
apply(shared_cache_descriptor s pre ws item Old Live).
assert(Cell:forall b i,w2n ws<=w2n b ->w2n b+i+8<=w2n bs ->gas_cell t b i=gas_cell pre b i).
{ intros b i Lo End;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
destruct Change as[Slot|(i & I & Diff)].
- left;rewrite <-Cell by lia;exact Slot.
- right;exists i;split;[exact I|];rewrite <-Cell by(cbn in I;lia);exact Diff.
Qed.
End Qz2616.

Module Qz2617.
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
Import Qz1cb5 Qz2365 Qz1cba Qz239c Qz21c5 Qz22b1 Qz2565 Qz25fe Qz2252 Qz23c8 Qz23ca Qz1f40 Qz1a44 Qz2245 Qz25ef Qz2100 Qz21b1 Qz21b3 Qz2316 Qz2388 Qz23a7 Qz20fd Qz1f44 Qz2615 Qz225b Qz23a5 Qz21c8 Qz260f Qz225a Qz232e Qz2323 Qz2375 Qz21c1 Qz2251 Qz23a4 Qz236d Qz2255 Qz2432 Qz243b Qz2430 Qz2616 Qz2444 Qz243d Qz2440 Qz243f Qz242d Qz2322 Qz232f Qz2248 Qz21c6 Qz223e Qz25d9 Qz25ee Qz25f6 Qz2257 Qz25d4 Qz223f Qz2240 Qz224f Qz21c7 Qz2398 Qz2244 Qz1f42 Qz2157 Qzd62 Qz1ca3 Qzdb Qz3 Qz1 Qz1569 Qzf91 Qzf8d Qz13d6 Qz13ce Qz436 Qz1bf Qz46 Qze5 Qz2bf Qzdf8 Qz2e3 Qz248 Qzd8a Qz473 Qz113c Qz22 Qz1c32 Qz1ba9 Qzd57 Qz1192 Qz45b Qz1ad0 Qz1bed Qz45f Qz1f24 Qzf1e Qzf42 Qz191 Qz17 Qz2a3 Qzdfe Qz944 Qz1aa7 Qz2ff Qz60f Qz1911 Qz31f Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qzf70 Qz1a2 Qz2075 Qz5f Qz4b Qz64.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanPaidAccountStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_paid_account_storage input ctxt s0 k sys h op ev rec a lower kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->active_child h ev ->state_frame h=state_frame s ->
guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->Live ev rec a x ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->
scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX.
pose proof(proj1(readable_paid_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender))as((_ & ((Rz & Cz) & _) & _) & _).
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof LiveX as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique x ws item w q (proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0 (Rz rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
enough(Band:setter_band x z ws bs)by(intros q0 Lo Hi;apply Band;lia).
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

pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:lookup_key en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys en z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Addr Low End (proj1(proj1 Ix))).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End (proj1(proj1 Ix)) Work Floor Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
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

destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(alive_band ws input ctxt s0 k sys en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) (proj1 Ix) Addr KeyArg Low End Work Run).
Qed.
End Loss.
End ScanPaidAccountStorage.

Section ScanPaidStorage.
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

Lemma scan_paid_storage input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\
scan_storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(paid_sites_at s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init (proj1 Seed) Fr Stack)as Price.

pose proof(fun site args x p ls rt v z=>scan_funds_record_storage address lo kb buf input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(M:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
assert(Ev:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(readable_paid_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec (ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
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
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(scan_refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(paid_record_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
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

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply member_name_in in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(before_mark funds_mark(function_body f0))h q y ->
Live ev rec a y ->Qz7e.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
exact(scan_paid_account_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+ assert(Key:setup_key (set_locals ls(dec_clock x)) ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ refine(funds_other_warm op h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(funds_masked_argument op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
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
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark funds_mark(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E Dom B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(scan_refund_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory u y _) Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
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
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End ScanPaidStorage.

Section ScanPaidStorageExit.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma scan_paid_storage_exit input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(op=241 \/op=242) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
let Layout:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->Layout mid) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LayoutS))as Safe.
assert(Prefix:forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(scan_paid_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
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

assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(funds_run h t f0 r ev (fun _=>True) Kind Shape Exec (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L).
destruct(Reject t LiveP L(rejection_tail_same t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(rejection_tail pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP L Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(function_body f0)h begin_generic en ->guest_arenas en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys A) _).
pose proof(reached_return_time _ _ _ _ A)as T.
destruct(evaluate(begin_generic,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(funds_success f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
split;[|rewrite Eq;intros;discriminate].
exact(scan_storage_layout_frame start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L)).
Qed.
End Loss.
End ScanPaidStorageExit.

Section ScanPaidStoragePush.
Theorem scan_paid_storage_closed op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=241 \/op=242) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (Target0 & Marks & _)
Layout Good SP.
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
intros h y r LocalHit H Run Fl End.

pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(scan_paid_storage_exit s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X) Layout Init Seed Target _).
intros pre u en mid value Exec (target & PaidPath) Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact E).
assert(Flow:launch_flow (@None (result 64)))by exact Logic.I.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor KeyGap After Order (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout))as Safe.
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(no_paid_alive s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)).
apply(readable_sender s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Op Mh Eh H Arena Init Seed Target).
apply(reduce_paid_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)).
apply(paid_accounts_only s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(reduce_paid_price s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(paid_loss s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }

destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & MarkPre) & Msg & High) & _).
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ AtEn))as Clock.
assert(Aen:guest_arenas en).
{ refine(generic_arenas input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:memory_globals en=memory_globals pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(executing_stack_data pre en ev rec Same Stack)as St.
pose proof(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 X)))))as Log.

assert(PreChain:current_chain pre ev rec tail).
{ exact(conj (proj1(proj1 Stack))(conj (proj1(proj2(proj1 Stack)))
(upper_spill s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws & item & labels & Work & PW & Placed & Loc & Prefix & Gap0 & Regions).
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions (proj1 IxPre) OrderPre MarkPre)as(Tables & Journal).
pose proof(located_readable_current_key s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target (conj Msg High) Pres)as Input.
assert(Rows:readable_launch_rows en).
{ refine(handler_readable_launch_rows _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(readable_input_rows h pre u ev (opcode_decl op) target bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(readable_paid_opening pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(paid_keys_from_path h pre u en ev (opcode_decl op) target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.

pose proof(proj1 Prefix)as PreCache.
destruct(cache_slot_below_block pre ws bs item PreCache Placed)as(Bottom & Ceiling).
pose proof(live_cache_same pre en ws item PreCache Same De Be)as(hp1 & _ & _ & _ & BaseWs & Name & _).
assert(BaseLow:sourceBase<=w2n bs)by lia.
destruct(readable_paid_child_band pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws sys
input ctxt s0 k lower en mid ev rec tail root stack D U P Root AtEn Bottom Ceiling
Work (proj1 Work) Name Same De Be Clock BaseLow Tables Journal Keys Entry Dt Bt)as(Ready & Band).
assert(PlacedMid:cache_placed mid ws bs).
{ apply(cache_placed_slab pre mid ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Low Top;apply Band;lia. }
assert(Initial:destruct_layout_step s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(paid_layout_opening pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(paid_child_layout pre bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower en mid rec
D U P Root AtEn Before After SP (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt)as Last.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Good E)
as(w & q & list0 & P0 & G0 & F0 & C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid & CacheMid).
destruct(live_cache_unique pre ws item w q PreCache (proj1(proj2(Initial w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;exact(conj Work(conj PW(conj PlacedMid(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
Qed.
End ScanPaidStoragePush.
End Qz2617.

Module Qz2618.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz21c5 Qz2324 Qz22b1 Qz225b Qz225a Qz232e Qz21c1 Qz2433 Qz2432 Qz242d Qz25d9 Qz25d4 Qz223f Qz224f Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz1569 Qz436 Qze5 Qz22 Qzd57 Qz1192 Qz1cab Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz12f9 Qz50 Qz1a3 Qz5 Qz1d Qz1a2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem create_account_band ws input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->state_frame h=state_frame s ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
forall site args x p ls rt val z,calls_here site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->gas_cell x ev 112=gas_cell s ev 112 ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->setter_band x z ws bs.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work.
assert(Key:exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\readable_key bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(readable_create_argument h x ev bs tx msg fence first site args p ls rt Mh (proj1(proj1(proj1 Cell))) At Here Enter _ _).
2:{ unfold gas_cell;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(located_readable_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:lookup_key en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys en z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Addr Low End (proj1(proj1 Ix))).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End (proj1(proj1 Ix)) Work Floor Kp Kb Addr Run (N.le_trans _ _ _ Time T)).

Qed.
End Loss.
End Qz2618.

Module Qz2619.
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
Import Qz2378 Qz21c5 Qz237e Qz2618 Qz237d Qz2327 Qz2324 Qz235d Qz2579 Qz23c2 Qz2377 Qz2345 Qz1a44 Qz25ef Qz2100 Qz21b1 Qz21b3 Qz2316 Qz2388 Qz20fd Qz21c8 Qz225a Qz21c1 Qz2363 Qz235f Qz2447 Qz2433 Qz2430 Qz242d Qz2322 Qz232f Qz2248 Qz21c6 Qz2397 Qz25ee Qz25f6 Qz223f Qz2240 Qz224f Qz21c7 Qz1f41 Qz2387 Qz2398 Qz2157 Qz1843 Qzd62 Qzdb Qz3 Qz2f5 Qz1cad Qz1569 Qz437 Qz2da Qz13ce Qz1b19 Qz16f4 Qz436 Qz1bf Qz2b2 Qze5 Qz2e3 Qzd8a Qz473 Qz113c Qz22 Qz1ba9 Qzd57 Qz45b Qz1ad0 Qz1bed Qz1c94 Qz400 Qz1cab Qz45f Qz1f24 Qzf1e Qzf42 Qz191 Qz17 Qz2a3 Qzdfe Qz13a3 Qz944 Qz2ff Qz60f Qz1911 Qzef9 Qz31f Qz7e Qz50 Qz51 Qz1a3 Qz435 Qz5 Qz1d Qz9ec Qz162 Qz5f Qz4b Qz64.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context (ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n sponge_frontier<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+journal_bytes<=w2n tx).
Context (start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Local Abbreviation Has:=(fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma scan_fresh_creation_layout x z hp top:
fresh_output x z hp top ->Has x ->Has z.
Proof.
intros Out (ws & item & labels & Work & PW & Placed & Loc & Cache & Gap0 & Rows).
destruct(fresh_layout x z hp top bs pl rows n bo arr tx log buf msg fence first address lo labels ws item kb
Out Floor (proj1 Work) Before After Rows Cache)as(NewRows & NewCache).
exists ws,item,labels;refine(conj Work(conj PW(conj _(conj Loc(conj NewCache(conj Gap0 NewRows)))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & q & _ & _ & _ & (H & _ & _ & BT & TF & FM & MF & FH & _) & _).
pose proof(heap_fold x hp q (fresh_old _ _ _ _ Out) H)as Eq;subst q.
pose proof(proj1 Work);intros a L U;apply(fresh_low _ _ _ _ Out);lia.
Qed.

Theorem scan_creation_storage_buffers h early second:
mapped h ->output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
pair_rule (creation_cut early second) h (fun x=>
((copy_watch s x bs tx msg fence first ev rec watch /\
Has x /\setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
paid_tables bs pl rows n bo arr tx log buf msg fence first x /\target_cells s x ev msg) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words s x rec).
Proof.
intros M Steps;apply(pair_from_output _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit (((W & Lx & Rest) & Bg) & Rx) H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp (heap_next hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill (cut_discard_origin early second _ _ _ _ Visit) I H Max (Room _) Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(heap_fold x hp q H Q)as ->;exact Bound. }
destruct(fresh_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
exact(conj(conj(conj Wz(conj(scan_fresh_creation_layout _ _ _ _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.

Section ScanCreateStoragePrefix.
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_creation_storage_prefix input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(Qz235f.creation_cut early second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
Live ev rec watch pre /\record_words s pre rec /\
scan_storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.

pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
assert(Out:output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(address_frames_suffice s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor create_address_frame create2_address_frame).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start d frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity) At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(reached_keeps_key _ _ Cs frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(reached_keeps_key _ _ Cp frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as B.
unfold keccak_scratch_layout;rewrite A,B;exact Scratch.
}
pose proof(scan_creation_storage_buffers s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls))) Fr Gap Floor Before After start kb (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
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

set(a:=watch)in *.
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(scan_refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(checked_pair_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre (reached_root _ _) _ Run Flow).
2:{
split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(scan_storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x /\calls_here q f args).
{ destruct early;[exact(reached_cut_call ca_mark _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(account_message s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0) Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(readable_create_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).

apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
destruct Lx0 as(ws & item & items & Work & PW & Placed & Loc & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof I0 as((_ & ((_ & CC) & _) & _) & _).
pose proof Lz as((_ & ((Rz & Cz) & _) & _) & _).
destruct(live_cache_unique x ws item w q (proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0 (Rz rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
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

Qed.
End Loss.
End ScanCreateStoragePrefix.

Section ScanCreateStorageSetup.
Section Setup.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_creation_storage_setup input ctxt s0 k sys d lower h pre second r ev rec kb tail root stack l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(creation_prefix second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->current_chain s ev rec tail ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_launcher bs tx msg fence first s ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\upper_switch s pre ev rec /\
readable_launcher bs tx msg fence first pre /\
scan_storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap St
Nest Xs Chain Hp Hi LayoutTick Init Seed Old.
pose proof(proj1 Old ev (proj1 Chain))as Target.
destruct Init as(a0 & b0 & Linked).
pose proof(ex_intro _ a0(ex_intro _ b0 Linked):root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev)as Init.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->copy_clear ev rec' watch ->
handler_outside ev rec' watch ->cellP s ev rec' watch(memory s watch) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre /\
Qz2322.record_words s pre rec' /\scan_storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros rec' watch Gap' Cls Hand Cell.
exact(scan_creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow
Before After Buf Arena Fr Gap' (proj1 Cell) Cls Hand Cell LayoutTick Init Seed Target). }
destruct(creation_site s ev rec 112 Fr Gap (proj1 Xs) eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre & Keep & LayoutPre).
pose proof LivePre as(((Pres & Stack & _ & Slot) & (Data & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _).
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell s msg i).
{ intros i [<-|I];[exact Msg|].
refine(saved_handles s pre ev msg (proj2(proj2 Linked)) (proj2(proj2 New)) _ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up)) j ltac:(cbn;lia)). }
refine(conj LivePre(conj Keep(conj Up(conj _ LayoutPre)))).
refine(readable_local s pre ev rec tail root stack bs tx msg fence first
Chain Nest (proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack) _
(regions_to_reserved _ _ _ _ _ _ _ Pres) Handles (fun i I=>Keep i ltac:(lia)) Slot (fun _=>Marks) Old).
intros q ([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
Qed.
End Setup.
End ScanCreateStorageSetup.

Section ScanCreateStorageDispatch.
Definition scan_creation_storage_case (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->readable_target bs tx msg fence first s ev ->
log_between s ev rec ->
(exists tail root stack,current_chain s ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid y r ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
record_words s pre rec ->upper_switch s pre ev rec ->readable_launcher bs tx msg fence first pre ->Q pre ->
evaluate(gc_body,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
readable_sender_getter en mid ev bs tx msg fence first o ->
Q y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem scan_creation_storage_dispatch op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=240 \/op=245) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
scan_creation_storage_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) Old
Layout Good SP Next.
pose proof Old as(Target0 & Marks & _).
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
intros h y r LocalHit H Run Fl End.

assert(K:exists second,function_body(opcode_decl op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
pose proof(scan_creation_storage_setup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
destruct(creation_run h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as((((_ & St & _) & _) & _) & _ & _ & _ & Y).
split;[exact Y|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Read)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame y=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans (Throw ex Fail)(eq_trans Back (eq_sym Eq)))as Y.
split;[exact(scan_storage_layout_frame start pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Y LP)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(startup_stack_data pre y ev rec(f_equal (@memory_globals _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz64.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(scan_creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep (proj1 X) (Target0 ev E)
(log_between_packet _ _ _ (proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N)))) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _).
change(w2n hp<=scratchStart)in Hi.
exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End ScanCreateStorageDispatch.
End Qz2619.

Module Qz261a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2a0 Qz23f4 Qz2318 Qz23ef Qz21c6 Qz2a5 Qz253 Qz13ce Qze5 Qz4d Qz1c35 Qz17 Qz944 Qz47f Qz5 Qz1c3c.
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

Theorem collision_refund_path (s t:S) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_tail true,s)=(r,t) ->refund_path s t.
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
refine(refund_trans s u t _ (refund_trans u v t _ _)).
- refine(refund_scratch _ s u _ A _ (proj2(proj2(proj2(proj2(proj2(proj2 X))))))).
intros;rewrite(proj2(store_keeps_bindings _ _ _ _ A));reflexivity.
- refine(refund_scratch _ u v _ B _ (proj2(proj2(proj2(proj2(proj2(proj2 Y))))))).
intros k _;exact(full_globals_sound k _(preserves_key_sound k 3)(refund_if_charged)ltac:(vm_compute;reflexivity)u v None(proj1 Mu)B).
- refine(refund_stack _ v t ev rec 2 r reject_push_effect (mapped_preserved _ _ _ _ B Mu) Fr
(proj1(proj1(proj1 Y))) C _).
destruct Flow as[(val & ->)|(ex & ->)];[exact I|reflexivity].
Qed.
End Qz261a.

Module Qz261b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz232c Qz232b Qz2362 Qz235d Qz2318 Qz21c6 Qzdff Qz1cad Qz13ce Qze5 Qz1c39 Qz45f Qz17 Qzed6 Qz50 Qz5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma insufficient_refund_path (s t:S) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) -> (local_refund ev rec s t /\refund_path s t) \/creation_warming s t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(split_comparison _ _ _ M Flow Run)as[(u & last & Eq & Rej & Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s),
(f_equal (@memaddrs 64 _) Eq:memaddrs u=memaddrs s);exact M).
pose proof(refund_equal ev rec s u Eq St)as A.
assert(Check:checked_effects(effect_function stack_effect 1)gc_rej1=true)by(vm_compute;reflexivity).
assert(Fl:launch_flow r)by(destruct Flow as[(v & ->)|(v & ->)];[exact I|reflexivity]).
pose proof(refund_phrase_step ev rec Fr Gap _ u last 1 _ Check Mu(proj1(proj1 A)) Rej Fl)as B.
split.
- exact(refund_join ev rec s u t A(refund_join ev rec u last t B
(refund_equal ev rec last t Exit(proj1(proj1 B))))).
- exact(refund_trans s u t (refund_same s u Eq) (refund_trans u last t
(refund_stack _ u last ev rec 1 _ Check Mu Fr (proj1(proj1(proj1 A))) Rej Fl) (refund_same last t Exit))).
Qed.

Lemma creation_refund_path (u en mid t post last:S) ev rec r:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->launch_flow r ->
creation_outcome u en mid t r ->state_frame mid=state_frame last ->
local_refund ev rec post last ->refund_path post last ->
executing_stack_state t ev rec /\refund_path post t.
Proof.
intros M Fr Gap Flow Out E A Path.
split;[exact(proj1(proj1(creation_refund_exit u en mid t post last ev rec r M Fr Gap Flow Out E A)))|].
refine(refund_trans post last t Path _).
destruct Out as[(ex & _ & Run & Exit)|(val & w & Run & Tail & Exit)].
- exact(refund_same last t (eq_trans Exit E)).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in *.
pose proof(refund_equal ev rec last v E(proj1(proj1 A)))as B.
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Run M).
exact(refund_trans last v t (refund_same last v E) (refund_trans v w t
(refund_stack _ v w ev rec 1 _ started_tail_checked Mv Fr (proj1(proj1(proj1 B))) Tail Flow)
(refund_same w t Exit))).
Qed.
End Qz261b.

Module Qz261c.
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
Import Qz464 Qz21c5 Qz22b0 Qz225a Qz232e Qz25d9 Qz25d4 Qz1f41 Qzd62 Qz3 Qz1 Qz436 Qze5 Qz22 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz12f9 Qz51 Qz1a3 Qz1a51 Qzf0b Qz5 Qz1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Theorem resident_alive_band ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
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
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->Held en ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->setter_band en z ws bs.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work (owns & R & Own) Live Run.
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
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:runtime_tables_owning x bs tx msg fence first owns)
by(exact(runtime_tables_heap_frame en x _ _ _ _ _ _ R eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(address_queries x bs tx msg fence first target (ex_intro _ owns(conj Rx Own)) Al Read)as(Tk & Bk).
pose proof(reached_return_time _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(proj2(optional_band input ctxt s0 k sys x y _ lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B (N.le_trans _ _ _ Time T) Work Sponge target Tk Bk eq_refl Low End (proj1 Ix)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
intros q Lo Hi;transitivity(memory y q);[exact(f_equal (fun m=>m q)(f_equal fst Data))|exact(Keep q Lo Hi)].
Qed.
End Qz261c.

Module Qz261d.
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
Import alignment.
Import Qz1cb5 Qz21c5 Qz2331 Qz23a1 Qz232c Qz2344 Qz2342 Qz232b Qz232a Qz2330 Qz22b1 Qz2343 Qz2318 Qz21b1 Qz2316 Qz20fd Qz225b Qz225a Qz232e Qz244d Qz242d Qz2322 Qz21c6 Qz2340 Qz261c Qz25d9 Qz25ee Qz25f6 Qz25d4 Qz2157 Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13d6 Qz13ce Qz436 Qze5 Qz22 Qz1c32 Qzd57 Qz1192 Qz7 Qz17 Qzdfe Qzed4 Qz1aa7 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz51 Qz843 Qzf83 Qz1a3 Qz1a51 Qzf0b Qz5 Qz1d Qz64.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanCreationSenderStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_creation_sender_storage input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached Qz1d.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
state_frame pre=state_frame en ->Live ev rec a pre ->clear_step en x ev ->
reached gc_body en(function_body guestFn_get_account)g ->
has_word g(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
scan_storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
scan_storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_ & ((Rz & Cz) & _) & _) & _).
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
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block pre ws bs item (proj1 Cx) Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique pre ws item w q (proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0 (Rz rows0 Alive))))))).
apply(cache_placed_slab pre post ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
assert(High:w2n bs<=scratchStart).
{ destruct(proj1(proj1 Ix))as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi;lia. }
enough(Band:setter_band g z ws bs).
{ intros q0 Low0 High0;change(memory z q0=memory pre q0).
rewrite(Band q0 ltac:(lia) High0).
apply(proj2(proj2(proj2 Frame)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Addr Low End (proj1(proj1 Ix))).
+ assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct(created_key_reads g bs tx msg fence first target Key (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End (proj1(proj1 Ix)) Work Floor Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End ScanCreationSenderStorage.

Section ScanCreationWarmStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_creation_warm_storage (start x t:S) ev rec ca kb:
let a:=(ev+n2w 112)%w in
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word x(strlit "contract_address")ca ->
warm_relative_key x(load_table(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(warm_call,x)=(None,t) ->
scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros a M Fr Gap Cls Before After Key Safe ((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga) Write Layout.
destruct(creation_site x ev rec 112 Fr Gap (proj1(proj2 Wa)) eq_refl)as(_ & _ & _ & _ & Cell).
unfold warm_call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:Qz7e.entry_call x(strlit "warm_address")warm_args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
assert(Arg:has_word(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[warm_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look]. }
exact(scan_storage_layout_frame start z (set_locals (locals x)z) bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl
(scan_warm_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a warm_args p l sh _
M Fr Gap Cls Before After Lx Bf Ga Cell Enter Body I (ex_intro _ ca(conj Arg Safe)) Layout)).
Qed.
Definition scan_storage_warmed_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists u w final,
reached after_sender post gc_rest1 u /\state_frame u=state_frame post /\
evaluate(warm_call,u)=(None,w) /\reached after_sender post after_warm w /\
has_word w(strlit "contract_address")ca /\Live ev rec (ev+n2w 112)%w w /\
scan_storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb /\
record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,runtime_tables_owning w bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_warm,w)=(o,final) /\state_frame last=state_frame final.

Theorem scan_reach_warm_storage (start:S) kb (post last:S) ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word post(strlit "contract_address")ca ->warm_relative_key post(load_table(memory post)ev 168)ca ->
Live ev rec (ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24) ->
scan_storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_warming post last o ->scan_storage_warmed_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm.
destruct(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u & w & final & At & Eq & Call & Site & Kw & Lw & Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:has_word u(strlit "contract_address")ca)by(unfold has_word in Kw;rewrite (discard_call_locals _ _ _ _ Call) in Kw;exact Kw).
assert(SafeU:warm_relative_key u(load_table(memory u)ev 168)ca).
{ change(warm_relative_key(state_frame u)(load_table(memory(state_frame u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After (f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)L)as Lu.
exact(scan_creation_warm_storage start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call
(scan_storage_layout_frame start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)).
Qed.
End Loss.
End ScanCreationWarmStorage.

Section ScanCreationAliveStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition scan_storage_alive_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post after_alive v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
scan_storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_alive,v)=(o,final) /\state_frame last=state_frame final.

Theorem scan_reach_alive_storage input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
scan_storage_warmed_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
scan_storage_alive_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(u & w & fin & _ & _ & _ & At & Key & L & LayoutX & _ & High & (owns & R & Own) & Run & Exit).
destruct(run_alive w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(resident_alive input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as((more & Rz & Oz) & Lz & Keep).
exists v,final;refine(conj (reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block w ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique w ws item w0 q (proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:setter_band en z ws bs).
{ exact(resident_alive_band ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Order Addr Al Low Top Work
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read). }
change(scan_storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q (N.le_trans _ _ _ (executing_stack_floor s ev rec St) Q))).
- exists more;exact(conj(owning_state_frame z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End ScanCreationAliveStorage.

Section ScanCreationDeployStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma scan_gas_refund_path x z ev:frame_record ev ->gas_step x z ev ->refund_path x z.
Proof.
intros Fr (G & D & B & W).
refine(refund_memory x z(conj G(conj D(conj B _)))).
intros a A;apply W;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia].
Qed.

Definition scan_storage_deploy_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post deploy_site v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\scan_storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_site,v)=(o,final) /\state_frame last=state_frame final.

Theorem scan_reach_deploy_storage start kb post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
scan_storage_alive_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\scan_storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\local_refund ev rec v last /\refund_path v last) \/
scan_storage_deploy_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F (v & final & At & Key & L & Lv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(gas_cut ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self (fun _ _=>eq_refl) F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(gas_positions post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:local_refund ev rec v final).
{ refine(refund_fields_step ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
split;[|exact(refund_trans v final last (scan_gas_refund_path v final ev Fr (conj G(conj D(conj B W))))(refund_same final last Exit))].
exact(refund_join ev rec v final last Back(refund_equal ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(gas_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(scan_refund_storage start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (scan_gas_refund_path v u ev Fr Move) Lv)as StoredU.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End ScanCreationDeployStorage.
End Qz261d.

Module Qz261e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd6b Qz1cc4 Qz21c5 Qz234f Qz21b1 Qz225a Qz2357 Qz25d4 Qz1f41 Qz2356 Qz2157 Qzd62 Qz3 Qz1 Qz436 Qze5 Qzd57 Qzea5 Qz17 Qz60f Qz7e Qz9ff Qz2041 Qz1a3 Qzd6c Qz5 Qz67b Qz1d6a Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem root_paid_band ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_ws_storage_root_of)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
cache_prefix o ws item kb bs pl rows n bo arr tx log builder msg fence first ->
C en ->evaluate(function_body guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->
setter_band en z ws bs.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Source
(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga) Run.
destruct Layout as(w & q & items & Work & _ & Placed & _ & Original & _).
destruct(live_cache_unique o ws item w q (proj1 Source)(proj1 Original))as(-> & ->).
pose proof(cache_slot_below_block o ws bs item (proj1 Original)Placed)as(_ & Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(root_window input ctxt s0 k en z lower ws hp nib sp rec ret D (reached_trans _ _ _ _ _ _ Sys Visit)
U P ltac:(lia) H Al ltac:(lia) Front Now Below Run Low Cap Sp)as(stop & Out).
intros q L T;apply(window_low _ _ _ _ _ _ Out);[exact L|lia].
Qed.

Theorem deploy_mark_band ws (s t:state 64 HostMemory.HostMemory) key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->setter_band s t ws bs.
Proof.
intros M RM Q A Run Low End.
pose (O:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ (b=ws /\len=40)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;split;reflexivity).
pose proof(band_owns s ws bs pl rows n bo arr tx log builder msg fence first Low End RM)as Tables.
pose proof(proj2(deploy_mark_layout s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR) ws)as Keep.
intros q L H;apply Keep;split;[exact L|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz261e.

Module Qz261f.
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
Import Parameters.
Import SourceSemantics.
Import extra.
Import Qz23ee Qz21c5 Qz2344 Qz2342 Qz232b Qz22b0 Qz2354 Qz234d Qz261e Qz21b1 Qz2316 Qz23ef Qz20fd Qz225a Qz232e Qz242d Qz234b Qz25d9 Qz2358 Qz261d Qz25ee Qz25f6 Qz25d4 Qz235b Qz2157 Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qz436 Qze5 Qz22 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz51 Qzc2c Qz1a3 Qzf0b Qz5 Qz1d Qz64.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanDeployAccountStorage.
Definition scan_deploy_checks:=match function_body guestFn_account_deployable with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]scan_deploy_checks.
Proof. reflexivity. Qed.

Theorem scan_deploy_account_storage input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
scan_storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
scan_storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->
C en ->evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
exists x last,reached (function_body guestFn_account_deployable) en scan_deploy_checks x /\has_word x(strlit "addr")target /\
Held x /\C x /\scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(scan_deploy_checks,x)=(Some(panSem.Return ret),last) /\state_frame z=state_frame last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored (owns & R & Own) Live Run.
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
D Sys (reached_trans _ _ _ _ _ _ Visit ReadSite) U P Time Sponge Before After Fr Fit Clear (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Order eq_refl Al
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Le Get)
as((more & Rm & Om) & Lm & High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(owning_state_frame mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block en ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof Live as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique en ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries e bs tx msg fence first target
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Al (proj2(proj2 Ix)))as(Tk & Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(resident_getter_band input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top (proj1 Ix) Work Sponge Tk Bk eq_refl Get (N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
Qed.
End ScanDeployAccountStorage.

Section ScanDeployChecksStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition scan_storage_checked_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post scan_deploy_checks x /\has_word x(strlit "addr")ca /\
Live ev rec (ev+n2w 112)%w x /\scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell x ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) /\
evaluate(scan_deploy_checks,x)=(Some(panSem.Return v),exit) /\
state_frame z=state_frame exit /\reached after_sender post gc_t2 z /\
has_word z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem scan_reach_checks_storage input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
scan_storage_deploy_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
scan_storage_checked_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & Stored & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(scan_deploy_account_storage input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(scan_storage_layout_frame start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & StoredX & Keep & Rest & Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(gas_positions w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End ScanDeployChecksStorage.

Section ScanCollisionStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition scan_storage_collision_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\has_word z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec (ev+n2w 112)%w z /\scan_storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell z ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem scan_reach_collision_storage input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
scan_storage_checked_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
scan_storage_collision_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & Stored & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q0 & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q0 (proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec (ev+n2w 112)%w).
set(Hold:=fun u:S=>runtime_tables_owning u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\setter_band x u ws bs /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,state_frame b=state_frame a ->Ok a ->Ok b).
{ intros a b E (I & H & Band & Keep).
refine(conj (paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal (@memory_globals HostMemory.HostMemory)E)(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)I)
(conj (owning_state_frame a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj (fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Mx) Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & Bm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries m bs tx msg fence first ca (ex_intro _ owns(conj Rm Own)) Al (proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark) Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
pose proof(deploy_mark_band ws m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj (fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q))))).
destruct(Move y a Ea Oy)as(La & Ra & Ba & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) La Read)
as(Held & Hb & Lb).
pose proof(root_paid_band ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Cache La Read)as Bb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj (fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q)))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Bz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(gas_positions x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj (ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- pose proof Lz as((_ & ((R1 & C1) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia) High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End ScanCollisionStorage.

Section ScanCreationNonceStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition scan_storage_nonce_entry (start:S) kb (post last:S) ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\scan_storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell en ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem scan_reach_nonce_storage start kb (x z last:S) ls rt val addr ev rec ca o:
code x=guest_table ->
Qz7e.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
scan_storage_collision_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
scan_storage_nonce_entry start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Stored & Rec & Fields & (owns & R & Own) & Run & End).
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
pose proof(scan_refund_storage start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (scan_gas_refund_path p en ev Fr G) Stored)as Storage.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj Storage(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
End Loss.
End ScanCreationNonceStorage.
End Qz261f.

Module Qz2620.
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
Import Qz1cb5 Qz21c2 Qz1cc4 Qz21e4 Qz239f Qz23f4 Qz261a Qz21c5 Qz232b Qz2361 Qz2382 Qz235d Qz2384 Qz22b1 Qz2578 Qz2405 Qz261b Qz2386 Qz2565 Qz2566 Qz2437 Qz2345 Qz234a Qz1f40 Qz21b1 Qz2316 Qz2388 Qz23ef Qz23f2 Qz1d6f Qz20fd Qz225b Qz225a Qz232e Qz244d Qz244e Qz242d Qz1a59 Qz234b Qz25d9 Qz244c Qz2619 Qz261d Qz261f Qz25ee Qz25f6 Qz25d4 Qz1f1f Qz2608 Qz1f42 Qz2157 Qzd62 Qzdb Qz3 Qz1eb6 Qz1 Qz437 Qz13cd Qz13ce Qz16f4 Qz436 Qz1a85 Qz1bf Qz46 Qz2b2 Qze5 Qz2e3 Qzd8a Qz473 Qz22 Qz1baa Qzd57 Qz1192 Qz45b Qz1c94 Qz400 Qz45f Qz17 Qzdfe Qz13a3 Qz1aa7 Qz2ff Qz60f Qz1911 Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d6a Qz1181 Qz1d Qz9ec Qz2db Qz162 Qz64.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanNonceReadStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_storage_nonce_read input ctxt s0 k sys lower kb ev rec (x t:S) rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=function_body guestFn_increment_nonce in
reached Qz1d.entry_call start main sys ->reached main sys nonce x ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
mapped x ->has_word x(strlit "addr")addr ->readable_key bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(function_body guestFn_modify_state_commit)u /\has_word u(strlit "addr")addr /\
readable_key bs tx msg fence first u addr /\Live ev rec a u /\scan_storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L (owns & R & Own) Run.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(function_body guestFn_get_account)g ->
state_frame g=state_frame x ->has_word g(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\preserves_regions g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Key.
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Order Addr (proj1 Key) (proj2(proj2 Key)) Le Get)as(_ & Lz & High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg & St & _) & (_ & aa & ak & Linked) & (Ix & Fields & _) & _) & _).
destruct(created_key_reads g bs tx msg fence first addr Key (proj2(proj2(proj1 Ix))))as(Tk & Bk).
destruct(executing_scratch_ptr g ev rec St)as(sp & Sp & Low & Cap).
destruct(resident_setter_post input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia) Get)as(_ & _ & _ & _ & Preserve & _).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(paid_getter input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Order Addr KeyArg Le Get).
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
Lev Fr Gap Floor Before After start kb (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(owning_state_frame x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:readable_key bs tx msg fence first u addr).
{ apply(readable_key_keep z u _ _ _ _ _ addr Keep).
apply(readable_key_regions bs tx msg fence first g z addr Preserve).
exact(readable_key_keep x g _ _ _ _ _ addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode). }
assert(Ready:scan_storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
pose proof Finish as((_ & ((R1 & C1) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia) ltac:(lia)).
rewrite <-(f_equal memory E:memory g=memory x).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
enough(Band:setter_band g z ws bs)by exact(Band q0 ltac:(lia) High0).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get (N.le_trans _ _ _ Time T) Work Floor addr Kp Kb Addr Low Top (proj1(proj1 Ix))).
+ pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Held.
destruct(created_key_reads g bs tx msg fence first addr Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top (proj1(proj1 Ix)) Work Floor Kp Kb Addr Get (N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj (ex_intro _ more(conj (Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End ScanNonceReadStorage.

Section ScanNonceCommitStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_storage_nonce_commit input ctxt s0 k d kb ev rec (u t:S) v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_modify_state_commit)u ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped u ->has_word u(strlit "addr")addr ->readable_key bs tx msg fence first u addr ->
Live ev rec (ev+n2w 112)%w u ->
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_ & Stack & _) & ((Rows & Cache) & _) & ((Ix & _) & Fields & Links) & _) & _).
destruct Layout as(ws & item & L & Work & PW & Placed & LL & Cx & Sep & Seed).
destruct Stored as(w & q & items & _ & _ & Pu & _ & Cu & _).
destruct(live_cache_unique u ws item w q (proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(row_transfer_tables u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
pose proof At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Kind:separated_account_commit_key tx addr \/created_key u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct(transfer_early_commit u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Kind Run)as(_ & _ & _ & _ & _ & _ & Band).
assert(Step:forall w q labels,cache_placed s w bs ->
Qz1f1f.storage_cache_gap bs pl bo tx log msg fence labels q ->
Qz1a85.floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels ->
cache_prefix s w q kb bs pl rows n bo arr tx log builder msg fence first ->
Qz1a85.floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels /\
cache_prefix t w q kb bs pl rows n bo arr tx log builder msg fence first).
{ intros w q labels Pl Gap0 Rs Cs.
destruct(cache_slot_below_block s w bs q (proj1 Cs)Pl)as(Low & Top).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr labels w q kb
M0 (reached_trans _ _ _ _ _ _ Site Path) Low Top Gap0 Order High After
(conj RM(conj Index(conj Floor All))) K (Rows labels Rs)(Cache w q kb Cs) Arg Key Run). }
split;[|intros w q labels Pl G;exact(Step w q labels Pl (proj1 G))].
destruct(Step ws item L Placed Sep Seed Cx)as(Rt & Ct).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj LL(conj Ct(conj Sep Rt)))))).
apply(cache_placed_slab u t ws bs item kb pl rows n bo arr tx log builder msg fence first Cu Pu).
destruct(cache_slot_below_block s ws bs item (proj1 Cx)Placed)as(Low & Top).
intros a L1 H1;apply Band;lia.
Qed.
End Loss.
End ScanNonceCommitStorage.

Section ScanNonceStorageExit.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition scan_storage_nonce_exit (start:S) kb (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\
scan_storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem scan_reach_storage_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
scan_storage_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
exists hit,scan_storage_nonce_exit start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Stored & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(scan_storage_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)
as(u & t & v & At & A & KeyU & Lu & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(scan_storage_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) M0 KeyGap Order Before After Layout StoredU
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(StoredT & Step).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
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
split;[exact(scan_storage_layout_frame start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(Qz1d6f.operand_heap(state_frame t)(state_frame after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End ScanNonceStorageExit.

Section ScanCreationStorageWarm.
Definition scan_creation_open_case (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
creation_exit y r stop o ->reached(creation_body second)h (nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->executing_stack_state after ev rec ->
indexed_transfer_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
has_word after(strlit "sender_address")sender ->readable_key bs tx msg fence first after sender ->
has_word after(strlit "contract_address")ca ->created_key after bs tx msg fence first ca ->
log_between after ev rec ->gas_cell after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,current_chain after ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
Q after ->destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Q y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem scan_creation_storage_warm op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->scan_creation_open_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_creation_storage_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold scan_creation_storage_case.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs (tail & root & stack & Chain & Nest) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit).
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(scan_creation_sender_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP)as Fresh.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(insufficient_refund_path _ _ ev rec o Mp Fr Sep (proj1(proj2(proj1(proj1 LivePost)))) Flow Tail)as[(Refund & Steps)|Warm].
- assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St & Back).
split;[exact(scan_refund_storage start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Fresh)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(contract_allocation h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).
pose proof(scan_reach_alive_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(scan_reach_warm_storage s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey (Transfer ca Safe) LivePost Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Fresh Warm))as Alive.
destruct(scan_reach_deploy_storage s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & Sv & Rec & Handles & Reject & Path)|Deploy].
{ assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St & Back).
split;[exact(scan_refund_storage start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Sv)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold gas_cell in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:gas_cell pre pm0 32=gas_cell s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold gas_cell in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(scan_reach_checks_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(scan_reach_collision_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(scan_reach_nonce_storage s bs pl rows n bo arr tx log buf address msg fence first lo start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(scan_reach_storage_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site (reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)
as(hit & entry & after & stop & sender & LiveU & Band & Slots & Held & Tables & St & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(collision_refund after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(collision_refund_path after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y after stop ev rec r Me Fr Sep F Out (eq_trans Exit Final) Rf Pf)as(Sy & Back).
split;[exact(scan_refund_storage start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Stored)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log (BuilderKeyBuffer buf) RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(creation_exit_run _ _ _ _ _ _ _ Out Body (eq_trans Exit Final))
(reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA)) RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
+ intros l L;rewrite Hi,Slots,(Fields 88 (or_intror eq_refl))in L by lia;exact(log_between_switch _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(creation_sender_zero _ _ _ (proj1 Me) _ _ Caller).
* unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(transport_spill_links s after ev rec _ _ (proj2(proj2 Chain)) (proj1(nested_link_cells _ _ _ _ _ Nest)) _).
intros q0 ([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End ScanCreationStorageWarm.
End Qz2620.

Module Qz2621.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz239f Qz22b1 Qz2425 Qz2437 Qz2600 Qz2602 Qz23e2 Qz2603 Qz242d Qz1a59 Qz25d4 Qz260b Qzd62 Qzdb Qz3 Qz4ac Qz1247 Qz12c7 Qz13ae Qz436 Qz46 Qze5 Qzd8a Qz22 Qz2f0 Qz17 Qz946 Qz2ff Qz60f Qz1ec9 Qz19d Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Lemma creation_child_band ws sys input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_frame_start)entry ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
w2n sponge_frontier<=w2n ws ->FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws) ->
setter_band pre entry ws bs ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
Ready final /\setter_band pre final ws bs.
Proof.
intros D start U P Sys Main Floor Top Work Front World Band Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(paid_start_band pre bs pl rows n bo arr tx log builder msg fence first ws entry final child cr out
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
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
assert(Initial:setter_band pre p ws bs)by(intros q L H;rewrite(f_equal memory E:memory p=memory entry);exact(Band q L H)).
pose proof(transfer_switch_band ws sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main Pro) Floor Top Work Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as KeepBand.
refine(paid_prologue_band pre bs pl rows n bo arr tx log builder msg fence first ws input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ (conj Seed Initial) Body Flow Cut _
(paid_dispatch_band pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child ws D Visit Act Fr Low Front ltac:(rewrite G;exact World))).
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
split.
2:{ intros q L H;rewrite(KeepBand site s args b ls rt Reach Here Enter outcome t Call Good q L H);exact(Initial q L H). }
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qz2621.

Module Qz2622.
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
Import Qz239f Qz22b1 Qz2425 Qz2565 Qz2566 Qz2437 Qz2614 Qz2611 Qz23e2 Qz2610 Qz242d Qz1a59 Qz1f41 Qz2612 Qzd62 Qzdb Qz3 Qz4ac Qz1247 Qz12c7 Qz13ae Qz436 Qz46 Qze5 Qzd8a Qz22 Qzd57 Qz2f0 Qz17 Qz946 Qz2ff Qz60f Qz1ec9 Qz19d Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma creation_child_layout sys input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_frame_start)entry ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
Step final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(paid_start_layout origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry final child cr out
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
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(transfer_switch_layout origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main Pro) Layout Initial Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as KeepLayout.
refine(proj2(paid_prologue_layout pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first Before After input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ (conj Seed Initial) Body Flow Cut _
(paid_dispatch_layout pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first input ctxt s0 k p child D Visit Act Fr Low Front Layout Before After))).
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
split.
2:exact(KeepLayout site s args b ls rt Reach Here Enter outcome t Call Good).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qz2622.

Module Qz2623.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz22b1 Qz2405 Qz240a Qz23f7 Qz2408 Qz23ef Qz1a59 Qzdb Qz2b9 Qz3 Qz1 Qz13ce Qze5 Qzdf8 Qz17 Qz2ff Qz7e Qz50 Qz1a3 Qz1a51 Qz5 Qz1c8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_open_storage (a stop t:S) ev rec ca sender bs tx msg fence first o r:
mapped a ->creation_exit t r stop o ->evaluate(nonce_tail false,a)=(o,stop) ->
create_flow o ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
has_word a(strlit "sender_address")sender ->has_word a(strlit "contract_address")ca ->
created_key a bs tx msg fence first ca ->
exists sp fp m en fin child,
state_frame t=state_frame fin /\
((exists v w,child=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,child=Some(Exception(strlit "EvmErr")ex) /\r=child) /\
reached(nonce_tail false)a (function_body guestFn_start_child)en /\
create_flow child /\evaluate(function_body guestFn_start_child,en)=(child,fin) /\
has_word en(strlit "cm")m /\has_word en(strlit "kind")(n2w 2) /\
has_word en(strlit "contract_address")ca /\has_word en(strlit "child_mark")sp /\
has_word en(strlit "child_mem_mark")fp /\has_word en(strlit "out_start")(n2w 0) /\
has_word en(strlit "out_size")(n2w 0) /\scalar_locals en resume_args /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals a |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell en m 16=panSem.Word sender /\gas_cell en m 32=panSem.Word ca /\
gas_cell en m 152=gas_cell a ev 168 /\gas_cell en m 160=gas_cell a ev 176 /\
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory en q=memory a q) /\
created_key en bs tx msg fence first ca /\
FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp).
Proof.
intros Ma Return Run Flow Fr Gap Stack Sender Ca New.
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
pose proof(path_mapped _ _ _ _ Ma Next)as Msite.
destruct(creation_kind site last m sp fp ca o (proj1 Msite) Cm Ms Fs Cs Flow Tail)
as(en & fin & child & Into & Frame & Msg & Kind & Mark0 & Mem0 & Start & Size & Contract & Scalar & Call & Back & Result).
exists sp,fp,m,en,fin,child.
destruct(Return fin child (eq_trans End(eq_trans Exit Back)) Result)as(Final & Outcome).
refine(conj Final(conj Outcome(conj (reached_trans _ _ _ _ _ _ Next Into)(conj _ _)))).
{ destruct Result as[(_ & V)|(ex & -> & ->)];[now left|right;now exists ex]. }
refine(conj Call(conj Msg(conj Kind(conj Contract(conj Mark0(conj Mem0(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
unfold gas_cell;rewrite (f_equal memory Frame:memory en=memory site),(f_equal globals Frame:globals en=globals site).
refine(conj Gl(conj From(conj To(conj A(conj B(conj Outside(conj _(conj Sp Fp)))))))).
refine(created_key_keep site en bs tx msg fence first ca (preserve_reservations_frame site en _ _ _ _ _ Frame) _).
refine(created_key_keep a site bs tx msg fence first ca _ New).
intros owns R.
refine(runtime_tables_heap_frame a site bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Qz2623.

Module Qz2624.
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
Import Qz1ef2 Qz1cc4 Qz22b1 Qz2401 Qz25ad Qz2579 Qz2345 Qz23f2 Qz2222 Qz1a59 Qz25d9 Qz25d4 Qz1d6e Qz1f1f Qz2608 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qz1bf Qz22 Qz1176 Qz1baa Qzd57 Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz12f9 Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).

Theorem creation_nonce_band input ctxt initial k sys d (s t:S) ca lower ws item kb L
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
setter_band s t ws bs.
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
pose proof Ru as(prior & (rn & _ & _ & (ptr & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof New as(R & Index & Ord1 & All).
destruct(transfer_early_commit u last bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ M At) R Index Ord1 All Order K Before After J Cap A
(or_intror(created_key_keep s u _ _ _ _ _ _ Pass Key)) Body)as(_ & _ & _ & _ & _ & _ & Early).
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Key)as Kg.
destruct(created_key_reads g bs tx msg fence first ca Kg (proj1(proj2 Tg)))as(Tk & Bk).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
pose proof(resident_getter_band input ctxt initial k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first ca val
D M0 Sys (reached_trans _ _ _ _ _ _ Sub Visit) U P Base Span (proj1 Tg) Work Floor Tk Bk Arg Get ltac:(lia))as Band.
destruct Live as(p & _ & _ & _ & Hp & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Fresh)as Hp0.
unfold heap_ptr_at in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as <-.
intros a Low Top.
rewrite (f_equal memory End:memory t=memory last),Early by lia.
rewrite(fresh_low _ _ _ _ Fresh a ltac:(pose proof(proj1 Work);lia) ltac:(lia)).
rewrite(Band a Low Top),(f_equal memory E:memory g=memory s);reflexivity.
Qed.
End Qz2624.

Module Qz2625.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qz993 Qz2a0 Qz22b1 Qz1a59 Qz23fc Qzdb Qz3 Qz1 Qz17 Qz50 Qz51 Qz67b Qz1181 Qz9fd Qz6b0 Qz162 Qzd66 Qz889 Qze1d Qz8c.
Open Scope N_scope.

Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem resident_mark_early {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
created_key s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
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
intros a Low High.
change(memory(state_frame mid)a=memory(state_frame s)a).
rewrite Exit,<-Entry.
refine(Frame (n2w 88)(w2n bs+80-88)a _ _).
- left;left;right;right;right;right;right;split;reflexivity.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz2625.

Module Qz2626.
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
Import Qz1ef2 Qz1cc4 Qz2624 Qz22b1 Qz2578 Qz25ac Qz2404 Qz2625 Qz25ae Qz2414 Qz2451 Qz2416 Qz25d4 Qz1d6e Qz1f1f Qz1f41 Qz2606 Qzd62 Qz3 Qz436 Qz1a85 Qz1bf Qz22 Qz1baa Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem trace_storage_layout input ctxt initial k sys d (s z:S) ca lower ws item kb L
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
Rows z /\Cache z /\setter_band s z ws bs.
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
destruct(Frame f z F Rf Cf)as(Rz & Cz).
refine(conj Rz(conj Cz _)).
pose proof Ra as(prior & (rn & _ & _ & (ptr & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof Ta as(R & Index & Ord & All).
destruct(returning_indexed_storage_clear_with_early a b bs pl rows n bo arr tx log builder msg fence first ret
Ma R Index Ord All Order K Before After J Cap Done)as(_ & _ & _ & _ & _ & Clear).
pose proof(resident_mark_early c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as Marked.
pose proof(creation_nonce_band input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock (path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De)) Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run)as Nonce.
intros q Low Top.
rewrite(f_equal memory F:memory z=memory f),(Nonce q Low Top),(f_equal memory E:memory e=memory v).
rewrite(Marked q ltac:(lia) Top),(f_equal memory B:memory c=memory b),(Clear q ltac:(lia)),(f_equal memory A:memory a=memory s);reflexivity.
Qed.
End Qz2626.

Module Qz2627.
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
Import Qz1ef2 Qz1ef1 Qz1cc4 Qz239f Qz22b1 Qz2621 Qz2622 Qz23fa Qz241d Qz242a Qz241e Qz241f Qz2623 Qz241c Qz240c Qz2414 Qz2626 Qz25b5 Qz2565 Qz2566 Qz2437 Qz1f40 Qz21b1 Qz21b3 Qz2388 Qz20fd Qz260e Qz2451 Qz242d Qz1a59 Qz25ee Qz2620 Qz25d4 Qz1d6e Qz1f1f Qz21ae Qz260d Qz2157 Qzd62 Qzdb Qz2b9 Qz3 Qz2f5 Qz1 Qz13ce Qz436 Qz1a85 Qz1bf Qz46 Qz2b2 Qze5 Qzdf8 Qz2e3 Qz1cb1 Qzd57 Qz17 Qzdfe Qz13a3 Qzdc8 Qz2ff Qz60f Qz1911 Qzf5b Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz1a51 Qz5 Qz1d6a Qz1181 Qz1d Qz9ec Qz162 Qz1c8 Qz5f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanCreationGuardStorage.
Theorem scan_guard_storage input ctxt initial k sys d (s a en z t:S) ca lower kb m (fp:word 64) root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)en ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
scan_storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
reached root a site en ->globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->state_frame t=state_frame z ->
scan_storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->
scan_storage_layout boot t bs pl rows n bo arr tx log buf address msg fence first lo kb /\Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall ws item L,cache_placed a ws bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
floored_rows a bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
cache_prefix a ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\cache_placed t ws bs).
{ intros ws item L Placed Gap Ra Ca.
pose proof Stored as(w & q & _ & Work & _ & _ & _ & C & _).
destruct(live_cache_unique a ws item w q (proj1 Ca)(proj1 C))as(-> & ->).
destruct(cache_slot_below_block a ws bs item(proj1 Ca)Placed)as(Base & Span).
pose proof(reached_domain _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(trace_storage_layout input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(storage_layout_frame boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout))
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
- destruct Result as(Rz & Cz & Band).
refine(conj(rows_frame_step z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rz)
(conj(cache_frame_eq z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Cz)_)).
apply(cache_placed_slab a t ws bs item kb pl rows n bo arr tx log builder msg fence first Ca Placed).
pose proof Ca as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q Bottom Top;rewrite(f_equal memory End:memory t=memory z),(Band q ltac:(lia) Top);apply Outside;lia. }
split.
- destruct Stored as(ws & item & L & Work & PW & Placed & LL & C & Gap & Rows).
destruct(Move ws item L Placed Gap Rows C)as(Rt & Ct & Pt).
exists ws,item,L;exact(conj Work(conj PW(conj Pt(conj LL(conj Ct(conj Gap Rt)))))).
- intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Ra & Ca).
pose proof Stored as(w & q & _ & _ & _ & Pa & _ & C & _).
destruct(live_cache_unique a ws item w q (proj1 Ca)(proj1 C))as(-> & ->).
destruct(Move ws item L Pa (proj1 Gap) Ra Ca)as(Rt & Ct & _);exact(conj Rt Ct).
Qed.
End ScanCreationGuardStorage.

Section ScanCreationGuardDispatch.
Definition scan_creation_launch_case (start s:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall (a z last:S) ev rec ca sender sp m v,
reached frame_dispatch_call s open_target z /\evaluate(open_target,z)=(Some(panSem.Return v),last) /\
mapped z /\frame_record ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
empty_word z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\has_word z(strlit "child_mark")sp /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\
gas_cell z m 16=panSem.Word sender /\gas_cell z m 32=panSem.Word ca /\
indexed_transfer_tables z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
readable_key bs tx msg fence first z sender /\created_key z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\executing_stack_state a ev rec /\executing_stack_state z ev rec /\
log_between a ev rec /\gas_cell a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail)) /\
scan_storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start last bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem scan_creation_open_guard op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->scan_creation_launch_case start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_creation_open_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold scan_creation_open_case.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(creation_open_storage a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(creation_trace_run en fin m ca child (proj1 Me) Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(scan_guard_storage input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step)as(Sz & Dz).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
destruct(creation_depth en z last m child (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(scan_storage_layout_frame start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Sz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(executing_stack_data z y ev rec (f_equal (@memory_globals _) E) Ready))))). }
split;[|intros;destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];congruence].
refine(scan_storage_layout_frame start last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (eq_trans Back Exit) _).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I Hv;unfold has_word;rewrite(proj2 Loc)by auto;exact Hv. }
apply(Next a z last ev rec ca sender sp m v).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key [<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Contract]|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(readable_key_keep a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End ScanCreationGuardDispatch.

Section ScanCreationLaunchStorage.
Local Transparent guest_table guestAst evaluate.
Lemma scan_creation_open_global_check:forallb(fun k=>forallb(Qz2f5.entry_ok k opening_calls)(functions guestAst) &&
Qz2f5.keeps_key k opening_calls (function_body guestFn_frame_open))storage_globals=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst guest_table.
Theorem scan_creation_launch_storage input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
driver_stack_placed s ->scan_creation_launch_case boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good (parent & pr & _ & _ & _ & E0 & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(reached_return_time _ _ _ _ Dispatch))as Time.
unfold scan_creation_launch_case.
intros a z last ev rec ca sender sp m v (Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_start_site frame_dispatch_call s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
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
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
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
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender (proj1 Sw) Sender). }
assert(Keys:forall key,In key storage_globals ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)scan_creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:destruct_layout_step s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(world_step s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H (Hp hp H) Al
(conj(N.le_refl _)Lim) (eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
pose proof(creation_child_layout z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Before After Front (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(Last:destruct_layout_step s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(reached_domain _ _ _ _ At);exact(reached_domain _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo boot parent kb (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Good E0)
as(w & q & list0 & P0 & G0 & F0 & C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid & CacheMid).
destruct Stored as(ws & item & L & Work & PW & Placed & Loc & Prefix & _).
destruct(live_cache_unique z ws item w q (proj1 Prefix) (proj1(proj2(Prior w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;refine(conj Work(conj PW(conj _(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
apply(cache_placed_slab z last ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
destruct(cache_slot_below_block z ws bs item(proj1 Prefix)Placed)as(Bot & Top).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite Keys by(cbn[storage_globals List.In];auto 8).
destruct Prefix as((_ & _ & _ & _ & _ & N0 & _) & _);exact N0. }
assert(Band0:setter_band z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1 & old1 & fresh1 & warm1 & _ & _ & Lim1 & BT & TF & FM & MF & FH & _).
change(w2n hp1<=scratchStart)in Lim1;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Bot Top Work (proj1 Work) Name Band0 Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke)as(_ & Band).
intros q I Jq;rewrite(f_equal fst End:memory last=memory final);apply Band;lia.
Qed.
End ScanCreationLaunchStorage.
End Qz2627.

Module Qz2628.
Import Qz1a6b Qz1911 Qz21b4 Qz25ea Qz25ec Qz25ee Qz25fc Qz2617 Qz2619 Qz2620 Qz2627 Qz2100 Qz1a45 Qz1a44 Qz2430 Qz21b3 Qz20fe Qz20b5 Qz21ae Qz1c2 Qz1bf Qz1c6 Qzd8a Qz1979.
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

Lemma scan_packet_step input ctxt s0 k sys lower (x y:S):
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
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Valid x ->Layout y ->Boundary y ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<clock x ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo lower ->
past_meter head lower ->G y ->packet_clear x packet ->~cache_step x y pl bs msg ->packet_clear y packet.
Proof.
intros main Root Path U P Time KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit DispatchOrder Len Fit B80 AfterLog Addr Pr On Step Again Vx Ly By Low Pl Bo Lt Past Credit Gy Clear NoCache.
destruct(scan_launch_only start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
input ctxt s0 k sys lower x y Root Path U P Time KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit DispatchOrder Len Fit B80 AfterLog Addr Pr On Step Again Vx Ly By Low Pl Bo NoCache)
as(pc & op & b & Pc & Fetch & Price & Kind & Site & LogDispatchBody & End).
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct Vx as(Lx & Gx & GoodX & (_ & _ & Joint) & ReadX & _).
assert(AtHead:layout_funding start head a lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists lower,x;exact(conj(N.le_refl _)(conj Pr(conj On(conj Lt(conj eq_refl(conj Past Credit)))))). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a eq_refl Gx)as Ga.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y b (eq_sym End) Gy)as Gb.
pose proof(scan_storage_layout_frame start x a bs pl rows n bo arr tx log buf address msg fence first lo kb B80 AfterLog eq_refl
(scan_layout_intro start x bs pl rows n bo arr tx log buf address msg fence first packet kb Lx Clear))as Ca.
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x a eq_refl GoodX)as GoodA.
pose proof(readable_same bs tx msg fence first x a eq_refl ReadX)as ReadA.
pose proof(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) a eq_refl Joint)as JointA.
assert(Placed:driver_stack_placed a).
{ destruct JointA as(_ & (ev & rec & _ & _ & Fr & L & Gap & St & _) & _).
exists ev,rec;exact(conj Fr(conj L(conj Gap St))). }
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Inside.
pose proof(reached_trans _ _ _ _ _ _ Inside Site)as LogDispatchSite.
apply(scan_layout_clear start y bs pl rows n bo arr tx log buf address msg fence first packet kb).
apply(scan_storage_layout_frame start b y bs pl rows n bo arr tx log buf address msg fence first lo kb B80 AfterLog End).
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
subst start.
destruct(classic(w2n op=244 \/w2n op=250))as[QuietOp|NotQuiet].
{ destruct(proj1(proj1 Gb))as(stopB & _ & _ & _ & HpB & AlB & LimB & _).
exact(scan_quiet_storage_closed (w2n op) input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz437.declaration_base guestAst _ s0 D) U P Root
Path LogDispatchSite
Time AtHead Sponge KeyGap QuietOp Fetch LogDispatchBody AfterLog B80 JointA (proj1(proj2 Ga)) ReadA Ca SP (ex_intro _ stopB(conj HpB(conj AlB LimB)))). }
destruct(classic(w2n op=241 \/w2n op=242))as[PaidOp|NotPaid].
{ exact(scan_paid_storage_closed (w2n op) input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz437.declaration_base guestAst _ s0 D) U P Root
Path LogDispatchSite
Time AtHead Sponge KeyGap PaidOp Fetch LogDispatchBody AfterLog B80 JointA (proj1(proj2 Ga)) ReadA Ca GoodA SP). }
enough(Cases:w2n op=240 \/w2n op=245).
{ refine(scan_creation_storage_dispatch (w2n op) input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz437.declaration_base guestAst _ s0 D) U P Root
Path LogDispatchSite
Time AtHead Sponge KeyGap Cases Fetch LogDispatchBody AfterLog B80 JointA (proj1(proj2 Ga)) ReadA Ca GoodA SP _).
refine(scan_creation_storage_warm (w2n op) input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart U P Root (reached_trans _ _ _ _ _ _ Path LogDispatchSite)
Time Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
refine(scan_creation_open_guard (w2n op) input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart U P Root (reached_trans _ _ _ _ _ _ Path LogDispatchSite)
Time Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
exact(scan_creation_launch_storage input ctxt s0 k sys a lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D U P Root (reached_trans _ _ _ _ _ _ Path LogDispatchSite)
Time Sponge SP B80 AfterLog Ca GoodA Placed). }
lia.
Qed.
End Cleanup.
End Qz2628.

Module Qz2629.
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
Import Qz20dc Qz1f40 Qzc62 Qz3 Qz2f5 Qza00 Qz1 Qz2f4 Qz12fd Qz31c Qzc6d Qz12fe Qz431 Qz60f Qz384 Qz9e5 Qz19d Qz7e Qz12f9 Qzea6 Qz12fa Qzc76 Qz5 Qz9fd Qz1d Qz9ed Qza01 Qz162 Qz1a2 Qz4b Qzc31.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.


Theorem constructor_cache_placement input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists out hp ws bs item,reached Qz1d.entry_call start constructor_tail out /\
reached constructor_tail out (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at out hp /\w2n hp<=w2n heap_limit /\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache out hp ws item /\sponge_block_table out hp /\
cache_placed out ws bs /\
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
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup)as -> end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) payload_header_body
(set_locals ls(dec_clock h)) (function_body guestFn_process_unchecked_system_transaction)
sys C (proj2 header_excludes_system) Tail)as No;discriminate No.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;
destruct E as(vs & Args & Lookup & _) end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_ && _)%bool in Lookup;
[injection Lookup as PC Binds Res;subst;try clear Res|discriminate Lookup].
lazymatch goal with Run:evaluate(payload_header_body,?entry)=(Some(panSem.Return ?rv),?fin) |- _=>
set(en:=entry)in *;set(ret:=rv)in *;set(last:=fin)in *;rename Run into Main
end.
assert(At:reached Qz1d.entry_call start payload_header_body en)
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
* split.
{ destruct(header_cache_placement input ctxt s0 k h D Site ws bs (proj1 Cache) Bs)as(l & r & Min & Placed).
exists l,r;split;[exact Min|].
pose proof Cache as(_ & (_ & Slot) & _ & Gap & _).
pose proof(Older (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Space.
apply(cache_bounded_frame h out ws bs l r (table_address item) Placed Slot Gap).
intros a LowA HighA;exact(Keep a ltac:(lia) ltac:(lia)). }
exists lo,hi;split;[exact(conj Low High)|split;[exact Graph|]].
assert(WsFit:w2n ws+8<=w2n hdr).
{ pose proof Cache as(_ & _ & _ & Record & _).
pose proof(Older (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Space;lia. }
destruct(evaluate_invariants _ _ _ _ Main)as(Domain & _ & Endian & _).
change(registered_witness_layout start last ws lo hi).
exact(registered_witness_layout_frame start en last ws lo hi Registry Domain Endian
(Keep ws RegistryCeiling WsFit) (fun a Low High=>Keep a Low ltac:(lia))).
Qed.
End Qz2629.

Module Qz262a.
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
Import Qzc2d Qzc98 Qz2a0 Qz2629 Qz20dc Qz1f40 Qzc62 Qz3 Qz2f5 Qza00 Qz437 Qz2f4 Qzdf8 Qz22 Qz99a Qz12fe Qz12ff Qz431 Qz17 Qz2ff Qz60f Qz9e5 Qz19d Qz7e Qz12f9 Qzea6 Qz5 Qz9fd Qz1d Qz9ed Qz9ae Qzca3 Qzca2 Qz162 Qzc95 Qz5f Qz4b Qzc31.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.


Lemma placed_cache_frame {F}(s t:state 64 F)hp ws bs item:
witness_storage_cache s hp ws item ->cache_placed s ws bs ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
cache_placed t ws bs.
Proof.
intros(_ & (_ & Slot) & _ & Gap & Ready)(lo & hi & Min & Placed) Keep.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t ws bs lo hi (table_address item) Placed Slot Gap).
pose proof(proj2(instance_span s hp item (table_address item)88 Ready (or_introl(conj eq_refl eq_refl))))as Space.
intros a L U;apply Keep;lia.
Qed.
Local Example constructor_hash_shape :
Qza00.constructor_tail=Seq Skip block_hash_allocation.
Proof. vm_compute;reflexivity. Qed.

Local Lemma constructor_route_after_skip {F}(s sys:state 64 F):
reached Qza00.constructor_tail s (function_body guestFn_process_unchecked_system_transaction)sys ->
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


Theorem placed_cache_at_versioned input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists t hp ws bs item,reached Qz1d.entry_call start vvh_site t /\
reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\heap_ptr_at t hp /\w2n hp<=w2n heap_limit /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache t hp ws item /\sponge_block_table t hp /\
cache_placed t ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest t ws bs lo hi /\registered_witness_layout start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(constructor_cache_placement input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(out & hp & ws & bs & item & Ctor & Desc & H & Max & Bs & Older & Workspace & Cache & Read & Placed & lo & hi & SourceLow & Forest & Registry).
assert(At:reached Qz1d.entry_call start block_hash_allocation out).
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
+ split.
{ apply(placed_cache_frame out t hp ws bs item Cache Placed).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B]. }
exists lo,hi;split;[exact SourceLow|split].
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

Theorem placed_cache_at_validation input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists t hp ws bs item,reached Qz1d.entry_call start validation_site t /\
reached validation_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\heap_ptr_at t hp /\w2n hp<=w2n heap_limit /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache t hp ws item /\sponge_block_table t hp /\
cache_placed t ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest t ws bs lo hi /\registered_witness_layout start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(placed_cache_at_versioned input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(b & hp & ws & bs & item & Vvh & End & Ab & H & Max & Bs & Older & Workspace & Cache & Read & Placed & lo & hi & SourceLow & Forest & Registry).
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
+ split.
{ apply(placed_cache_frame b t hp ws bs item Cache Placed).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B]. }
exists lo,hi;split;[exact SourceLow|split].
* refine(block_witness_forest_frame b t ws bs hp lo hi Forest H
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(registered_witness_layout_frame start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
End Qz262a.

Module Qz262b.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2a0 Qz1f40 Qz262a Qzc62 Qz3 Qz437 Qz2f4 Qz22 Qzcab Qz12fe Qz431 Qz5eb Qz17 Qz2ff Qz60f Qz12f8 Qz7e Qz12f9 Qzea6 Qz5 Qz9fd Qz1d Qz9ed Qz9b4 Qza01 Qz162 Qz1a2 Qz1300 Qzccd Qz8c Qz4b Qzc31.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example validation_digit_observer:
digit_observer_checked(before_call "validate_header")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example validation_digit_mark:before_call "validate_header" validation_site=true.
Proof. vm_compute;reflexivity. Qed.


Theorem placed_cache_at_environment input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists out hp ws bs item,reached Qz1d.entry_call start environment_setup out /\
reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at out hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache out hp ws item /\ sponge_block_table out hp /\
cache_placed out ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest out ws bs lo hi /\registered_witness_layout start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(declaration_base _ _ _ D)as Base.
destruct(placed_cache_at_validation input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & (h & fp & sp & P & O) & H & Max & Bs & Older & Workspace & Cache & Tab & Placed & lo & hi & SourceLow & Forest & Registry).
unfold heap_ptr_at in H;rewrite(proj1 P)in H;injection H as <-.
destruct(reached_digit_workspace start s (before_call "validate_header") validation_site M Base
(declared_workspace_zero _ _ D) validation_digit_observer validation_digit_mark Visit)
as(digits & DigitOrigin & W & _).
pose proof Workspace as(Sponge & _ & (d & Orig & Below) & _).
unfold heap_ptr_at in Orig,DigitOrigin.
pose proof(eq_trans(eq_sym DigitOrigin)Orig)as SameDigits;injection SameDigits as <-.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M Base Visit)as Scratch.
change(reached(Seq validation_call environment_setup)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) validation_call _ _ sys
(proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,s)=(None,_) |- _=>pose proof E as Normal;
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Run & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=
Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached Qz1d.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|]].
exact(returned_discard_has_clock _ _ _ _ Normal). }
pose proof(validator_division_frame start en digits M At W)as Writes.
destruct(returning_validation_keeps_witness_cache en mid _ fp sp digits ws bs item lo hi rv
Ms P O Scratch Sponge Below Bs Older Cache Tab Forest Writes Run)
as(stop & Ptr & Grow & Limit & Record & Own & Read & Graph & Keep).
exists(set_locals(locals s)mid),stop,ws,bs,item.
split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[exact Record|split;[exact Older|split;[exact Workspace|]]]]].
split;[exact Own|split;[exact Read|]].

pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
pose proof(proj1 Registry)as SpongeHi.
pose proof(proj1(proj2(proj2 Registry)) digits DigitOrigin)as DigitsHi.
split.
{ apply(placed_cache_frame s mid _ ws bs item Cache Placed).
intros a L U;apply Keep;lia. }
exists lo,hi;split;[exact SourceLow|split;[exact Graph|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
change(registered_witness_layout start mid ws lo hi).
refine(registered_witness_layout_frame start en mid ws lo hi Registry Domain Byte _ _).
{ apply Keep;lia. }
intros a Low High;apply Keep;lia.
Qed.
End Qz262b.

Module Qz262c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2a0 Qz1f40 Qz262b Qz262a Qz2c8 Qz1c7 Qzc62 Qz3 Qz2f5 Qz516 Qz437 Qzccf Qzc83 Qz2f4 Qzdf8 Qz356 Qz248 Qz22 Qz31c Qz12fe Qz12ff Qz431 Qz511 Qz4bf Qz17 Qz2ff Qz60f Qz9e5 Qz19d Qz7e Qz12f9 Qz40a Qzea6 Qz1a3 Qz5 Qz9fd Qz1d Qz9ed Qz9ae Qza01 Qz162 Qz1a2 Qzc86 Qz4b Qzc31.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example environment_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init (before_mark(before_call "execute_block")environment_setup)=true.
Proof. vm_compute;reflexivity. Qed.


Theorem placed_cache_at_execute_suffix input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists t hp ws bs item,reached Qz1d.entry_call start execute_suffix t /\
reached execute_suffix t (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at t hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache t hp ws item /\ sponge_block_table t hp /\
cache_placed t ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest t ws bs lo hi /\registered_witness_layout start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(declaration_base _ _ _ D)as Base.
destruct(placed_cache_at_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Tab & Placed & lo & hi & SourceLow & Forest & Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(environment_arenas start s lower M Base Prior Saved Visit
ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as(h & fp & sp & P & O).
unfold heap_ptr_at in H;rewrite(proj1 P)in H;injection H as <-.
destruct(environment_crosses_execute _ s sys (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Check & _).
destruct(before_mark_state _ _ _ _ _
(lexical_prefix _ _ _ _ _ _ _ U Check (proj1 Ms) Path))as(last & Run & Mg).
pose proof(f_equal snd Mg : globals last=globals t)as G.
pose proof(f_equal fst Mg : memory last=memory t)as Data.
assert(Credit:allocated_through(w2n h)(globals t)).
{ rewrite <-G;refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _)
(before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I).
- vm_compute;reflexivity.
- exists h;exact(conj(proj1 P)(conj(N.le_refl _)Max)). }
destruct Credit as(stop & Ptr & Grow & Limit).
assert(WsKeep:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ rewrite <-G;exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (_,s)(proj1 Ms)
environment_keeps_witness_pointer _ _ Run). }
assert(BsKeep:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite <-G;exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (before_mark(before_call "execute_block")environment_setup,s)(proj1 Ms)
eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;rewrite <-Data;exact(before_execute_words s last h fp sp Ms P O Run a Low). }
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ At)as Byte.
exists t,stop,ws,bs,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- exact(witness_cache_word_frame s t h stop ws item Cache Grow Dom Byte WsKeep (fun a _ Low=>Keep a Low)).
- split.
+ exact(sponge_block_table_frame s t h stop Tab Grow BsKeep Dom (fun a _ Low=>Keep a Low)).
+ split;[exact(placed_cache_frame s t h ws bs item Cache Placed (fun a _ Low=>Keep a Low))|].
exists lo,hi;split;[exact SourceLow|split].
* exact(block_witness_forest_frame s t ws bs h lo hi Forest (proj1 P)
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep (fun a _ Low=>Keep a Low)).
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
exact(registered_witness_layout_frame start s t ws lo hi Registry Dom Byte
(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.

Theorem placed_cache_at_execute_body input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists en hp ws bs item,reached Qz1d.entry_call start block_body en /\
reached block_body en (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at en hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache en hp ws item /\ sponge_block_table en hp /\
cache_placed en ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest en ws bs lo hi /\registered_witness_layout start en ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
destruct(placed_cache_at_execute_suffix input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & Facts).
assert(Cs:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(p & en & Call & Rest)];[discriminate Bad|].
inversion Call;subst;match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hp,ws,bs,item;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|].
exact(conj Rest Facts).
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys
(child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qz262c.

Module Qz262d.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz262c Qz1f40 Qz262a Qzcd3 Qz29d Qzcd2 Qzcd5 Qz1c7 Qzc62 Qz3 Qz2f5 Qz437 Qz2f4 Qzdf8 Qz22 Qz31c Qz12fe Qz12ff Qz431 Qz4bf Qz17 Qzd49 Qz2ff Qz60f Qz62f Qz7e Qz12f9 Qz40a Qzea6 Qz1a3 Qz5 Qz9fd Qz1d Qz9ed Qz9ae Qza01 Qz162 Qzd48 Qz5f Qz4b Qzc31.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example execute_block_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init block_body=true.
Proof. vm_compute;reflexivity. Qed.


Theorem placed_cache_at_builder input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists b hp ws bs bo item,reached Qz1d.entry_call start bal_initialization_site b /\
reached bal_initialization_site b (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at b hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,instance_segments item p len ->w2n p+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache b hp ws item /\ block_output_layout b bo bo /\
cache_placed b ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest b ws bs lo hi /\registered_witness_layout start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(declaration_base _ _ _ D)as Base.
destruct(placed_cache_at_execute_body input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(en & hp & ws & bs & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Tab & Placed & lo & hi & SourceLow & Forest & Registry).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(q & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
change(heap_ptr_at s hp)in H.
change(witness_storage_cache s hp ws item)in Cache.
change(sponge_block_table s hp)in Tab.
change(registered_witness_layout start s ws lo hi)in Registry.
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs))in Bs.
assert(Begin:reached block_body en output_init s)
by(eapply reached_child;[eapply reached_child;[constructor|exact E1]|exact E2]).
pose proof(reached_trans _ _ _ _ _ _ Visit Begin)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ M Visit)as Men.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O).
unfold heap_ptr_at in H;rewrite(proj1 P)in H;injection H as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(q & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(q & out & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with Alloc:evaluate(allocate_output,s)=(None,?mid),
Clear:evaluate(clear_output,?mid)=(None,?out) |- _=>
set(output:=out)in *;
destruct(initialize_output_table s mid output bo bo fp sp Ms P O (N.le_refl _) Tab Alloc Clear)
as(Out & Room & Pa & Oa & KeepTable);
destruct(initialized_output_prefix_frame s mid output bo bo fp sp Ms P O (N.le_refl _) Alloc Clear)
as(_ & BsClear & KeepClear)
end.
assert(Ready:block_output_layout output bo bo).
{ split;[exact Out|split;[apply N.le_refl|split;[|exact KeepTable]]].
exists(heap_next bo(n2w 88));exact(conj(proj1 Pa)(conj Room(proj1(proj2 Oa)))). }
assert(After:reached block_body en output_tail output)
by(eapply reached_child;[eapply reached_child;[exact Begin|exact E3]|exact E4]).
pose proof(path_mapped _ _ _ _ Men After)as Mo.
destruct(prefix_crosses_factories _ output sys bo bo Mo Ready R4)
as(b & Path & Tail & Layout & (_ & BsFactory & KeepFactory)).
pose proof(reached_trans _ _ _ _ _ _ After Path)as Reached.
pose proof(Layout)as(_ & _ & (stop & Ptr & Grow & Limit) & _).
assert(Dom:memaddrs b=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Men Reached));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Reached)as Byte.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(proj1 Men) execute_block_keeps_witness_pointer Reached))as WsKeep.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact Reached]|split;[exact Tail|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsFactory,BsClear|split;[exact Older|split;[exact Workspace|]]]]].
assert(Keep:forall addr,w2n addr+8<=w2n bo ->memory b addr=memory s addr)
by(intros addr Space;rewrite KeepFactory,KeepClear by exact Space;reflexivity).
split.
- exact(witness_cache_word_frame s b bo stop ws item Cache ltac:(lia) Dom Byte WsKeep (fun a _ Low=>Keep a Low)).
- split;[exact Layout|].
split;[exact(placed_cache_frame s b bo ws bs item Cache Placed (fun a _ Low=>Keep a Low))|].
exists lo,hi;split;[exact SourceLow|split].
+ assert(Frontier:allocated_through(w2n bo)(globals b))by(exists stop;split;[exact Ptr|lia]).
assert(Key:FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(now rewrite BsFactory,BsClear).
exact(block_witness_forest_frame s b ws bs bo lo hi Forest (proj1 P)
Frontier Key WsKeep (fun a _ Low=>Keep a Low)).
+ pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
exact(registered_witness_layout_frame start s b ws lo hi Registry Dom Byte
(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End Qz262d.

Module Qz262e.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz262d Qz1f40 Qz262a Qzcdb Qzcd3 Qzcd2 Qzc62 Qz3 Qz2f5 Qz437 Qz2f4 Qz22 Qz31c Qz12fe Qz12ff Qz431 Qzcda Qz4bf Qz17 Qz2ff Qz60f Qz7e Qz12f9 Qz40a Qzea6 Qzd4b Qz1a3 Qz5 Qz9fd Qz1d Qz9ae Qza01 Qz162 Qz4b Qzc31.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Lemma builder_rows_before_buffer {F}(s:state 64 F) (rows:list builder_table) lo buf:
initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof.
revert lo;induction rows as[|r rows IH];intros lo Init;[exact Init|].
destruct Init as(stop & _ & Room & _ & Rest);specialize(IH stop Rest);lia.
Qed.

Local Example builder_prefix_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init bal_initialization_site=true.
Proof. vm_compute;reflexivity. Qed.


Theorem placed_cache_at_beacon input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists b hp ws bs bo item,reached Qz1d.entry_call start beacon_call_site b /\
reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at b hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,instance_segments item p len ->w2n p+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache b hp ws item /\ block_output_layout b bo bo /\
installed_builder_regions b (w2n bo+88) /\
cache_placed b ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest b ws bs lo hi /\registered_witness_layout start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(placed_cache_at_builder input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & bo & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Layout & Placed & fLo & fHi & WitnessLow & Forest & Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(bal_site_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Visit
ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & ret & E & Tail)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Ms) eq_refl Tail)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & out & Sk & Rest)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _
(child_code _ _ _ _ (proj1 Ms) E) eq_refl Rest)as Bad;discriminate Bad. }
match goal with Run:evaluate(panLang.Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as <- end.
match goal with Run:evaluate(bal_call,s)=(None,?st)|-_=>
set(b:=st)in *;pose proof(returning_bal_table s b bo bo Ms A Layout Run)as Out;
destruct(returning_builder_regions s b (w2n hp) Ms A (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Run)
as(Regions & lo & Low & _ & BsKeep & Keep);
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte
end.
pose proof Regions as(origin & buf & stop & Front & Ptr & Align & (Room & Limit) & Key & Tables).
pose proof(builder_rows_before_buffer b builder_rows origin buf Tables)as Grow.
assert(At:reached bal_initialization_site s beacon_call_site b).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact Sk]. }
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Ms)
builder_prefix_keeps_witness_pointer At))as WsKeep.
pose proof Layout as(_ & _ & (cursor & Current & End & _) & _).
unfold heap_ptr_at in H;rewrite H in Current;injection Current as <-.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- refine(witness_cache_word_frame s b hp stop ws item Cache ltac:(lia) Dom Byte WsKeep _).
intros addr _ Bound;apply Keep;lia.
- split;[exact Out|].
split.
+ exists origin,buf,stop;split;[lia|exact(conj Ptr(conj Align(conj(conj Room Limit)(conj Key Tables))))].
+ split.
{ apply(placed_cache_frame s b hp ws bs item Cache Placed);intros a L U;apply Keep;lia. }
exists fLo,fHi;split;[exact WitnessLow|split].
* assert(Frontier:allocated_through(w2n hp)(globals b))by(exists stop;split;[exact Ptr|lia]).
refine(block_witness_forest_frame s b ws bs hp fLo fHi Forest H Frontier BsKeep WsKeep _).
intros addr A0 B0;apply Keep;lia.
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
exact(registered_witness_layout_frame start s b ws fLo fHi Registry Dom Byte
(Keep ws ltac:(lia)) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End Qz262e.

Module Qz262f.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzea5 Qz12ff Qz12f9 Qzc31 Qz9ae Qz9e3 Qz9b7 Qzd0d Qzd19 Qzc77 Qz31c Qz60f Qz40a Qz2f5 Qz2f4 Qz9e4 Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz436 Qz891 Qzc61 Qzea7.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example witness_decode_keeps_cache_pointer:
keeps_key(strlit "ws")outside_state_init after_block_read=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_account_witness_keeps_storage_cache input ctxt s0 k sys en last lower hp base ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at en base ->w2n hp<=w2n base<=w2n heap_limit ->
witness_cache_after_workspaces start ws ->witness_storage_cache en hp ws item ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
exists stop,heap_ptr_at last stop /\ w2n base<=w2n stop<=w2n heap_limit /\ witness_storage_cache last stop ws item /\
(forall lo hi,protected_witness_forest en ws hp lo hi ->protected_witness_forest last ws hp lo hi) /\
witness_older_frame start en last hp.
Proof.
intros D start Sys Visit Prior Saved H (Fit & Max) Workspace Cache Run Time.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(path_code _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge & _ & _ & (nib & Startup & Room)).
assert(Ptr:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(initialized_system_nibble_origin input ctxt s0 k sys after_block_read en D Sys Visit);exact Startup. }
destruct(returning_marked_heap_floor after_block_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl
(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop & Stop & Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (after_block_read,en) Ce
witness_decode_keeps_cache_pointer _ _ Run)as WsKeep.
assert(Wide:witness_older_frame start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr (Front & Below & (saved_nib & Binding & Old)).
rewrite Startup in Binding;injection Binding as <-.
apply(witness_word_kept en last addr ret Ce);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last base nib addr lower ret
D At H Max ltac:(lia) Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(witness_cache_word_frame en last hp stop ws item Cache ltac:(lia) Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(protected_witness_forest_frame en last ws hp lo hi Forest WsKeep Keep).
Qed.
End Qz262f.

Module Qz2630.
Import Qzd62.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz262f Qz12ff Qz12f9 Qzc31 Qz9ae Qzd6a Qzdfa Qzcfa Qz9b7 Qzd63 Qzd64 Qz60f Qz31c Qz2f5 Qz2f4 Qz9e4 Qz17 Qz1d Qz9ff Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz9f7 Qz9fd Qz67b Qz436 Qz50 Qz1 Qzc61 Qzea7.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Lemma witness_cache_segment_ceiling {F}(s:state 64 F) hp ceiling ws item:
witness_storage_cache s hp ws item ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n ceiling) ->
witness_storage_cache s ceiling ws item.
Proof.
intros(Ws & Slot & Size & Older & Base & Key & Wide & Half & Ak & An & Ao & End & Shape) Bound.
pose proof(Bound (array_order(table_arrays_at item)) ((array_capacity(table_arrays_at item)+1)*8)
(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))as NewEnd.
exact(conj Ws(conj Slot(conj Size(conj Older(conj Base(conj Key(conj Wide
(conj Half(conj Ak(conj An(conj Ao(conj NewEnd Shape)))))))))))).
Qed.

Lemma witness_cache_state_frame {F}(s t:state 64 F) hp ws item:
state_frame t=state_frame s ->witness_storage_cache s hp ws item ->witness_storage_cache t hp ws item.
Proof.
intros Eq Own;apply(witness_cache_frame_data s t hp ws item);[| | | |exact Own].
- exact(f_equal (@memaddrs _ _) Eq).
- exact(f_equal (@be _ _) Eq).
- exact(f_equal (@memory _ _) Eq).
- exact(f_equal (@globals _ _) Eq).
Qed.

Local Example block_mark_keeps_cache_pointer:
keeps_key(strlit "ws")outside_state_init (function_body guestFn_record_pre_state_read)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma witness_forest_state_frame {F}(s t:state 64 F) ws hp lo hi:
state_frame t=state_frame s ->protected_witness_forest s ws hp lo hi ->protected_witness_forest t ws hp lo hi.
Proof.
intros Data Forest;unfold protected_witness_forest in *.
rewrite (f_equal (@memory _ _) Data:memory t=memory s),(f_equal (@globals _ _) Data:globals t=globals s).
exact Forest.
Qed.

Theorem returning_block_lookup_keeps_witness_cache input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
active_block_transaction_tables st bs pl rows n bo arr tx log builder ->
has_word st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
witness_cache_after_workspaces start ws ->witness_storage_cache st bs ws item ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->
witness_storage_cache last bs ws item /\
(forall lo hi,protected_witness_forest st ws bs lo hi ->protected_witness_forest last ws bs lo hi) /\
witness_older_frame start st last bs.
Proof.
intros D start Sys Visit Prior Saved Group Addr Low High Workspace Cache Older Run Cut.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail st st last target rv (reached_root _ _) (proj1 Ms) Addr Run)
as[Frame|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtWitness & Read & Exit)].
- split;[exact(witness_cache_state_frame st last bs ws item Frame Cache)|].
split;[|exact(witness_older_frame_state start st last bs Frame)].
intros lo hi Forest;exact(witness_forest_state_frame st last ws bs lo hi Frame Forest).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(mark_active_block_read en fin bs pl rows n bo arr tx log builder target v Me Ge Low High Key Mark)
as(Active & Keep).
pose proof(witness_cache_state_frame st en bs ws item Entry Cache)as Input.
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (function_body guestFn_record_pre_state_read,en)
(proj1 Me) block_mark_keeps_cache_pointer _ _ Mark)as WsKeep.
assert(OlderWords:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory fin a=memory en a).
{ intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
lia. }
assert(Words:forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory fin a=memory en a).
{ intros a A B;apply OlderWords;[|exact B].
pose proof(proj1 Workspace);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia. }
pose proof(witness_cache_word_frame en fin bs bs ws item Input (N.le_refl _) Dom Byte WsKeep Words)as Cached.
assert(Cbefore:witness_storage_cache before bs ws item)by(exact(witness_cache_state_frame fin before bs ws item Next Cached)).
destruct Active as(hp & old & fresh & H & _ & Max & BsFit & TxFit & _).
assert(Hp:heap_ptr_at before hp)by(change(heap_ptr_at(state_frame before)hp);rewrite Next;exact H).
pose proof(reached_return_time _ _ _ _ AtWitness)as Time;rewrite Run,Read in Time;cbn[snd]in Time.
destruct(returning_account_witness_keeps_storage_cache input ctxt s0 k sys before done_ lower bs hp ws item rv
D Sys (reached_trans _ _ _ _ _ _ Visit AtWitness) Prior Saved Hp ltac:(lia) Workspace Cbefore Read ltac:(lia))as(stop & _ & _ & Post & Preserve & Decoded).
split.
+ exact(witness_cache_state_frame done_ last bs ws item Exit (witness_cache_segment_ceiling done_ stop bs ws item Post Older)).
+ split.
* intros lo hi Forest.
apply(witness_forest_state_frame done_ last ws bs lo hi Exit),Preserve.
apply(witness_forest_state_frame fin before ws bs lo hi Next).
refine(protected_witness_forest_frame en fin ws bs lo hi _ WsKeep Words).
exact(witness_forest_state_frame st en ws bs lo hi Entry Forest).
* refine(witness_older_frame_trans start st en last bs (witness_older_frame_state start st en bs Entry) _).
refine(witness_older_frame_trans start en fin last bs (witness_older_frame_words start en fin bs Dom Byte OlderWords) _).
refine(witness_older_frame_trans start fin before last bs (witness_older_frame_state start fin before bs Next) _).
exact(witness_older_frame_trans start before done_ last bs Decoded
(witness_older_frame_state start done_ last bs Exit)).
Qed.
End Qz2630.

Module Qz2631.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd62.
Import Qz2630 Qze62 Qze61 Qze65 Qz12ff Qz12f9 Qzc31 Qz9ae Qzd6a Qzcfa Qz9b7 Qzcff Qzd63 Qzd64 Qz60f Qz31c Qz2f5 Qz2f4 Qz9e4 Qz17 Qz1d Qz9ff Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz9f7 Qz9fd Qz67b Qz436 Qz50 Qz1 Qz9c4 Qz9ec Qz1304 Qze78 Qz112e Qzce4 Qzce6 Qzcdb Qzc2d Qzc62 Qzc61 Qzea7 Qzea6.
Import Qz12fe.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Example system_keeps_cache_pointer:
keeps_key(strlit "ws")outside_state_init (function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_system_account_lookup_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
prepared_block_tables sys bs pl rows n bo arr ->
witness_cache_after_workspaces start ws ->witness_storage_cache sys bs ws item ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->
exists st last rv target tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\
lower<=clock last /\ has_word st(strlit "addr")target /\
w2n(block_key_address bs)+64<=w2n tx /\ 96<=w2n target /\ w2n target+24<=w2n bs /\
active_block_transaction_tables st bs pl rows n bo arr tx log builder /\
witness_storage_cache st bs ws item /\ active_block_transaction_tables last bs pl rows n bo arr tx log builder /\
witness_storage_cache last bs ws item /\
(exists result,state_frame result=state_frame last /\ system_code_continuation sys result fin target ret) /\
(forall lo hi,protected_witness_forest sys ws bs lo hi ->
protected_witness_forest st ws bs lo hi /\protected_witness_forest last ws bs lo hi) /\
witness_older_frame start sys st bs /\witness_older_frame start sys last bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Workspace Cache Older.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(returning_system_lookup_group_with_older_words input ctxt s0 k sys fin lower bs pl rows n bo arr ret
D Sys Prior Saved Cut Run Base Bs Init)as(st & last & rv & target & tx & log & builder &
Visit & Read & Enough & Addr & KeyEnd & Low & High & Active & (origin & Origin & Words) & Continuation).
pose proof Init as(hp & hlog & builder_base & buf & items & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Origin;rewrite Origin in H;injection H as <-.
pose proof(Bounds bs 80 (or_introl (conj eq_refl eq_refl)))as(_ & _ & Fits).
destruct(Words ltac:(unfold sourceBase in Base;lia))as(_ & Dom & Byte & Keep).
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(path_code _ _ C _ _ Sys) system_keeps_cache_pointer Visit))as WsKeep.
assert(Lo:88<=w2n ws)by(pose proof(proj1 Workspace);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
assert(Cached:witness_storage_cache st bs ws item).
{ refine(witness_cache_word_frame sys st bs bs ws item Cache (N.le_refl _) Dom Byte WsKeep _).
intros a A B;apply Keep;lia. }
pose proof(returning_block_lookup_keeps_witness_cache input ctxt s0 k sys st last lower bs pl rows n bo arr
tx log builder target rv ws item D Sys Visit Prior Saved Active Addr Low ltac:(lia)
Workspace Cached Older Read Enough)as(After & Preserve & OlderAfter).
assert(Sponge:w2n sponge_frontier<=w2n bs).
{ pose proof Cache as(_ & _ & _ & OlderRecord & _).
pose proof(Older (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Bound.
pose proof(proj1 Workspace);lia. }
assert(Time:lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))))
by(rewrite Run;exact Cut).
pose proof(active_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv
D Sys Visit Prior Saved Active Sponge Addr Low ltac:(lia) Read Time)as Final.
exists st,last,rv,target,tx,log,builder;split;[exact Visit|split;[exact Read|split;[exact Enough|]]].
split;[exact Addr|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Active|]]]]].
split;[exact Cached|split;[exact Final|split;[exact After|split;[exact Continuation|]]]].
split.
- intros lo hi Forest.
assert(In:protected_witness_forest st ws bs lo hi).
{ refine(protected_witness_forest_frame sys st ws bs lo hi Forest WsKeep _).
intros a A B;apply Keep;lia. }
exact(conj In(Preserve lo hi In)).
- assert(Frame:witness_older_frame start sys st bs).
{ apply(witness_older_frame_words start sys st bs Dom Byte).
intros a Minimum Old;apply Keep;lia. }
exact(conj Frame(witness_older_frame_trans start sys st last bs Frame OlderAfter)).
Qed.

Theorem initialized_first_system_witness_layout input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists b first bs pl rows n bo arr ws item,reached Qz1d.entry_call start beacon_call_site b /\
reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)first /\state_frame first=state_frame b /\
(first=sys \/ after_system_return beacon_args b after_beacon first sys) /\
sourceBase<=w2n bs /\ FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) /\
prepared_block_tables first bs pl rows n bo arr /\
w2n bs+80<=w2n(block_key_address bs) /\witness_cache_after_workspaces start ws /\ witness_storage_cache first bs ws item /\
(forall p len,instance_segments item p len ->w2n p+len<=w2n bs) /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest first ws bs lo hi /\registered_witness_layout start first ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(initialized_beacon_block_instances input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(b & first & bo & arr & pl & rows & n & bs & Visit & At & Frame & Branch & _ & Inputs & KeyOrder & Tables).
destruct(initialized_beacon_witness_cache_with_registry input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(c & hp & ws & owner & output & item & Other & _ & _ & _ & Bs & Older & Workspace & Cache & _ & _ & lo & hi & SourceLow & Forest & Registry).
pose proof(unique_beacon_call_state start c b C Other Visit)as Same;subst c.
pose proof(f_equal (@globals _ _) Frame : globals first=globals b)as Global.
assert(Bslot:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs)).
{ rewrite Global;exact(proj1(proj2 Inputs)). }
rewrite Global,Bs in Bslot;injection Bslot as <-.
pose proof Cache as(_ & _ & _ & _ & Ready & _).
pose proof(Older (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Bound.
exists b,first,owner,pl,rows,n,bo,arr,ws,item;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Branch|]]]].
split;[lia|split;[now rewrite Global|split;[exact Tables|split;[exact KeyOrder|split;[exact Workspace|]]]]].
split.
- exact(witness_cache_state_frame b first owner ws item Frame (witness_cache_segment_ceiling b hp owner ws item Cache Older)).
- split;[exact Older|].
exists lo,hi;split;[exact SourceLow|split].
+ pose proof(f_equal (@memory _ _) Frame:memory first=memory b)as Mem.
unfold block_witness_forest,protected_witness_forest in *;rewrite Mem,Global;exact Forest.
+ refine(registered_witness_layout_frame start b first ws lo hi Registry
(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame) _ _).
* exact(f_equal(fun x=>memory x ws)Frame).
* intros a _ _;exact(f_equal(fun x=>memory x a)Frame).
Qed.
End Qz2631.

Module Qz2632.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2631 Qz2630 Qze61 Qz9b6 Qze70 Qzde7 Qze66 Qz12ff Qz12f9 Qzc31 Qz9ae Qzd6a Qzd63 Qzced Qz9ec Qz9e5 Qz60f Qz31c Qz40a Qz2f5 Qz2f4 Qz9e4 Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz9fd Qz436 Qz50 Qz1 Qzc61 Qzea7.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example returning_get_code_keeps_cache_pointer:
keeps_key(strlit "ws")outside_state_init (function_body guestFn_get_code)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_system_code_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
prepared_block_tables sys bs pl rows n bo arr ->
w2n bs+80<=w2n(block_key_address bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache sys bs ws item ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->
exists ready last tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail ready /\
evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\
state_frame fin=state_frame last /\ clock fin=clock last /\
active_block_transaction_tables ready bs pl rows n bo arr tx log builder /\
witness_storage_cache ready bs ws item /\
(forall lo hi,protected_witness_forest sys ws bs lo hi ->protected_witness_forest ready ws bs lo hi) /\
witness_older_frame start sys ready bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(returning_system_account_lookup_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item
D Sys Prior Saved Cut Run Base Bs Init Workspace Cache Older)
as(st & done_ & rv & target & tx & log & builder & _ & _ & _ & _ & End & _ & _ & _ & _ & Group & After &
(result & Frame & lookup & codefin & cv & AtCode & Code & Key &
(ready & last & Ready & CodeFrame & Ext & Exit & Time) & Memory) & Preserve & _ & OlderLookup).
assert(G:active_block_transaction_tables result bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame result)bs pl rows n bo arr tx log builder);rewrite Frame;exact Group).
pose proof(witness_cache_state_frame done_ result bs ws item Frame After)as Cached.
pose proof G as(hp & old & fresh & Ptr & Al & Max & BsFit & TxFit & B & _).
destruct(Memory hp Ptr Max)as(next & Hn & Span & Ts & Dom & Byte & Keep).
pose proof(reached_trans _ _ _ _ _ _ Sys AtCode)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ml.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as Aln.
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init)
(function_body guestFn_process_unchecked_system_transaction) sys _ _ (proj1 Ms) eq_refl AtCode)). }
assert(Act:active_block_transaction_tables lookup bs pl rows n bo arr tx log builder).
{ apply(active_table_frame result lookup bs pl rows n bo arr tx log builder hp next);try assumption.
intros a _ Bound;exact(Keep a Bound). }
assert(WsKeep:FLOOKUP(globals lookup)(strlit "ws")=FLOOKUP(globals result)(strlit "ws")).
{ pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(proj1 Ms) system_keeps_cache_pointer AtCode))as W.
exact(eq_trans W(eq_trans(proj1 Cache)(eq_sym(proj1 Cached)))). }
assert(CacheLookup:witness_storage_cache lookup bs ws item).
{ refine(witness_cache_word_frame result lookup bs bs ws item Cached (N.le_refl _) Dom Byte WsKeep _).
intros a A Bound;apply Keep;lia. }
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys AtCode)as(owner & Owner & Buf).
pose proof Act as(h & o & f & _ & _ & _ & _ & _ & Bslot & _).
rewrite Bslot in Owner;injection Owner as <-.
destruct(active_code_return_with_older_words lookup codefin bs pl rows n bo arr tx log builder cv
Ml Act Buf Lo End Code)as(Final & KeepOlder).
destruct(evaluate_invariants _ _ _ _ Code)as(Domain & _ & Endian & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (function_body guestFn_get_code,lookup)
(proj1 Ml) returning_get_code_keeps_cache_pointer _ _ Code)as WsFinal.
assert(CachedFinal:witness_storage_cache codefin bs ws item).
{ refine(witness_cache_word_frame lookup codefin bs bs ws item CacheLookup (N.le_refl _) Domain Endian WsFinal _).
intros a A Bound;apply KeepOlder;[pose proof(proj1 Workspace);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|exact Bound]. }
exists ready,last,tx,log,builder;split;[exact Ready|split;[exact Ext|split;[exact Exit|split;[exact Time|]]]].
split.
- change(active_block_transaction_tables(state_frame ready)bs pl rows n bo arr tx log builder);rewrite CodeFrame;exact Final.
- split;[exact(witness_cache_state_frame codefin ready bs ws item CodeFrame CachedFinal)|].
split.
+ intros lo hi Forest.
apply(witness_forest_state_frame codefin ready ws bs lo hi CodeFrame).
refine(protected_witness_forest_frame lookup codefin ws bs lo hi _ WsFinal _).
2:{ intros a Low Bound;apply KeepOlder;[pose proof(proj1 Workspace);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|exact Bound]. }
refine(protected_witness_forest_frame result lookup ws bs lo hi _ WsKeep _).
2:{ intros a Low Bound;apply Keep;lia. }
exact(witness_forest_state_frame done_ result ws bs lo hi Frame (proj2(Preserve lo hi Forest))).
+ refine(witness_older_frame_trans start sys done_ ready bs OlderLookup _).
refine(witness_older_frame_trans start done_ result ready bs (witness_older_frame_state start done_ result bs Frame) _).
assert(OlderPrefix:witness_older_frame start result lookup bs).
{ apply(witness_older_frame_words start result lookup bs Dom Byte).
intros a _ Bound;apply Keep;lia. }
refine(witness_older_frame_trans start result lookup ready bs OlderPrefix _).
exact(witness_older_frame_trans start lookup codefin ready bs
(witness_older_frame_words start lookup codefin bs Domain Endian KeepOlder)
(witness_older_frame_state start codefin ready bs CodeFrame)).
Qed.
End Qz2632.

Module Qz2633.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2632 Qz2631 Qz2630 Qze68 Qza12 Qze6b Qze75 Qz4d1 Qz9b6 Qz3a5 Qz5fa Qz12ff Qz12f9 Qzc31 Qz9ae Qzd6a Qzd63 Qz9ec Qz516 Qz60f Qz31c Qz40a Qz2f5 Qz2f4 Qz9e4 Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz9fd Qz50 Qzdf8 Qz1a2 Qzc61 Qzea7.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example constructor_keeps_cache_pointer:
keeps_key(strlit "ws")outside_state_init system_ext_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_system_wrapper_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
prepared_block_tables sys bs pl rows n bo arr ->
w2n bs+80<=w2n(block_key_address bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache sys bs ws item ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->
exists caller entry returned val,reached (function_body guestFn_process_unchecked_system_transaction)sys system_route caller /\
witness_storage_cache caller bs ws item /\
reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return val),returned) /\ witness_storage_cache entry bs ws item /\
(forall lo hi,protected_witness_forest sys ws bs lo hi ->
protected_witness_forest caller ws bs lo hi /\protected_witness_forest entry ws bs lo hi) /\
witness_older_frame start sys caller bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(returning_system_code_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item
D Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older)
as(ready & last & tx & log & builder & Ready & Ext & Exit & Time & Active & Cached & Preserve & OlderCode).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready last ret returning_system_constructor_path Ext)
as(wrapper & end_ & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as At.
pose proof(path_mapped _ _ _ _ Ms At)as Mw.
destruct Active as(hp & old & fresh & Ptr & _ & Max & BsFit & TxFit & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Max Ready Route)
as(msg & _ & _ & _ & Keep).
assert(Dom:memaddrs wrapper=memaddrs ready)by(now rewrite(proj2 Mw),(proj2 Mr)).
pose proof(reached_byte_order _ _ _ _ From)as Byte.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(proj1 Mr) constructor_keeps_cache_pointer From))as WsKeep.
assert(CacheWrap:witness_storage_cache wrapper bs ws item).
{ refine(witness_cache_word_frame ready wrapper bs bs ws item Cached (N.le_refl _) Dom Byte WsKeep _).
intros a A Bound;apply Keep;lia. }
pose proof At as Caller.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in At,Wrap.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Wrap)
as(vs & pc & ls & rt & val & returned & post & Args & Look & Visit & Call & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mw) output_wrapper_decl Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
exists wrapper,entry,returned,val;split;[exact Caller|split;[exact CacheWrap|split;[exact Visit|split;[exact Call|]]]].
split;[exact(witness_cache_state_frame wrapper entry bs ws item eq_refl CacheWrap)|].
split.
- intros lo hi Forest.
assert(Carry:protected_witness_forest wrapper ws bs lo hi).
{ refine(protected_witness_forest_frame ready wrapper ws bs lo hi (Preserve lo hi Forest)WsKeep _).
intros a Low Bound;apply Keep;lia. }
exact(conj Carry(witness_forest_state_frame wrapper entry ws bs lo hi eq_refl Carry)).
- refine(witness_older_frame_trans start sys ready wrapper bs OlderCode _).
apply(witness_older_frame_words start ready wrapper bs Dom Byte).
intros a _ Bound;apply Keep;lia.
Qed.
End Qz2633.

Module Qz2634.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2633 Qze8a Qz2630 Qze8d Qz1143 Qz1221 Qz112d Qz10dd Qz4da Qz4d1 Qz3a5 Qz46c Qz2a3 Qz9ec Qz12ff Qz12f9 Qzc31 Qz9ae Qzd6a Qzd63 Qzde9 Qz60f Qz31c Qz40a Qz2f5 Qz2f4 Qz9e4 Qz17 Qz1d Qz9ff Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz9fd Qz50 Qz436 Qz1 Qz9df Qz9e0 Qz99b Qz4b9 Qzdc9 Qzd6b Qze77 Qze89 Qzdfe Qz7f Qzdb Qzc61 Qzea7.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Definition outside_system_wrapper_route:=outside_names(strlit "process_unchecked_system_transaction"::above_system).

Local Example wrapper_unique_checked:
List.forallb(excluded_entry system_route_mark outside_system_wrapper_route)(functions guestAst)=true /\
List.forallb(excluded_entry (fun q=>negb(separated system_route_mark outside_system_wrapper_route q))
(outside_names above_system))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated system_route_mark outside_system_wrapper_route q))
(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma unique_system_wrapper_site {F}(sys s t:state 64 F):
code sys=guest_table ->
reached (function_body guestFn_process_unchecked_system_transaction)sys system_route s ->
reached (function_body guestFn_process_unchecked_system_transaction)sys system_route t ->s=t.
Proof.
destruct wrapper_unique_checked as(Closed & Inv & Body).
exact(unique_system_site_outside outside_system_wrapper_route system_route_mark system_route sys s t Closed Inv Body eq_refl).
Qed.

Lemma witness_cache_frame_at_heap {F}(s t:state 64 F) hp stop limit ws item:
table_heap_frame s t hp stop ->w2n limit<=w2n hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
witness_storage_cache s limit ws item ->witness_storage_cache t limit ws item.
Proof.
intros Fr Fit Name Cache.
refine(witness_cache_word_frame s t limit limit ws item Cache (N.le_refl _)
(table_memory_domain _ _ _ _ Fr)(table_byte_order _ _ _ _ Fr) Name _).
intros addr _ Room;exact(table_older_words _ _ _ _ Fr addr ltac:(lia)).
Qed.

Local Example wrapper_keeps_cache_pointer:keeps_key(strlit "ws")outside_state_init message_wrapper=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")outside_state_init process_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_system_open_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
prepared_block_tables sys bs pl rows n bo arr ->
w2n bs+80<=w2n(block_key_address bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache sys bs ws item ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->
exists en after last frame msg te tx log builder,
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
reached process_body en process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
(has_word after(strlit "child")frame /\ has_word after(strlit "msg")msg) /\
opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\ empty_message after msg te /\
active_block_transaction_tables after bs pl rows n bo arr tx log builder /\
witness_storage_cache after bs ws item /\
(storage_key_order bs tx /\ w2n sponge_frontier<=w2n bs) /\
(exists fence first,active_message_tables after bs pl rows n bo arr tx log builder msg fence first /\
system_recipient_inputs after msg bs /\ message_warm_handle after frame msg) /\
(forall lo hi,protected_witness_forest sys ws bs lo hi ->protected_witness_forest after ws bs lo hi) /\
witness_older_frame start sys after bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(path_code _ _ C _ _ Sys)as Cs.
assert(Floor:w2n sponge_frontier<=w2n bs).
{ pose proof Cache as(_ & _ & _ & Above & _).
pose proof(Older (table_address item)88 (or_introl(conj eq_refl eq_refl)))as End.
pose proof(proj1 Workspace);lia. }
destruct(returning_system_process_group_with_prefix input ctxt s0 k sys fin lower bs pl rows n bo arr ret
D Sys Prior Saved Cut Run Base Bs Init Floor Lo)
as(en & mid & frame & msg & te & before & returned & out & tx & log & builder &
Visit & Body & Name & Empty & Order & Active & (fence & first & Warm) & Inputs & _ & _ & _ &
wrapper & entry & hp & stop & Wrapper & EntryFrame & Entry & In & _ & ActEntry & Prefix).
destruct(returning_system_wrapper_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item
D Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older)
as(caller & wrap & fin' & val & Caller & Cached & _ & _ & _ & Preserve & OlderWrap).
assert(Same:caller=wrapper)by(exact(unique_system_wrapper_site sys caller wrapper Cs Caller Wrapper));subst caller.
pose proof(witness_cache_state_frame wrapper entry bs ws item EntryFrame Cached)as CacheEntry.
assert(Fit:w2n bs<=w2n hp).
{ destruct ActEntry as(h & old & fresh & Ptr & _ & _ & Before & After & _).
unfold heap_ptr_at in Ptr;rewrite(table_heap_before _ _ _ _ Prefix)in Ptr;injection Ptr as <-;lia. }
pose proof(path_code _ _ Cs _ _ Entry)as Ce.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ Ce wrapper_keeps_cache_pointer In))as WsKeep.
pose proof(witness_cache_frame_at_heap entry en hp stop bs ws item Prefix Fit WsKeep CacheEntry)as CacheEn.
assert(U:unpaired_releases_from Qz1d.entry_call start (lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words Qz1d.entry_call start (lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(active_process_open input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder
D U P (reached_trans _ _ _ _ _ _ Sys Visit) Name Empty Active Body ltac:(lia))
as(after & last & At & Ret & Names & Layout & Packet & Link & EmptyAfter & G & h & Fr & Handle).
assert(Fit':w2n bs<=w2n h).
{ destruct Active as(h0 & old & fresh & Ptr & _ & _ & Before & After & _).
unfold heap_ptr_at in Ptr;rewrite(table_heap_before _ _ _ _ Fr)in Ptr;injection Ptr as <-;lia. }
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(path_code _ _ Cs _ _ Visit) open_process_keeps_cache_pointer At))as WsAfter.
pose proof(witness_cache_frame_at_heap en after h h bs ws item Fr Fit' WsAfter CacheEn)as CacheAfter.
exists en,after,last,frame,msg,te,tx,log,builder;split;[exact Visit|split;[exact At|split;[exact Ret|]]].
split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact EmptyAfter|]]]]].
split;[exact G|split;[exact CacheAfter|split;[exact Order|]]].
split.
- exists fence,first;split.
+ exact(frame_message_tables en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr).
+ split;[|exact(Handle fence first Warm)].
exact(system_recipient_inputs_frame en after msg bs h h Inputs Fr
(message_before_frame en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)).
- split.
+ intros lo hi Forest.
refine(protected_witness_forest_frame en after ws bs lo hi _ WsAfter _).
2:{ intros a Low Bound;exact(table_older_words _ _ _ _ Fr a ltac:(lia)). }
refine(protected_witness_forest_frame entry en ws bs lo hi _ WsKeep _).
2:{ intros a Low Bound;exact(table_older_words _ _ _ _ Prefix a ltac:(lia)). }
exact(witness_forest_state_frame wrapper entry ws bs lo hi EntryFrame (proj1(Preserve lo hi Forest))).
+ refine(witness_older_frame_trans start sys wrapper after bs OlderWrap _).
refine(witness_older_frame_trans start wrapper entry after bs
(witness_older_frame_state start wrapper entry bs EntryFrame) _).
assert(OlderEntry:witness_older_frame start entry en bs).
{ apply(witness_older_frame_words start entry en bs (table_memory_domain _ _ _ _ Prefix)(table_byte_order _ _ _ _ Prefix)).
intros a _ Bound;exact(table_older_words _ _ _ _ Prefix a ltac:(lia)). }
refine(witness_older_frame_trans start entry en after bs OlderEntry _).
apply(witness_older_frame_words start en after bs (table_memory_domain _ _ _ _ Fr)(table_byte_order _ _ _ _ Fr)).
intros a _ Bound;exact(table_older_words _ _ _ _ Fr a ltac:(lia)).
Qed.
End Qz2634.

Module Qz2635.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qzd6b Qz1f40 Qzce4 Qz262e Qz262a Qzcdb Qzc62 Qze77 Qzdb Qz3 Qze89 Qz1 Qzce6 Qz436 Qz12fe Qz2a3 Qzdfe Qz9e0 Qzdc9 Qz60f Qzd63 Qz7e Qz12f9 Qz50 Qz40a Qz2630 Qz2634 Qz2631 Qz4b9 Qz1a3 Qz5 Qz1d Qz9df Qz112e Qzea7 Qzc31.
Open Scope N_scope.

Lemma older_cache_placed {F}(start s t:state 64 F) ws bs item:
witness_cache_after_workspaces start ws ->witness_storage_cache s bs ws item ->
cache_placed s ws bs ->witness_older_frame start s t bs ->cache_placed t ws bs.
Proof.
intros(Sponge & _ & _ & nib & K & Floor) Cache Placed (_ & _ & Keep).
apply(placed_cache_frame s t bs ws bs item Cache Placed).
intros a L U;apply Keep;split;[lia|split;[exact U|exists nib;split;[exact K|lia]]].
Qed.

Theorem placed_cache_opened input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists beacon first ws bs lo hi,
reached Qz1d.entry_call start beacon_call_site beacon /\
reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction)first /\state_frame first=state_frame beacon /\
(first=sys \/after_system_return beacon_args beacon after_beacon first sys) /\
initialized_witness_bounds lo hi /\witness_cache_after_workspaces start ws /\
forall selected,reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction)selected ->
state_frame selected=state_frame beacon ->
forall fin ret,lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->
exists en after last frame msg te tx log builder pl rows n bo arr item fence head,
reached (function_body guestFn_process_unchecked_system_transaction)selected process_body en /\
reached process_body en process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\
active_message_tables after bs pl rows n bo arr tx log builder msg fence head /\
system_recipient_inputs after msg bs /\message_warm_handle after frame msg /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
witness_storage_cache after bs ws item /\block_witness_forest after ws bs lo hi /\
cache_placed after ws bs.
Proof.
intros D start Site Cut Prior Saved.
destruct(initialized_first_system_witness_layout input ctxt s0 k sys lower D Site Cut Prior Saved)
as(beacon & first & bs & pl & rows & n & bo & arr & ws & item & Beacon & First & Frame & Choice &
Base & Bs & Tables & KeyOrder & Workspace & Cache & Older & lo & hi & SourceLow & Forest & Registry).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspace|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
assert(SelectedFrame:state_frame selected=state_frame first)by(now rewrite Same,Frame).
assert(BsSelected:FLOOKUP(globals selected)(strlit "bs")=Some(ValWord bs))
by(rewrite(f_equal (@globals _ _) SelectedFrame:globals selected=globals first);exact Bs).
assert(SelectedTables:prepared_block_tables selected bs pl rows n bo arr)
by(change(prepared_block_tables(state_frame selected)bs pl rows n bo arr);rewrite SelectedFrame;exact Tables).
pose proof(witness_cache_state_frame first selected bs ws item SelectedFrame Cache)as SelectedCache.
pose proof(witness_forest_state_frame first selected ws bs lo hi SelectedFrame (proj1(proj2(proj2 Forest))))as SelectedForest.
destruct(returning_system_open_witness_cache input ctxt s0 k selected fin lower bs pl rows n bo arr ret ws item
D Reach Prior Saved Enough Run Base BsSelected SelectedTables KeyOrder Workspace SelectedCache Older)
as(en & after & last & frame & msg & te & tx & log & builder & Entry & At & Ret & (Child & Message) &
Open & Packet & Link & Empty & Group & Cached & (Order & Floor) & (fence & head & Active & Inputs & Warm) & Preserve & OlderOpen).
destruct Group as(hp & old & new & Ptr & _ & Limit & BsBefore & TxBefore & BsKeep & _).
assert(Alloc:allocated_through(w2n bs)(globals after))by(exists hp;split;[exact Ptr|lia]).
assert(Protected:block_witness_forest after ws bs lo hi)
by(exact(conj BsKeep(conj Alloc (conj (Preserve lo hi SelectedForest)
(proj2(proj2(proj2 Forest))))))).
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D Site Cut Prior Saved)
as(b & h & w & block & output & q & Other & _ & _ & _ & Name & _ & _ & W & _ & _ & Placed & _).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(unique_beacon_call_state start b beacon C Other Beacon)as ->.
assert(G:globals first=globals beacon)by exact(f_equal (@globals _ _) Frame).
rewrite <-G,Bs in Name;injection Name as <-.
pose proof(proj1 W)as PtrW;rewrite <-G,(proj1 Cache)in PtrW;injection PtrW as <-.
assert(AtFirst:cache_placed first ws bs).
{ change(cache_placed (state_frame first) ws bs);rewrite Frame;exact Placed. }
pose proof(older_cache_placed start first after ws bs item Workspace Cache AtFirst
(witness_older_frame_trans start first selected after bs
(witness_older_frame_state start first selected bs SelectedFrame) OlderOpen))as PlacedAfter.
exists en,after,last,frame,msg,te,tx,log,builder,pl,rows,n,bo,arr,item,fence,head.
repeat first[assumption|split].
Qed.
End Qz2635.

Module Qz2636.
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
Import Qzec8 Qz46a Qz469 Qz38f Qz390 Qz2c8 Qz191 Qz248 Qz2a3 Qz2a0 Qz4b9 Qz12ff Qzc31 Qz46 Qz51 Qzdf8 Qz60f Qz31c Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz73e Qz1c8 Qz322 Qz334 Qzc61 Qzea7.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Theorem snapshot_launch_keeps_witness_cache input ctxt s0 k lower s u bs ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prepared s ->lower<=clock s ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->
w2n bs<=scratchStart ->witness_storage_cache s bs ws item ->
witness_storage_cache u bs ws item /\
(forall lo hi,protected_witness_forest s ws bs lo hi ->protected_witness_forest u ws bs lo hi) /\
witness_older_frame start s u bs.
Proof.
intros D start Prior Saved Site Time Path Fence Cache.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(timed_preparation_origin start s C Site)
as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached Qz1d.entry_call start preparation en)
by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(preparation_record_bounds input ctxt s0 k lower en D Prior Saved At ltac:(lia))
as(rec & Cur & Floor & Room).
pose proof(normal_preparation_keys en s (path_code _ _ C _ _ At) Prep (strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(before_mark_state _ _ _ _ _ Path)as(last & Run & Data).
destruct(snapshot_effect s last rec (path_code _ _ C _ _ Site) Key Run)as(G & Keep).
pose proof(f_equal fst Data:memory last=memory u)as Mem.
pose proof(f_equal snd Data:globals last=globals u)as Globals.
pose proof(path_visits _ _ _ _ _ Path _ _ (reached_root prepared s))as Visit.
assert(Ws:FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(now rewrite <-Globals,G).
assert(Words:forall a,w2n a+8<=w2n bs ->memory u a=memory s a).
{ intros a Bound;rewrite <-Mem;apply Keep.
intro Eq;subst a;rewrite frame_slot_offset in Bound by lia;lia. }
split.
- exact(witness_cache_word_frame s u bs bs ws item Cache (N.le_refl _)
(reached_domain _ _ _ _ Visit)(reached_byte_order _ _ _ _ Visit) Ws (fun a _=>Words a)).
- split.
+ intros lo hi Forest;exact(protected_witness_forest_frame s u ws bs lo hi Forest Ws (fun a _=>Words a)).
+ exact(witness_older_frame_words start s u bs
(reached_domain _ _ _ _ Visit)(reached_byte_order _ _ _ _ Visit)(fun a _=>Words a)).
Qed.
End Qz2636.

Module Qz2637.
Import Qzd62.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzea7 Qzec4 Qzea1 Qze9a Qze99 Qze88 Qze9e Qze89 Qze85 Qzebe Qz4c6 Qze7a Qzd6b Qzd77 Qzeb7 Qzd66 Qzc2d Qz9fd Qzd64 Qzd63 Qz6af Qz6b0 Qzdd5 Qz5c4 Qz9f7 Qz67b Qzdfe Qz4ab Qze5 Qz2e4 Qz183 Qzdb Qz60f Qz31c Qz40a Qz17 Qz1d Qz9ff Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz50 Qz1 Qz436 Qz46 Qz5e6 Qze81 Qze95 Qze83 Qzd68 Qza4.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Lemma warm_address_table_above_prefix {F}(s:state 64 F)bs tx msg fence first owns tab:
message_tables_owning s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->112<=w2n bs ->
gas_cell s msg 152=panSem.Word tab ->w2n bs+80<=w2n tab.
Proof.
intros(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & Group & _) Prefix Low Slot.
set(row:=Build_record_table 152 20 24 4).
assert(Member:List.In row message_access_rows)by(now left).
destruct(row_binding_member _ _ _ _ _ Rows Member)as(pre & item & post & Where & ((_ & Word) & _)).
change(gas_cell s msg 152=panSem.Word(table_address item))in Word.
rewrite Slot in Word;injection Word as E;subst tab.
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Where;apply in_elt).
destruct(proj1 Group item In)as(Ready & Apart).
pose proof(proj1 Ready)as Base.
pose proof(Apart (n2w 88)(w2n bs+80-88)(table_address item)88 Prefix (or_introl(conj eq_refl eq_refl)))as Sep.
unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.

Theorem returning_delegation_guard_keeps_older_words input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=panSem.Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
message_warm_handle gate child msg ->
evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
forall a,older_witness_word start bs a ->memory ended a=memory gate a.
Proof.
intros D start Sys Visit At Prior Saved Time Ev Cells Fr Link Group Order Floor Handle Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Visit At))as C.
rewrite Run in C;cbn[snd]in C;lia. }
pose proof Group as(h & old & fresh & warm & H & _ & Max & BsFit & TxFit & Fence & Message & Header & _).
assert(Lo:112<=w2n bs)by(assert(112<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
assert(Room:forall a,older_witness_word start bs a ->w2n a<scratchStart).
{ intros a A;pose proof(proj1(proj2 A));change(w2n h<=scratchStart)in Max;lia. }
assert(AwayMsg:forall a i,older_witness_word start bs a ->i<176 ->a<>(msg+n2w i)%w).
{ intros a i A Small Eq;pose proof(proj1(proj2 A));apply(f_equal w2n)in Eq.
rewrite frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(AwayFrame:forall a i,older_witness_word start bs a ->i<=192 ->a<>(child+n2w i)%w).
{ intros a i A Small Eq;pose proof(Room a A);apply(f_equal w2n)in Eq.
rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->
evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,older_witness_word start bs a ->memory ended a=memory u a).
{ intros u Site Ret a A.
exact(final_dispatch_heap_word start en u ended lower child msg rv a
M (declaration_base _ _ _ D) Prior Saved Root Ev Cells Fr Link Site (Room a A)
(AwayMsg a 112 A ltac:(lia))(AwayMsg a 120 A ltac:(lia)) Ret Tm). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg Group Run)
as[(_ & Site & Ret)|(arm & key & stop & copied & last & Where & Rest & Frame & Key &
(Al & Gap & Copy) & Gc & Next & Ret)].
- exact(Finish gate(reached_trans _ _ _ _ _ _ At Site)Ret).
- set(owns:=add_interval base key stop).
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)
as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)
by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(WarmAfter:w2n bs+80<=w2n tab)
by(exact(warm_address_table_above_prefix copied bs tx msg fence first owns tab Gc (or_introl Prefix) Lo Field)).
set(observe:=fun (b:word 64) len=>b=n2w 88 /\len=w2n bs+80-88).
assert(Ranges:forall b len,observe b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n tab /\w2n b+len<=scratchStart).
{ intros b len (-> & ->);change(w2n(n2w 88:word 64))with 88.
change(w2n h<=scratchStart)in Max;repeat split;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
destruct(finished_warming_tables_with_frame copied last child tab key bs tx msg fence first owns observe
Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto)
(or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Ranges Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & WarmKeep).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code_words_with_older input ctxt s0 k sys en warmed fin key stop lower
bs pl rows n bo arr tx log builder msg fence first D Sys Visit Site Prior Saved Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & _ & _ & CodeKeep).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as Post.
intros a A;rewrite(Finish arm(reached_trans _ _ _ _ _ _ At Next)Ret a A).
change(memory(state_frame arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(StoresKeep:memory z a=memory post a).
{ refine(delegated_result_away en child msg a (memory post a) Me Ev Cells Link _ _ post _ z Post eq_refl Done Logic.I).
- intros i I;apply(AwayMsg a i A);cbn[List.In]in I;lia.
- intros i I;apply(AwayFrame a i A I). }
assert(Cell:contained_word(n2w 88)(w2n bs+80-88)a).
{ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
pose proof(older_witness_word_min _ _ _ A);pose proof(proj1(proj2 A));lia. }
rewrite StoresKeep,(CodeKeep a A),(WarmKeep _ _ a (conj eq_refl eq_refl) Cell).
destruct Copy as(Before & _ & Keep).
unfold heap_ptr_at in Before,H;rewrite H in Before;injection Before as <-.
apply Keep;left;pose proof(proj1(proj2 A));lia.
Qed.
End Qz2637.

Module Qz2638.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzea7 Qz2637 Qzeb8 Qzea8 Qze8f Qzdd4 Qze77 Qzdd5 Qze7e Qz4c6 Qze7a Qz6de Qze89 Qzd6b Qzdb Qz183 Qz4ab Qze5 Qzdfe Qzd63 Qzd66 Qz67b Qz9f7 Qz60f Qz31c Qz40a Qz2f5 Qz9e4 Qz17 Qz1d Qz9ff Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz9fd Qz50 Qz436 Qz1 Qz684 Qz995 Qz4c8 Qz352 Qz46 Qz5c4 Qz66d.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Theorem system_dispatch_keeps_older_workspace input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->
message_warm_handle en child msg ->system_recipient_inputs en msg bs ->
active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
dispatch_order en(child+n2w 168)%w ->
evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
forall a,older_witness_word start bs a ->memory ended a=memory en a.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _)
(proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & At & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _).
rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some(
[(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))
by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome false rv,last))in Eval.
destruct(unary_finished_with_continuation false dispatch_body en site last _ _ _ _ _ _ _ ptr rv
(proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) At Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)
by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact Group).
pose proof Group as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned.
destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20
ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell).
exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words_with_older input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr
tx log builder msg fence first base (fun _ _ O=>O) D Sys Visit AtEx Prior Saved Time Gx Order Floor Arg ltac:(lia) Q Call)
as(Ge & Word & Earlier).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
destruct(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)
as(gate & z & Gate & _ & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)
by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Gate));exact Ev.
- split;unfold gas_cell;rewrite Obs;try assumption.
+ right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+ left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(returning_delegation_guard_keeps_older_words input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr
tx log builder msg fence first D Sys Visit Gate Prior Saved Time Ev Cells Fr (proj2 Link) Gg Order Floor Handle R)as Keep.
intros a Old;change(memory(state_frame ended)a=memory en a);rewrite Final,Exit,Z.
change(memory z a=memory en a);rewrite(Keep a Old).
change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Earlier a Old).
change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq.
Qed.
End Qz2638.

Module Qz2639.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2630 Qz12f9 Qzc31 Qz12ff Qzebc Qze8e Qzdcc Qz2a3 Qz51 Qz38f Qzdd4 Qz4c6 Qz9e0 Qzdc9 Qze89 Qze77 Qzd6b Qzde9 Qz4b9 Qz9df Qz50 Qzdf8 Qz9e4 Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz1 Qz1a3 Qz2ff Qz22 Qz162 Qz5f Qz4b Qz46 Qz7f Qze5 Qzdb Qz2e4 Qz183 Qze7a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem opened_dispatch_witness_cache {F}(s t:state 64 F) child msg te bs pl rows n bo arr tx log builder fence first ws item:
mapped s ->opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->
empty_message s msg te ->system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
witness_storage_cache s bs ws item ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
journal_child_exit false s s t (ValWord child) \/
exists raised dispatch ended finish rv,
reached process_child_tail s dispatch_body dispatch /\
evaluate(dispatch_body,dispatch)=(preparation_outcome raised rv,ended) /\
(journal_child_exit raised s finish t (ValWord child) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t))) /\
state_frame finish=state_frame ended /\
witness_storage_cache dispatch bs ws item /\
active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first /\
system_recipient_inputs dispatch msg bs /\message_warm_handle dispatch child msg /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\
leaf_table_slot dispatch child 112 msg /\
exists depth,reached process_child_tail s preparation s /\
reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
reached depth_prepare depth dispatch_body dispatch /\
memory_globals dispatch=memory_globals s.
Proof.
intros M Layout Link Empty Inputs Handle Group Cache Run.
destruct(journal_child_preparation_path_with_outcome s t (ValWord child)(proj1 M) Run)
as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Outcome)].
{ left;exact Skip. }
right.
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as ToDepth.
pose proof(path_mapped _ _ _ _ M ToDepth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
destruct Layout as(Record & Active & _).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:gas_cell depth child 112=panSem.Word msg)by(unfold gas_cell;now rewrite Mem).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
destruct Env as(_ & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(scalar_frame_access depth child 112 Md Record);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(reached_trans _ _ _ _ _ _ ToDepth At)as Route.
pose proof(path_mapped _ _ _ _ M Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans (f_equal (@globals _ _) Frame) Gl)).
assert(Data:memory dispatch=memory s)by(exact(eq_trans (f_equal (@memory _ _) Frame) Mem)).
assert(D:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 M)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
assert(Ready:witness_storage_cache dispatch bs ws item)
by(exact(witness_cache_frame_data s dispatch bs ws item D Byte Data G Cache)).
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold heap_ptr_at;rewrite G;exact Ptr.
- intros;now rewrite Data. }
exists raised,dispatch,ended,finish,val;split;[exact Route|split;[exact Eval|split;[exact(conj Exit Outcome)|split;[exact End|]]]].
split;[exact Ready|split;[exact(frame_message_tables s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)|]].
split;[unfold system_recipient_inputs,gas_cell in *;now rewrite Data|split].
- unfold message_warm_handle,gas_cell in *;now rewrite G,Data.
- split;[now rewrite G|].
split.
+ change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K).
+ exists depth;split;[exact Prep|split;[exact Visit|split;[exact Eq|split;[exact At|]]]].
unfold memory_globals;now rewrite Data,G.
Qed.
End Qz2639.

Module Qz263a.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz2638 Qzea7 Qz2639 Qz2630 Qz12ff Qz12f9 Qzc31 Qz9ae Qzebc Qze7d Qzebb Qz2a3 Qz4c6 Qze7a Qz38f Qz6de Qz9e0 Qzdc9 Qze89 Qze77 Qzd6b Qz2f5 Qz2f4 Qzdfe Qz60f Qz31c Qz4b9 Qz9df Qz51 Qz50 Qzdf8 Qz9e4 Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz1 Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz46 Qz7f Qze5 Qzdb Qz2e4 Qz183 Qz2ff Qz4ab Qz436.
Open Scope N_scope.
Import Qzc61 Qz2630.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example preparation_dispatch_keeps_ws:
keeps_key(strlit "ws")outside_state_init dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_preparation_witness_cache input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log builder msg te fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
lower<=clock t ->
opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->witness_storage_cache s bs ws item ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
(evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\
exists finish,journal_child_exit true s finish t (ValWord child)) \/
exists post,reached process_child_tail s prepared post /\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\ witness_storage_cache post bs ws item /\
(forall lo hi,protected_witness_forest s ws bs lo hi ->protected_witness_forest post ws bs lo hi) /\
witness_older_frame start s post bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm Group Order Floor Workspace Cache Run.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Ready:forall finish,memaddrs finish=memaddrs s ->be finish=be s ->
witness_storage_cache finish bs ws item ->
(forall lo hi,protected_witness_forest s ws bs lo hi ->protected_witness_forest finish ws bs lo hi) ->
witness_older_frame start s finish bs ->
child_prepare_exit false s finish t (ValWord child) ->
exists post,reached process_child_tail s prepared post /\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\witness_storage_cache post bs ws item /\
(forall lo hi,protected_witness_forest s ws bs lo hi ->protected_witness_forest post ws bs lo hi) /\
witness_older_frame start s post bs).
{ intros finish Domain Byte Own Preserve Older (post & At & Eq & Ret).
exists post;split;[exact At|split;[exact Ret|split]].
- apply(witness_cache_frame_data finish post bs ws item);[| |exact(f_equal fst Eq)|exact(f_equal snd Eq)|exact Own].
+ rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms);reflexivity.
+ rewrite(reached_byte_order _ _ _ _ At),Byte;reflexivity.
- split.
+ intros lo hi Forest.
apply(protected_witness_forest_frame finish post ws bs lo hi (Preserve lo hi Forest)).
* rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
* intros a Low High;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity.
+ refine(witness_older_frame_trans start s finish post bs Older _).
apply(witness_older_frame_words start finish post bs).
* rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms);reflexivity.
* rewrite(reached_byte_order _ _ _ _ At),Byte;reflexivity.
* intros a _ _;exact(f_equal(fun x=>fst x a) Eq). }
destruct(opened_dispatch_witness_cache s t child msg te bs pl rows n bo arr tx log builder fence first ws item
Ms Layout Link Empty Input Warm Group Cache Run)as[Skip|(raised & dispatch & ended & finish & rv & Path & Eval & (Exit & Outcome) &
Data & Cached & Active & Args & Handle & Ev & Slot & depth & Prep & ToDepth & Prefix & At & DispatchData)].
- right;exact(Ready s eq_refl eq_refl Cache (fun _ _ F=>F)
(witness_older_frame_state start s s bs eq_refl) Skip).
- destruct raised.
{ left;split;[exact(Outcome eq_refl)|exists finish;exact Exit]. }
right.
pose proof(reached_trans _ _ _ _ _ _ Visit Path)as Site.
pose proof(path_mapped _ _ _ _ Ms Path)as Md.
pose proof(proj1 Layout)as Record.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Record);
[lia|reflexivity|lia|reflexivity]. }
assert(U:unpaired_releases_from Qz1d.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words Qz1d.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Ord:dispatch_order dispatch(child+n2w 168)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M
(declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Root Prep)
ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Layout ToDepth Prefix At).
rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(system_dispatch_keeps_older_workspace input ctxt s0 k sys dispatch ended rv lower child bs pl rows n bo arr
tx log builder msg fence first D Sys Site Prior Saved Time Cells Record Slot Handle Args Active Order Floor Ord Eval)as Keep.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (dispatch_body,dispatch)
(proj1 Md) preparation_dispatch_keeps_ws _ _ Eval)as Name.
assert(Words:forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory ended a=memory dispatch a).
{ intros a A Bound;apply Keep.
destruct Workspace as(Sponge & _ & _ & (nib & Startup & Room)).
split;[lia|split;[exact Bound|exists nib;split;[exact Startup|lia]]]. }
pose proof(witness_cache_word_frame dispatch ended bs bs ws item Cached (N.le_refl _) Dom Byte Name Words)as End.
apply(Ready finish).
+ exact(eq_trans(f_equal (@memaddrs _ _) Data)
(eq_trans Dom (eq_trans (proj2 Md)(eq_sym(proj2 Ms))))).
+ exact(eq_trans(f_equal (@be _ _) Data)(eq_trans Byte (reached_byte_order _ _ _ _ Path))).
+ exact(witness_cache_state_frame ended finish bs ws item Data End).
+ intros lo hi Forest.
apply(witness_forest_state_frame ended finish ws bs lo hi Data).
refine(protected_witness_forest_frame dispatch ended ws bs lo hi _ Name Words).
apply(protected_witness_forest_frame s dispatch ws bs lo hi Forest).
* rewrite(f_equal snd DispatchData:globals dispatch=globals s);reflexivity.
* intros a Low High;rewrite(f_equal fst DispatchData:memory dispatch=memory s);reflexivity.
+ assert(PrefixFrame:witness_older_frame start s dispatch bs).
{ split;[rewrite(proj2 Md),(proj2 Ms);reflexivity|split;[exact(reached_byte_order _ _ _ _ Path)|]].
intros a _;exact(f_equal(fun x=>fst x a)DispatchData). }
refine(witness_older_frame_trans start s dispatch finish bs PrefixFrame _).
refine(witness_older_frame_trans start dispatch ended finish bs _
(witness_older_frame_state start ended finish bs Data)).
exact(conj Dom(conj Byte Keep)).
+ exact Exit.
Qed.
End Qz263a.

Module Qz263b.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import ffi.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qz1f40 Qz2635 Qzce4 Qzcdb Qz3 Qz2f5 Qzce6 Qz99a Qz12fe Qzebc Qz191 Qz2a3 Qz60f Qz2636 Qz263a Qzc61 Qz19d Qz7e Qz9ff Qz12f9 Qz50 Qz322 Qz4b9 Qz1a3 Qz5 Qz1d Qzcef Qzea7 Qzc31.
Open Scope N_scope.
Local Opaque evaluate.

Local Example child_tail_keeps_bs:
keeps_key(strlit "bs")after_init_name process_child_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem placed_cache_launch input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists beacon first ws bs lo hi,
reached Qz1d.entry_call start beacon_call_site beacon /\
reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction)first /\state_frame first=state_frame beacon /\
(first=sys \/after_system_return beacon_args beacon after_beacon first sys) /\
initialized_witness_bounds lo hi /\witness_cache_after_workspaces start ws /\
forall selected,reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction)selected ->
state_frame selected=state_frame beacon ->
forall fin ret,lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->
exists after last child,
reached (function_body guestFn_process_unchecked_system_transaction)selected process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),last) /\
((evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),last) /\
exists finish,journal_child_exit true after finish last(ValWord child)) \/
exists launch launched item,reached process_child_tail after process_launch_tail launch /\
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) /\
hi<=w2n ws /\w2n bs<=scratchStart /\lower<=clock launch /\
FLOOKUP(globals launch)(strlit "bs")=Some(ValWord bs) /\
witness_storage_cache launch bs ws item /\protected_witness_forest launch ws bs lo hi /\
cache_placed launch ws bs).
Proof.
intros D start Site Cut Prior Saved.
destruct(placed_cache_opened input ctxt s0 k sys lower D Site Cut Prior Saved)
as(beacon & first & ws & bs & lo & hi & Beacon & First & Frame & Choice & SourceLow & Workspaces & Opens).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspaces|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
destruct(Opens selected Selected Same fin ret Enough Run)
as(en & after & last & child & msg & te & tx & log & builder & pl & rows & n & bo & arr & item & fence & head &
Entry & At & Ret & Child & Msg & Layout & Packet & Link & Empty & Group & Inputs & Warm & Order & Floor & Cache & Forest & Placed).
pose proof(reached_trans _ _ _ _ _ _ Entry At)as Tail.
pose proof(reached_return_time _ _ _ _ Tail)as Time;rewrite Run,Ret in Time;cbn[snd]in Time.
assert(Last:lower<=clock last)by(lia).
assert(PriorPlus:unpaired_releases_from Qz1d.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:saved_pair_words Qz1d.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
exists after,last,child;split;[exact Tail|split;[exact Ret|]].
destruct(returning_preparation_witness_cache input ctxt s0 k selected after last lower child bs pl rows n bo arr tx log builder msg te fence head ws item
D Reach Tail Prior Saved ltac:(rewrite Run;exact Enough)Last Layout Link Empty Inputs Warm Group Order Floor Workspaces Cache Ret)
as[Fail|(post & Prepared & Finishes & Cached & Protect & OlderPrep)].
- now left.
- right.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ Prepared Finishes)
as(launch & launched & Path & Launch & _ & RunLaunch).
assert(ReachPost:reached Qz1d.entry_call start prepared post)
by(exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Reach Tail)Prepared)).
assert(PostTime:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finishes);lia).
assert(Fence:w2n bs<=scratchStart).
{ destruct(proj1(proj2 Forest))as(hp & Heap & Fit & Limit).
change(w2n hp<=scratchStart)in Limit;lia. }
destruct(snapshot_launch_keeps_witness_cache input ctxt s0 k lower post launch bs ws item
D PriorPlus SavedPlus ReachPost PostTime Path Fence Cached)as(LaunchCache & Keeps & OlderLaunch).
assert(TimeLaunch:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Launch)as AfterLaunch.
rewrite Ret,RunLaunch in AfterLaunch;cbn[snd]in AfterLaunch.
pose proof(evaluate_clock _ _ _ _ RunLaunch);lia. }
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _
(path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Reach Tail)) child_tail_keeps_bs Launch))as Bs.
exists launch,launched,item;split;[exact Launch|split;[exact RunLaunch|]].
split;[exact(proj2(proj2(proj2 Forest)))|split;[exact Fence|split;[exact TimeLaunch|split;[rewrite Bs;exact(proj1 Forest)|split;[exact LaunchCache|]]]]].
split;[exact(Keeps lo hi(Protect lo hi(proj1(proj2(proj2 Forest)))))|].
exact(older_cache_placed start after launch ws bs item Workspaces Cache Placed
(witness_older_frame_trans start after post launch bs OlderPrep OlderLaunch)).
Qed.
End Qz263b.

Module Qz263c.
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
Import Qzed0 Qzd8e Qz2da Qz1c1 Qz46 Qze5 Qz9e0 Qzd6b Qz2a5 Qzd8a Qz2f0 Qz2b2 Qz2d9 Qzed1 Qzec9 Qz2636 Qz12ff Qzc31 Qz17 Qz1d Qz322 Qz191 Qz1a3 Qz51 Qz60f Qz31c Qz2a3 Qz2a0 Qz5 Qz3 Qz2ff Qz19d Qz7e Qz50 Qz22.
Import Qzc61 Qz2630 Qzea7.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example exception_keeps_ws:
forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)[strlit "ws"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem quiet_start_keeps_witness_cache {F}(s t:state 64 F) child rec ret bs ws item:
mapped s ->empty_word s ->active_child s child ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
quiet_system_message s child ->w2n bs<=scratchStart ->
witness_storage_cache s bs ws item ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
witness_storage_cache t bs ws item /\
(forall lo hi,protected_witness_forest s ws bs lo hi ->protected_witness_forest t ws bs lo hi) /\
(forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros Map Empty Active Cur Frame Floor Gap Quiet Bound Cache Run.
destruct(quiet_start_keys s t child rec ret [strlit "ws"] exception_keeps_ws Map
Empty Active Cur Frame Gap Quiet Run)as(Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Words:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Older;apply Keep.
pose proof Frame as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
split.
- intros i In Eq.
assert(i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Older by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite frame_slot_offset in Older by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- exact(witness_cache_word_frame s t bs bs ws item Cache (N.le_refl _) Domain Byte
(Keys _ (or_introl eq_refl)) (fun a _=>Words a)).
- split;[|exact Words].
intros lo hi Forest;exact(protected_witness_forest_frame s t ws bs lo hi Forest
(Keys _ (or_introl eq_refl))(fun a _=>Words a)).
Qed.

Theorem quiet_launch_driver_witness_cache input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start process_launch_tail s ->lower<=clock s ->
active_child s child ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
quiet_system_message s child ->w2n bs<=scratchStart ->
witness_storage_cache s bs ws item ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached process_launch_tail s (function_body guestFn_frame_start)en /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached process_launch_tail s driver head /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
active_message_tables head bs pl rows n bo arr tx log builder msg fence first /\
witness_storage_cache head bs ws item /\
(forall lo hi,protected_witness_forest s ws bs lo hi ->protected_witness_forest head ws bs lo hi) /\
witness_older_frame start s head bs.
Proof.
intros D start Prior Saved Site Time Active Tables Quiet Bound Cache Run.
destruct(launch_driver_table_path input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first
D Prior Saved Site Time Active Tables Run)
as(en & mid & rv & head & last & out & Entry & Start & Body & Driver & Head & Drive & End & Live).
destruct(initialized_launch_record input ctxt s0 k lower s child D Prior Saved Site Time Active)
as(rec & Frame & Cur & Floor & Gap).
assert(Map:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ _ D)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Entry)as At.
assert(Empty:empty_word en).
{ exact(installed_frame_words input ctxt s0 k Qz1d.entry_call (function_body guestFn_frame_start)en
(strlit "evm_empty") D At ltac:(cbn;auto)). }
pose proof(f_equal (@globals _ _) Start:globals en=globals s)as Gl.
assert(Ev:active_child en child)by(unfold active_child;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:quiet_system_message en child)by(change(quiet_system_message(state_frame en)child);now rewrite Start).
destruct(quiet_start_keeps_witness_cache en mid child rec rv bs ws item
(path_mapped _ _ _ _ Map At) Empty Ev Rec Frame Floor Gap Q Bound
(witness_cache_state_frame s en bs ws item Start Cache) Body)as(Cached & Preserve & Words).
exists en,mid,rv,head,last,out;split;[exact Entry|split;[exact Body|split;[exact Driver|
split;[exact Drive|split;[exact End|split;[exact(Live Quiet)|]]]]]].
split;[exact(witness_cache_state_frame mid head bs ws item Head Cached)|].
split.
- intros lo hi Forest.
apply(witness_forest_state_frame mid head ws bs lo hi Head),Preserve.
exact(witness_forest_state_frame s en ws bs lo hi Start Forest).
- destruct(evaluate_invariants _ _ _ _ Body)as(Domain & _ & Byte & _).
refine(witness_older_frame_trans start s en head bs (witness_older_frame_state start s en bs Start) _).
exact(witness_older_frame_trans start en mid head bs
(witness_older_frame_words start en mid bs Domain Byte(fun a _=>Words a))
(witness_older_frame_state start mid head bs Head)).
Qed.
End Qz263c.

Module Qz263d.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1221 Qz10dd Qz1143 Qz34f Qz2f4 Qz46c Qz322 Qz263c Qz99b Qzc61 Qz1d Qz7e Qz19d Qz1a3 Qz60f Qz31c Qzd6b Qzdb Qzc31 Qz2a3 Qz50 Qz5 Qz3 Qzd8e Qzd8a Qzea7.

Open Scope N_scope.

Local Definition outside_launch f:=outside_driver f || bool_decide(f=strlit "run_frames").

Local Example system_launch_site_is_unique:
forallb(excluded_entry at_start_tail outside_launch)(functions guestAst)=true /\
forallb(excluded_entry (fun q=>negb(separated at_start_tail outside_launch q))
(outside_names above_system))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated at_start_tail outside_launch q))
(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem unique_system_launch {F}(sys s t:state 64 F):
code sys=guest_table ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail s ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail t ->s=t.
Proof.
destruct system_launch_site_is_unique as(A & B & C).
exact(unique_system_site_outside outside_launch at_start_tail process_launch_tail sys s t A B C eq_refl).
Qed.

Theorem matched_quiet_driver_witness_forest input ctxt s0 k sys original launch launched
lower child bs pl rows n bo arr tx log builder msg fence first ws item lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail original ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail launch ->
lower<=clock original ->evaluate(process_launch_tail,original)=(Some(panSem.Return(ValWord child)),launched) ->
witness_storage_cache original bs ws item ->protected_witness_forest original ws bs lo hi ->
active_child launch child ->active_message_tables launch bs pl rows n bo arr tx log builder msg fence first ->
quiet_system_message launch child ->w2n bs<=scratchStart ->
exists head last out,
reached process_launch_tail launch driver head /\evaluate(driver,head)=(Some(panSem.Return out),last) /\
state_frame launched=state_frame last /\
active_message_tables head bs pl rows n bo arr tx log builder msg fence first /\
witness_storage_cache head bs ws item /\protected_witness_forest head ws bs lo hi /\
witness_older_frame start launch head bs.
Proof.
intros D start Prior Saved Sys Original At Time Run Cache Forest Active Tables Quiet Bound.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ _ _ D). }
pose proof(unique_system_launch sys original launch (path_code _ _ C _ _ Sys)Original At)as Same.
subst original.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Visit.
destruct(quiet_launch_driver_witness_cache input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log builder msg fence first ws item
D Prior Saved Visit Time Active Tables Quiet Bound Cache Run)
as(en & mid & rv & head & last & out & _ & _ & Reach & Driver & Frame & Group & Cached & Protect & Older).
exists head,last,out;exact(conj Reach(conj Driver(conj Frame(conj Group(conj Cached(conj(Protect lo hi Forest)Older)))))).
Qed.
End Qz263d.

Module Qz263e.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import Qz4b9 Qz7e Qz5f2 Qz5 Qz3 Qz46c Qz46a Qz19d Qz1a3 Qz1143 Qz2f4 Qz431 Qz2a3.
Lemma child_tail_preparation_site {F}(s:state 64 F):
reached process_child_tail s preparation s.
Proof.
change(reached(Seq Skip(Seq preparation prepared))s preparation s).
eapply reached_child;[|apply seq_left_run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity].
Qed.

Example preparation_excludes_prepared:excludes_site prepared_mark outside_preparation preparation=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reached_prepared_normal {F}(en post:state 64 F):
code en=guest_table ->reached process_child_tail en prepared post ->exists mid,evaluate(preparation,en)=(None,mid).
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Step & Rest)];[discriminate Bad|].
change(child_run(Seq panLang.Skip(Seq preparation prepared))en q u)in Step;destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & Skip)].
{ destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(q & u & Bad & _)];[discriminate Bad|inversion Bad]. }
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(q & u & Edge & Fin)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Run)];[|now exists u].
pose proof(excluded_reach prepared_mark outside_preparation (proj1 prepared_unique_tables) preparation en prepared post C preparation_excludes_prepared Fin)as Bad;discriminate Bad.
Qed.
End Qz263e.

Module Qz263f.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qzd6b Qz1f40 Qz263b Qz2635 Qzcdb Qzc62 Qz3 Qzd68 Qzd8a Qz12fe Qz263d Qz2a3 Qz60f Qzd8e Qze9c Qz19d Qz263e Qz7e Qz9ff Qz12f9 Qz50 Qz40a Qzd77 Qz322 Qz4b9 Qz1a3 Qz5 Qz1d Qz112e Qz1221 Qz1143 Qzc31.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem placed_cache_quiet_head input ctxt s0 k lower b first fin rv
after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->
reached beacon_call_site b body first ->state_frame first=state_frame b ->
lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->
reached body first process_child_tail after ->reached process_child_tail after prepared post ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->
reached process_launch_tail launch driver head ->
evaluate(driver,head)=(Some(panSem.Return ret),last) ->
active_child launch child ->quiet_system_message launch child ->
message_tables_owning launch bs tx msg fence tab
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence tab)packet stop) ->
exists ws lo hi item,
initialized_witness_bounds lo hi /\witness_cache_after_workspaces start ws /\
lower<=clock head /\w2n bs<=scratchStart /\
witness_storage_cache head bs ws item /\block_witness_forest head ws bs lo hi /\
cache_placed head ws bs.
Proof.
intros D start Prior Saved Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own.
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(path_code _ _ C _ _ Sys)as Cfirst.
assert(Early:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(placed_cache_launch input ctxt s0 k first lower D Sys Early Prior Saved)
as(beacon & entry & ws & block & lo & hi & Visit & Site & InitFrame & Choice & Base & Workspace & FromEntry).
pose proof(unique_beacon_call_state start beacon b C Visit Beacon)as Same;subst beacon.
destruct(FromEntry first Call Frame fin rv Time Run)as(other & tailfin & frame & Other & Tail & Cases).
assert(other=after).
{ apply(unique_system_preparation first other after Cfirst).
- exact(reached_trans _ _ _ _ _ _ Other(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ At(child_tail_preparation_site after)). }
subst other.
destruct Cases as[(Raised & finish & Exit)|(original & launched & item & Orig & Returns & End & Limit & Before & Bs & Cache & Forest & Placed)].
{ destruct(reached_prepared_normal after post (path_code _ _ Cfirst _ _ At)Prepared)as(mid & Normal).
congruence. }
pose proof(reached_trans _ _ _ _ _ _ At Orig)as OrigAt.
pose proof(reached_trans _ _ _ _ _ _ At Launch)as LaunchAt.
pose proof(unique_system_launch first original launch Cfirst OrigAt LaunchAt)as Same;subst original.
pose proof Own as(hp & old & fresh & warm & Ptr & Align & Fit & BsBefore & TxBefore & Fence & Msg & Arr & Slot & _).
rewrite Bs in Slot;injection Slot as SameBlock;subst block.
assert(Active:active_message_tables launch bs pl rows n bo arr tx log builder msg fence tab).
{ exact(narrow_message_tables launch bs tx msg fence tab _
(message_table_regions bs pl rows n bo arr tx log builder fence tab) (fun _ _ W=>or_introl W) Own). }
assert(PriorPlus:unpaired_releases_from Qz1d.entry_call start(lower+1))
by(intros p x f args p0 ls sh C0 S A E B;exact(Prior p x f args p0 ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:saved_pair_words Qz1d.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
rewrite RunLaunch in Returns;injection Returns as FrameWord ExitState.
subst frame launched.
destruct(matched_quiet_driver_witness_forest input ctxt s0 k first launch launch launched_child
lower child bs pl rows n bo arr tx log builder msg fence tab ws item lo hi D PriorPlus SavedPlus Sys LaunchAt LaunchAt
Before RunLaunch Cache Forest Child Active Quiet Limit)
as(driver_entry & final & value & DriverAt & Exec & Same & Tables & Cached & Protected & Older).
assert(driver_entry=head).
{ apply(unique_system_driver first driver_entry head Cfirst).
- exact(reached_trans _ _ _ _ _ _ LaunchAt DriverAt).
- exact(reached_trans _ _ _ _ _ _ LaunchAt Head). }
subst driver_entry.
assert(HeadTime:lower<=clock head).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ LaunchAt Head))as Order.
rewrite Run,Drive in Order;cbn[snd]in Order.
pose proof(evaluate_clock _ _ _ _ Drive);lia. }
pose proof Tables as(h & ls & fs & ws' & Heap & _ & Max & Block & Tx & Gap & Message & Table & Key & _).
assert(Alloc:allocated_through(w2n bs)(globals head))by(exists h;split;[exact Heap|lia]).
pose proof(older_cache_placed start launch head ws bs item Workspace Cache Placed Older)as AtHead.
exists ws,lo,hi,item;exact(conj Base(conj Workspace(conj HeadTime(conj Limit
(conj Cached(conj (conj Key(conj Alloc(conj Protected End)))AtHead)))))).
Qed.
End Qz263f.

Module Qz2640.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz90 Qz1553 Qzf0b Qz5 Qz162.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import panLang.
Import finite_map alist.
Import extra.
Import asm.
Import Base.
Import panSem.
Import panProps.
Import list.
Import pan_commonProps.
Import lemmas.
Import alignment.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import Permutation.
(* Sources separated from the live runtime layout are apart from every runtime group table of any state with the same memory. *)
Lemma runtime_combine {F}(t:state 64 F)bs tx msg fence first (owns X Y:word 64->N->Prop):
runtime_tables_owning t bs tx msg fence first (fun p k=>owns p k \/X p k) ->
runtime_tables_owning t bs tx msg fence first Y ->
runtime_tables_owning t bs tx msg fence first (fun p k=>owns p k \/(X p k \/Y p k)).
Proof.
intros(hq & old2 & fresh2 & warm2 & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl2 & Tr2 & Wa2 & G2 & ND & Bounds)
(hp & old & fresh & warm & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & BlT & TrT & WaT & GT & _ & Fit).
assert(Eo:old2=old).
{ apply(reusable_bound_rows_agree t hq hp bs _ _ _ Bl2 BlT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(reusable_bound_rows_agree t hq hp tx _ _ _ Tr2 TrT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(reusable_bound_rows_agree t hq hp msg _ _ _ Wa2 WaT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.
exists hq,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G2)]|split;[exact ND|]].
- intros r I;destruct(proj1 G2 r I)as(R & Ap);split;[exact R|].
intros b len c k[O|[S|Z]]J.
+ exact(Ap b len c k(or_introl O)J).
+ exact(Ap b len c k(or_intror S)J).
+ exact(proj2(proj1 GT r I)b len c k Z J).
- intros b len [O|[S|Z]];[exact(Bounds b len(or_introl O))|exact(Bounds b len(or_intror S))|].
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact(Fit b len Z).
Qed.

Lemma runtime_subset {F}(s:state 64 F)bs tx msg fence first (owns X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first X ->
(forall p k,owns p k ->X p k) ->runtime_tables_owning s bs tx msg fence first owns.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds) Sub.
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(Sub b k O))]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l O P;exact(Ap b k c l(Sub b k O)P)].
Qed.
End Qz2640.

Module Qz2641.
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
Import Qzc2d Qz25eb Qz1f39 Qz3 Qz19fe Qz1 Qz18b6 Qz17 Qz67e Qz5 Qz67b Qz9fd Qz14ec Qz162 Qz9f7 Qz165c Qz4b Qzc31.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* A writer either reuses the original array or starts its replacement
   at the current heap frontier. Only the latter extends the footprint. *)
Theorem scan_cache_setter_origin {F}(s t:state 64 F)hp ws item owns key value ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
sourceBase<=w2n ws ->witness_storage_cache s hp ws item ->apart_from owns item ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owned_query 32 (witness_cache_regions ws owns) key ->
has_word s(strlit "t")(table_address item) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop arrays,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws(replace_arrays item arrays) /\apart_from owns(replace_arrays item arrays) /\
(replace_arrays item arrays=item \/w2n hp<=w2n(array_keys arrays)) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low C Away Bounds Query T K V Run.
destruct(witness_cache_setter_retains_regions s t hp ws item owns key value ret M H A Limit Low C Away Bounds Query T K V Run)
as(stop & arrays & Ptr & Align & Span & Final & Sep & Keep).
exists stop,arrays;refine(conj Ptr(conj Align(conj Span(conj Final(conj Sep(conj _ Keep)))))).
destruct C as(_ & _ & Width & Older & Ready).
destruct Final as(_ & _ & _ & _ & New).
refine(setter_array_origin s t hp stop item (replace_arrays item arrays)(witness_cache_regions ws owns)key value ret
Ready New eq_refl _ _ _ _ H A Limit M T K V Run).
- intros b len c n [(-> & ->)|Own] Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(instance_span s hp item _ _ Ready Seg));lia.
- intros b len [(-> & ->)|Own];[|exact(Bounds b len Own)].
pose proof(proj2(instance_span s hp item _ _ Ready (or_introl(conj eq_refl eq_refl)))).
unfold sourceBase in Low;lia.
- rewrite Width;exact(proj2 Query).
- rewrite Width;exact(proj1 Query).
Qed.

Lemma scan_cache_relocated {F}(s t:state 64 F)hp top pl bs msg (X:word 64->N->Prop) item q:
heap_ptr_at s hp ->heap_ptr_at t top ->w2n msg+176<=w2n hp ->
instance_ready t top q ->table_address q=table_address item ->
(q=item \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
cache_locations pl bs msg item ->(forall b len,scan_high_arrays msg item b len ->X b len) ->
cache_locations pl bs msg q /\forall b len,scan_high_arrays msg q b len ->read_mark_regions s t X b len.
Proof.
intros H P M Ready Addr Shift Loc Old.
split.
- intros b len J;destruct(relocated_index_segment t hp top item q b len Ready Addr Shift J)as[Was|New];[exact(Loc b len Was)|right;lia].
- intros b len (J & L);destruct(relocated_index_segment t hp top item q b len Ready Addr Shift J)as[Was|New].
+ left;exact(Old b len(conj Was L)).
+ right;destruct Ready as(Base & _ & Wide & Live).
destruct(table_contents_segments t top _ _ _ _ Live Base Wide b len J)as(A & B & C).
split;[exact A|split;[exact B|split;intros h Ph;unfold heap_ptr_at in *;[rewrite H in Ph|rewrite P in Ph];now injection Ph as <-]].
Qed.
End Qz2641.

Module Qz2642.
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
Import Qz2a0 Qz2641 Qz1250 Qz3 Qz1 Qzfb8 Qz16f6 Qz17 Qz67e Qzffd Qz9ac Qz1cb7 Qz51 Qz12cf Qz5 Qz67b Qz9fd Qz162 Qz9f7 Qz5f Qz1658 Qz165c Qz4b Qzc31 Qz20ef.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Retain the identity of the old array on the hit and in-place paths.
   The growth frontier is measured before the public decoder. *)
Theorem scan_trie_origin {F}(e t:state 64 F) root hp fp sp ws item owns v:
mapped e ->has_word e(strlit "root")root ->witness_storage_cache e hp ws item ->arena_pointers e hp fp sp ->ordered_arenas hp fp sp ->
w2n hp<=w2n heap_limit ->sourceBase<=w2n ws ->apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owned_query 32(witness_cache_regions ws owns)root ->
evaluate(function_body guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
exists top next,heap_ptr_at t top /\w2n hp<=w2n top<=w2n heap_limit /\witness_storage_cache t top ws next /\
table_address next=table_address item /\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros M Hr Cache P O Lim Ws Ap Bound Key Run.
destruct trie_tables as(Tdec & Tset & Rget).
unfold guestFn_ws_storage_trie in Run;cbn[function_body]in Run.
destruct(dec_peel _ _ _ _ e t _ Run ltac:(discriminate))as(val & u & Ev & _ & Run1 & Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as <-.
set(e1:=set_var(strlit "t")(ValWord(table_address item))e)in *.
destruct(returning_local_binding _ _ _ _ _ e1 u v Run1)as(b1 & ls1 & rt1 & mv & mid & last & En1 & G1 & Edge1 & Tail1 & Eu).
destruct(Qz16f6.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1 & Gm1 & Dm1 & Bm1 & Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in * end.
assert(Mn1:memory_globals n1=memory_globals e)by(unfold n1,memory_globals;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=guest_table)by exact Cm1.
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1 & _ & Bu1 & _).
subst t u;exists hp,item.
assert(G:globals u1=globals e)by exact(f_equal snd(eq_trans Du Mn1)).
split;[unfold heap_ptr_at;cbn;rewrite G;exact(proj1 P)|split;[lia|split;[|auto]]].
apply(cache_transfer e _ hp ws item);[unfold memory_globals in *;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Cache].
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
destruct(scan_cache_setter_origin e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)
as(stop3 & arrays & P3' & Al3 & Span3 & CacheZ & ApZ & Origin & KeepZ).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(mapped_preserved _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1 & _ & Br1 & _).
subst t u last u3.
exists stop3,(replace_arrays item arrays).
assert(G:globals last2=globals z3)by exact(f_equal snd Dr).
split;[unfold heap_ptr_at;cbn;rewrite G;exact P3'|split;[lia|split]].
+ apply(cache_transfer z3 _ stop3 ws (replace_arrays item arrays));[unfold memory_globals in *;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|exact CacheZ].
+ split;[reflexivity|destruct Origin as[E0|L];[now left|right;change(w2n hp<=w2n(array_keys arrays));lia]].
Qed.
End Qz2642.

Module Qz2643.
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
Import Qzc2d Qz66d Qz20f6 Qz1f3a Qz1f40 Qz20fc Qz25eb Qz2641 Qz2642 Qz1eea Qz1f39 Qz20fb Qz20f1 Qz20f5 Qz20e0 Qz20f4 Qz20f0 Qzc62 Qz3 Qz19fe Qz1 Qz437 Qz436 Qz22 Qz18b6 Qzea5 Qz400 Qz17 Qz2ff Qz60f Qz62f Qz67e Qz20ee Qzc60 Qz13d7 Qz7e Qz12f9 Qz50 Qz12cf Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz13d8 Qz165e Qz18d0 Qz1d85 Qz162 Qz9f7 Qz5f Qz165c Qz4b Qzc31.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem scan_trie_window {F}(e t:state 64 F)root hp fp sp ws item (owns:word 64->N->Prop) v:
mapped e ->has_word e(strlit "root")root ->witness_storage_cache e hp ws item ->
arena_pointers e hp fp sp ->ordered_arenas hp fp sp ->
w2n hp<=w2n heap_limit ->sourceBase<=w2n ws ->
apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
88<=w2n root ->w2n root+32<=w2n ws ->
evaluate(cache_body,e)=(Some(panSem.Return v),t) ->
exists top next,heap_ptr_at t top /\w2n hp<=w2n top<=w2n heap_limit /\witness_storage_cache t top ws next /\
table_address next=table_address item /\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros M R C A O Lim Low Sep Bounds L U Run.
set(X:=fun (b:word 64) len=>owns b len \/ (b=n2w 88 /\len=w2n ws+40-88)).
pose proof C as(_ & _ & _ & Before & Ready).
assert(Apart:apart_from X item).
{ intros b len c k [I|(-> & ->)] Sg;[exact(Sep b len c k I Sg)|].
left;pose proof(proj1(instance_span e hp item c k Ready Sg));change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [I|(-> & ->)];[exact(Bounds b len I)|].
pose proof(proj2(instance_span e hp item _ _ Ready (or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
(* A final unaligned query word can extend into the read-only ws
      header. Its full extent is still below the first cache segment. *)
assert(Query:owned_query 32 (witness_cache_regions ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a (j & J & ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;right;split;reflexivity|].
unfold contained_word;rewrite(query_cell_address root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod (w2n root+j)8 ltac:(discriminate));lia. }
exact(scan_trie_origin e t root hp fp sp ws item X v M R C A O Lim Low Apart Valid Query Run).
Qed.

Theorem scan_reader_origin input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys cache_reader_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->witness_storage_cache s hp ws item ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
published_witness_forest s ws lo hi ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->
evaluate(cache_reader_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\table_address next=table_address item /\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(trie_route s t ret (proj1 Ms) Run)as(x & z & v & Read & Frame & Get & Cases).
assert(H:heap_ptr_at x hp)by(change(heap_ptr_at(state_frame x)hp);rewrite Frame;exact(proj1 A)).
destruct(returning_account_witness_keeps_storage_cache_sr input ctxt s0 k sys x z lower hp hp ws item v D Sys
(reached_trans _ _ _ _ _ _ At Read) U P H (conj(N.le_refl _)(proj1(proj2 O))) Work (witness_cache_frame_eq s x hp ws item Frame WC) Get
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Read Run Get)))as(h & Hz & Bz & Cz & _).
destruct Cases as[Done|(e & y & u & last & out & Into & Entry & Call & Site & Next & Body & Exit)].
- exists h,item;split;[change(heap_ptr_at(state_frame t)h);rewrite Done;exact Hz|exact(conj(witness_cache_frame_eq z t h ws item Done Cz)(conj eq_refl(or_introl eq_refl)))].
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
destruct Ae as(h0 & f & p & Ar & Ord).
assert(h0=h)by(unfold heap_ptr_at in He;unfold arena_pointers in Ar;rewrite He in Ar;destruct Ar as[P0 _];now injection P0);subst h0.
pose proof(published_account_leaf_interval s hp ws nib lo hi Ms (proj1 A)
(proj1(proj2 O)) Layout Forest (proj1 Work) Nib Room)as Leaf.
destruct(trie_root_window s e hp fp sp lo hi ws empty code_hash Ms A O ltac:(lia)
Default Hash Leaf Lo Hi EL EH Into)as(rootKey & R & L & U0).
assert(Low:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
destruct(scan_trie_window e y rootKey h f p ws item (fun _ _=>False) out (path_mapped _ _ _ _ Ms Into) R
(witness_cache_frame_eq z e h ws item Entry Cz) Ar Ord (proj1(proj2 Ord)) Low
ltac:(intros b len d size I;contradiction) ltac:(intros b len I;contradiction) L U0 Call)
as(top & next & Hy & Grow & Cy & Addr & Shift).
assert(Hu:heap_ptr_at u top)by(change(heap_ptr_at(state_frame u)top);rewrite Next;exact Hy).
destruct(trie_tail input ctxt s0 k sys u last lower top ws next ret D Sys (reached_trans _ _ _ _ _ _ At Site) U P Work Hu (proj2 Grow)(witness_cache_frame_eq y u top ws next Next Cy) Body
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Site Run Body)))as(fin & Hf & Cf).
exists fin,next;split;[change(heap_ptr_at(state_frame t)fin);rewrite Exit;exact Hf|refine(conj(witness_cache_frame_eq last t fin ws next Exit Cf)(conj Addr _))].
destruct Shift as[Eq|Above];[now left|right;lia].
Qed.

Theorem after_mark_origin input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->witness_storage_cache s hp ws item ->
reader_ready s ws ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\table_address next=table_address item /\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros D start main Sys At U P Work H WC ((h & fp & sp & A & O) & Layout & lo & hi & empty & code_hash & Forest & Default & Hash & Lo & Hi & EL & EH) Run Time.
unfold heap_ptr_at in H.
assert(Same:h=hp)by(unfold arena_pointers in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_ & _ & _ & nib & K & Room).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark s D Sys At)as Eq.
destruct(returning_local_binding _ _ _ _ _ s t ret Run)as(b & ls & rt & v & z & last & En & Get & Edge & Tail & Exit).
assert(Decl:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & L & _);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in *.
assert(Path:reached after_storage_mark s cache_reader_body e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:published_witness_forest e ws lo hi).
{ apply(published_witness_forest_frame s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(scan_reader_origin input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item v D Sys
(reached_trans _ _ _ _ _ _ At Path) U P Work (witness_cache_frame_eq s e hp ws item eq_refl WC) A O Layout Fe
(eq_trans Eq K) Room Default Hash Lo Hi EL EH Get Cut)as(top & next & Ptr & Ready & Away).
assert(Frame:state_frame t=state_frame z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;reflexivity. }
exists top,next;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Ptr|exact(conj(witness_cache_frame_eq z t top ws next Frame Ready)Away)].
Qed.

Theorem scan_cache_miss input ctxt s0 k sys s t lower hp ws item ret pl bs msg (X:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->witness_storage_cache s hp ws item ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n hp<=w2n heap_limit ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->
cache_placed s ws bs ->cache_locations pl bs msg item ->
(forall b len,scan_high_arrays msg item b len ->X b len) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
cache_placed t ws bs /\
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\
cache_locations pl bs msg next /\cache_carry hp item next /\
forall b len,scan_high_arrays msg next b len ->read_mark_regions s t X b len.
Proof.
intros D start main Sys At U P Work H Ready Bs Limit PW BM Fit Placed Loc Old Run Time.
pose proof Placed as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
assert(Block:Qzc62.block_witness_forest s ws bs beg last).
{ refine(forest_graph_frame s s ws bs beg last bound kinds live child Graph Bs _ (proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
pose proof(system_reader_ready input ctxt s0 k sys s lower ws bs beg last D Sys At U P Work
(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)) Min Block)as Reader.
split.
- exact(proj1(after_mark_cache_placement input ctxt s0 k sys s t lower hp ws item (fun _ _=>False) ret pl bs msg D Sys At U P Work
H Ready Limit PW BM Fit Placed Loc Reader ltac:(intros b len d size I;contradiction) ltac:(intros b len I;contradiction) Run Time)).
- destruct(after_mark_origin input ctxt s0 k sys s t lower hp ws item ret D Sys At U P Work H Ready Reader Run Time)
as(top & next & Ptr & New & Addr & Shift).
pose proof New as(_ & _ & _ & _ & Live).
destruct(scan_cache_relocated s t hp top pl bs msg X item next H Ptr Fit Live Addr Shift Loc Old)as(L & Keep).
exists top,next;refine(conj Ptr(conj New(conj L(conj _ Keep)))).
intros Y Away Bounds b len c w J Seg.
destruct(relocated_index_segment t hp top item next c w Live Addr Shift Seg)as[Was|After].
+ exact(Away b len c w J Was).
+ left;pose proof(Bounds b len J);lia.
Qed.
End Qz2643.

Module Qz2644.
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
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz14be Qz164f Qz6b5 Qz13e7 Qz14e9 Qz14f3 Qzdb Qz164e Qz164a Qzefa Qz1a27 Qz19b6 Qz1445 Qz67b Qz9fd Qz1a11 Qz19d1 Qz19fa Qz1a08 Qz19f8 Qz19f9 Qz162 Qzd66 Qz1444.
Open Scope N_scope.

Import panLang.
(* Select one actual directory. Unrelated ghost records from other
   valid catalogs do not describe the reads of this invocation. *)
Definition private_scan_frame {F}(en:state 64 F)hp (bs:word 64) buf dir packet X r ix item:Prop:=
exists origin registry R ks ns ord half parts records zones,
let kept:=storage_index_private_reads en hp dir registry R ks ns ord half parts records zones in
xgroup_inv X origin en hp registry R packet /\private_storage_apart registry R records zones /\
catalog_directory en hp dir parts records zones /\sourceBase<=w2n dir /\
accounts_at en hp dir(prot_regions registry R X)(acc_vals registry)ks ns ord half /\
(forall b len,instance_segments ix b len ->catalog_protected_region parts records zones b len) /\
apart_from kept r /\apart_from kept item /\
forall b len,kept b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b /\segment_apart b len buf 64.

Definition cache_directory_packet {F}(en:state 64 F)hp (bs:word 64) buf dir packet X r item:Prop:=
forall ix,FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready en hp ix ->private_scan_frame en hp bs buf dir packet X r ix item.

Definition cache_registered {F}(en:state 64 F)(bs:word 64) dir packet X item hp parts records zones:=
indexed_storage_scan_ownership X en dir packet hp parts records zones /\
forall p k,instance_segments item p k ->
w2n p+k<=w2n bs \/ (X p k /\catalog_protected_region parts records zones p k).

Theorem cache_private_frame {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X r item:
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (cache_registered en bs dir packet X item) ->
account_scan_workspace en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
88<=w2n bs ->heap_ptr_at en hp ->retained_read_row en hp bo bo bs r ->
cache_directory_packet en hp bs buf dir packet X r item.
Proof.
intros (Runtime & h & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & ((origin & registry & R & Group & Accounts & Private) & st & Named & SizeSt & ProtectedSt) & Safe) & IX)
(_ & Xbuf & Prefix & Index & _) Bound End BsLow Ptr (_ & (_ & Field) & _ & _ & _ & Re & _) x Nx Rx.
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(st=x)by(apply(reusable_address_unique en hp hp st x(fresh_instance_is_reusable en hp st(proj1 ProtectedSt))(fresh_instance_is_reusable en hp x Rx));rewrite Nx in Named;now injection Named);subst st.
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro en hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member en bs _ _ account_index_table B Member)as(xs & row & ys & Eq & Slot & W & Str).
assert(Old:List.In row old)by(rewrite Eq;apply in_elt).
assert(InR:List.In row(old++fresh))by(apply in_or_app;auto).
pose proof(Strong row InR(or_introl Old))as RR.
assert(Lo:catalog_address_floor dir records zones(w2n bs)).
{ destruct Floor as(D & Rec & Z);split;[lia|split;[intros ad A;specialize(Rec ad A);lia|intros ad k b size A J;specialize(Z ad k b size A J);lia]]. }
assert(Buf:catalog_protected_region parts records zones buf 64)by(exact(proj1(proj2(proj2(proj2 Regions))))).

pose proof(proj2 Slot)as V;change(gas_cell en bs 72=Word(table_address row))in V.
assert(row=r)by(apply(reusable_address_unique en hp hp row r(fresh_instance_is_reusable en hp row RR)Re);congruence);subst r.
exists origin,registry,R,ks,ns,ord,half,parts,records,zones.
refine(conj Group(conj Private(conj Dir(conj Addr(conj AT(conj(proj2 ProtectedSt)_)))))).
assert(Low:forall b len,storage_index_private_reads en hp dir registry R ks ns ord half parts records zones b len ->w2n bs<=w2n b).
{ intros b len Kept;exact(storage_private_reads_floor X origin en hp dir registry R ks ns ord half parts records zones packet (w2n bs)(w2n arr+128-88) Group AT Dir Lo Prefix ltac:(lia) b len Kept). }
split.
- intros b len p size Kept Piece.
exact(storage_private_reads_apart X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir
(Index hp row H RR(or_introl(proj2 Slot))p size Piece)(Sep row InR p size Piece)b len Kept).
- split.
+ intros b len p size Kept Piece;destruct(Safe p size Piece)as[Early|(Xp & Prot)].
* right;specialize(Low b len Kept);lia.
* exact(storage_private_reads_apart X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir Xp Prot b len Kept).
+ intros b len Kept;destruct(storage_private_reads_bounds X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Kept)as(L & Size & Last).
exact(conj L(conj Size(conj Last(conj(Low b len Kept)(storage_private_reads_apart X origin en hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xbuf Buf b len Kept))))).
Qed.
End Qz2644.

Module Qz2645.
Import Qz1758 Qz11fa.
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
Import Qz1460 Qz67b Qz183 Qz162 Qz46 Qz9fd Qz39b Qz5f5 Qz5f6 Qz1d Qz17 Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz1532 Qz14bc Qz152b Qz1530 Qz1523 Qz14bb Qz1525 Qz14f3 Qz14be Qz14f2 Qz14bd Qz66d Qz14eb Qz1467 Qz148f Qz153b Qz1490 Qz9dc Qz13e6 Qz5f7.
Open Scope N_scope.
Import Qz174c Qzf0b Qz1554 Qz889 Qzc30 Qz6b0 Qzd66 Qz183 Qz154e Qzd62 Qz150d Qz14f3 Qzc2d Qz6b5 Qzd6c Qz67e Qz1430 Qz14f2 Qzefa Qzdb Qz1444 Qzd63.
Import Qz14ef Qz1753 Qz174d Qz1751.
Import Qz1754 Qz153c Qz154c Qz14d5 Qz14e3 Qz152b.
Import Qz1757 Qz1756 Qz1755 Qz1531 Qz146a Qz13e7 Qz1752 Qz1443 Qz14e9.
Import Qz1759 Qz175b Qzd6b Qz14f1.
Import Qz175c Qz18aa Qz19b2 Qz15cb Qz109f Qz12dd Qz100d Qz65a Qz659.
Import Qz19b3 Qz19b4 Qz18b4 Qz19b5.
Import Qz19b6 Qz19e2.
Import Qz1a02.
Import Qz1a0b Qz1a0d.
Import Qz1a0f Qz1967 Qz1a10.
Import Qz1a11 Qz1968 Qz1a0e Qz1a0c Qz7f.
Import Qz9f7.
Import Qz13e5 Qz1654 Qz6b3 Qz1a3b Qz1445 Qz19fe Qz2f5 Qz1427.
Import Qz1a3c Qz1a03.
Lemma storage_peer_region_cases {F}(s:state 64 F)bs tx msg os fs ws ix b len:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
storage_peer_region s bs tx msg b len ->
(b=bs /\len=80) \/(b=tx /\len=72) \/(b=msg /\len=176) \/(b=table_address ix /\len=88) \/
exists q,List.In q((os++fs)++ws) /\b=table_address q /\len=88 /\gas_cell s bs 72<>Word b.
Proof.
intros B T W Name [Block|[Transaction|[Message|(p & -> & -> & Different & [Bound|Global])]]];try tauto.
- right;right;right;right;destruct Bound as(as0 & ts & ms & Ba & Ta & Wa & J).
assert(Origin:exists q,List.In q((os++fs)++ws) /\table_address p=table_address q).
{ apply in_app_or in J as[J|J];[apply in_app_or in J as[J|J]|].
- destruct(bound_row_address_origin s s bs _ _ _ B Ba (fun _ _=>eq_refl)p J)as(q & I & E);exists q;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(bound_row_address_origin s s tx _ _ _ T Ta (fun _ _=>eq_refl)p J)as(q & I & E);exists q;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(bound_row_address_origin s s msg _ _ _ W Wa (fun _ _=>eq_refl)p J)as(q & I & E);exists q;split;[apply in_or_app;right;exact I|exact E]. }
destruct Origin as(q & I & E);exists q;auto.
- right;right;right;left;rewrite Name in Global;injection Global as <-;auto.
Qed.
End Qz2645.

Module Qz2646.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz1aa0 Qz1454 Qz13d8 Qz13d7 Qzaea Qz891 Qz31c Qzc77 Qz1d Qz9b3 Qz436 Qz5f2 Qzcab Qz31f Qz316.
Import Qz437 Qz22 Qz9e3 Qz60f Qz43d Qz319.
Import Qz1f2f Qz1f30 Qz15ce Qz9ff.
End Qz2646.

Module Qz2647.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz1aa0 Qz1454 Qz13d8 Qz13d7 Qzaea Qz891 Qz31c Qzc77 Qz1d Qz9b3 Qz436 Qz5f2 Qzcab Qz31f Qz316.
Import Qz437 Qz22 Qz9e3 Qz60f Qz43d Qz319.
Import Qz1f2f Qz1f30 Qz15ce Qz9ff.
Import Qz1458 Qz13e5 Qz2646 Qz19bd Qz1654 Qz19bb.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
End Qz2647.

Module Qz2648.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz1aa0 Qz1454 Qz13d8 Qz13d7 Qzaea Qz891 Qz31c Qzc77 Qz1d Qz9b3 Qz436 Qz5f2 Qzcab Qz31f Qz316.
Import Qz437 Qz22 Qz9e3 Qz60f Qz43d Qz319.
Import Qz1f2f Qz1f30 Qz15ce Qz9ff.
Import Qz1458 Qz13e5 Qz2646 Qz19bd Qz1654 Qz19bb.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz2647 Qz19f8 Qz19e5 Qz19b6 Qz19e2 Qz19d1 Qz1654 Qzc31 Qz1655 Qzd5f Qzf80 Qz1454 Qz1445 Qz1453 Qz1669 Qz165e Qz164a Qz164e Qz164f Qz15f7 Qze1d.
End Qz2648.

Module Qz2649.
Import Qzd54 Qz680 Qz39b.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz1aa0 Qz1454 Qz13d8 Qz13d7 Qzaea Qz891 Qz31c Qzc77 Qz1d Qz9b3 Qz436 Qz5f2 Qzcab Qz31f Qz316.
Import Qz437 Qz22 Qz9e3 Qz60f Qz43d Qz319.
Import Qz1f2f Qz1f30 Qz15ce Qz9ff.
Import Qz1458 Qz13e5 Qz2646 Qz19bd Qz1654 Qz19bb.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz2647 Qz19f8 Qz19e5 Qz19d1 Qz1654 Qzc31 Qz1655 Qzd5f Qzf80 Qz1454 Qz1445 Qz1453 Qz1669 Qz165e Qz164a Qz164e Qz164f Qz15f7 Qze1d.
Import Qz1a08 Qz19f9 Qz19fa Qz2648 Qz14e9.
Import Qz1a11 Qz1a0b Qz19b6 Qz19e2.
End Qz2649.

Module Qz264a.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1445 Qz1446 Qzd6c Qz46 Qz9fd Qz67b Qz183 Qzdb Qz9f7 Qz162 Qzefd Qzf80 Qz657 Qz2f5 Qzcf7 Qze58 Qze20 Qze1d Qz3 Qz17 Qz1 Qz4b.
Open Scope N_scope.

Import Qz1a5a Qz15fe.
Theorem resident_set_retains_read_index {F}(s t:state 64 F) hp bs bo out r key value ret:
retained_read_row s hp bo out bs r ->truncate_row s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
resident_read_key hp r key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address q=table_address r /\(q=r \/ w2n hp<=w2n(array_keys(table_arrays_at q))) /\truncate_row t stop q /\retained_read_row t stop bo out bs q.
Proof.
intros Row Linked Before Bo Out H Al Limit M Supported T K V Run.
pose proof Row as(Bs & (D & Old) & BL & BH & Lo & Ready & Stride & Outside & Miss & Sep).
destruct(setter_keeps_frontier(w2n hp)s t _ M (ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run Logic.I)as(stop & Ptr & Grow).
destruct(setter_keeps_heap_alignment s t _ M (ex_intro _ hp(conj H Al))Run Logic.I)as(h & P & A).
rewrite Ptr in P;injection P as <-.
pose proof(run_keeps_key (strlit "bs") _ (proj2(proj2 fresh_call_visible)) (function_body guestFn_htab_set,s) (proj1 M) eq_refl _ _ Run)as Name.
assert(Slot:leaf_table_slot t bs 72(table_address r)).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold gas_cell;rewrite <-Old;unfold gas_cell.
apply(reusable_set_segment s t hp r key value ret Ready H Limit M T K V Run bs 80).
- exact BL.
- lia.
- exact BH.
- destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((Header & Nodes & Order) & Keys & Ends & _) & _).
unfold table_outside_segment,segment_apart;repeat split;left;lia.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(resident_query_truncate_result s t hp r key value ret Linked H Al Limit Supported M T K V Run)
as[Same|(ns & ord & high & End & _ & New)].
- pose proof(widen_truncate_row t hp stop r (proj1 Grow) Same)as Live.
exists stop,r;split;[exact Ptr|split;[exact A|split;[exact Grow|split;[reflexivity|split;[left;reflexivity|split;[exact Live|]]]]]].
exact(updated_retained_read_row s t hp stop bs bo out r r Row (proj1 Live) eq_refl eq_refl (proj1 Grow) Name Slot Bo Out (or_introl eq_refl)).
- unfold heap_ptr_at in End,Ptr;rewrite Ptr in End;injection End as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact A|split;[exact Grow|split;[reflexivity|split;[right;exact(N.le_refl _)|split;[exact New|]]]]]].
exact(updated_retained_read_row s t hp stop bs bo out r _ Row (proj1 New) eq_refl eq_refl (proj1 Grow) Name Slot Bo Out (or_intror(N.le_refl _))).
Qed.

Import Qz994 Qz50 Qz1456.
Theorem resident_record_pre_state_read_growth {F}(s t:state 64 F) hp bs bo out r key ret:
retained_read_row s hp bo out bs r ->truncate_row s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
resident_read_key hp r key ->
has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address q=table_address r /\(q=r \/ w2n hp<=w2n(array_keys(table_arrays_at q))) /\truncate_row t stop q /\retained_read_row t stop bo out bs q.
Proof.
intros Row Linked Before Bo Out H Al Limit M Supported Key Run.
destruct(returning_block_mark s t bs (table_address r) ret (proj1 M) (proj1 Row) (proj1(proj2 Row)) Run)
as(en & fin & val & k & Entry & Exit & Name & T & K & V & SetRun).
unfold has_word in Name,Key;rewrite Key in Name;injection Name as <-.
pose proof(retained_read_row_frame s en hp bo out bs r Entry Row)as RowEn.
pose proof(truncate_row_frame s en hp r Entry Linked)as LinkEn.
change(heap_ptr_at(state_frame s)hp)in H;change(mapped(state_frame s))in M;rewrite <-Entry in H,M.
destruct(resident_set_retains_read_index en fin hp bs bo out r key (n2w 1) val RowEn LinkEn Before Bo Out H Al Limit M Supported T K V SetRun)
as(stop & q & Ptr & A & Grow & Address & Place & New & Retained).
exists stop,q;split;[change(heap_ptr_at(state_frame t)stop);now rewrite Exit|split;[exact A|split;[exact Grow|]]].
split;[exact Address|];split;[exact Place|];split;[exact(truncate_row_frame fin t stop q Exit New)|exact(retained_read_row_frame fin t stop bo out bs q Exit Retained)].
Qed.
End Qz264a.

Module Qz264b.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import Qz15ce Qz17c6 Qz15c2 Qzd6c Qz9fd Qz67b Qz9f7 Qz162 Qz46 Qz183 Qz15c Qz1a5a Qzdea Qz4b Qz9fa.
Open Scope N_scope.

Theorem indexed_peer_resident_read_key {F}(s:state 64 F) hp src dst key:
reusable_instance_ready s hp src ->indexed_row_key s(table_address src)key ->
table_bytes dst=table_bytes src ->apart_from(instance_segments src)dst ->
resident_read_key hp dst key.
Proof.
destruct src as[tab size lanes [ks ns ord half]].
intros R (i & count & keys & stride & order & leaf & (_ & C) & I & (_ & K) & (_ & S) & (_ & O) & Read & ->) Width Apart.
pose proof R as(_ & _ & _ & _ & Al & _ & _ & _ & pos & next & live & slots & Lay & _ & _ & _ & Nx & Live & Shape).
destruct Lay as((KR & NR & Fit) & Before & _ & _ & Small & _ & (_ & St) & (_ & Ks) & _ & (_ & Pos) & (_ & Ord)).
cbn [table_arrays_at array_keys array_order array_nodes table_address table_stride table_lanes table_bytes array_half array_capacity] in *.
rewrite C in Pos;injection Pos as <-;rewrite K in Ks;injection Ks as Ek;subst keys;rewrite S in St;injection St as Es;subst stride;rewrite O in Ord;injection Ord as Eo;subst order.
destruct Shape as[(-> & _)|(_ & root & tag & Index & _)].
{ change(w2n i<0)in I;lia. }
destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
destruct(Rows i I)as(q & Sel & L);rewrite Read in Sel;injection Sel as <-.
pose proof(N.le_trans _ _ _ (N.lt_le_incl _ _(proj2(Live leaf L)))(proj2 Nx))as Bound.
set(len:=(2*half+1)*(8*lanes)).
assert(Seg:instance_segments (Build_table_instance tab size lanes (Build_table_arrays ks ns ord half)) ks len)by(right;left;split;reflexivity).
assert(Roof:w2n ks+len<=w2n hp).
{ destruct R as(Base & _ & Stride & Contents);exact(proj2(proj2(reusable_table_contents_segments s hp tab size _ _ Contents Base Stride ks len Seg))). }
assert(Space:w2n leaf*(8*lanes)+8*lanes<=len).
{ unfold len;rewrite <-N.mul_succ_l;apply N.mul_le_mono_r;change(w2n leaf<=2*half)in Bound;lia. }
assert(E:w2n(ks+leaf*n2w(8*lanes))%w=w2n ks+w2n leaf*(8*lanes)).
{ pose proof(w2n_lt hp).
rewrite <-(n2w_w2n leaf) at 1;rewrite word_mul_n2w,frame_slot_offset;[reflexivity|lia]. }
apply(allocated_region_supplies_resident_query hp dst (ks+leaf*n2w(8*lanes))%w lanes).
- apply aligned_iff;change(w2n(ks+leaf*n2w(8*lanes))%w mod 8=0);rewrite E.
apply aligned_iff in Al;change(w2n ks mod 8=0)in Al.
rewrite N.add_mod by discriminate;rewrite Al;replace (w2n leaf*(8*lanes))with ((w2n leaf*lanes)*8)by ring;rewrite N.mod_mul by discriminate;reflexivity.
- rewrite Width;exact Small.
- rewrite E;change(w2n leaf<=2*half)in Bound;unfold len in Roof;nia.
- intros b n p width (-> & ->) D;specialize(Apart ks len p width Seg D).
unfold segment_apart in *;rewrite E;change(w2n leaf<=2*half)in Bound;unfold len in Apart;nia.
Qed.

Import Qz1642 Qzefa Qzc30 Qz6b5 Qz6b0 Qz1 Qzf0b Qz889 Qzdb Qz4b.
Import list.
Import pan_commonProps.

Theorem indexed_transaction_key_resident_at_block_read {F}(s:state 64 F)bs tx msg fence first hp owns outer key dst:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
gas_cell s tx 32=Word outer ->indexed_row_key s outer key ->
leaf_table_slot s bs 72(table_address dst) ->reusable_instance_ready s hp dst ->
resident_read_key hp dst key.
Proof.
intros(h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds) H Field Key (_ & Block) Ready.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & At & ((_ & Tx) & Size & _)).
destruct(bound_row_nth _ _ _ 6%nat account_index_table Bl eq_refl)as(r & Ar & ((_ & R) & Width & _)).
change(gas_cell s tx 32=Word(table_address src))in Tx;rewrite Tx in Field;injection Field as <-.
change(gas_cell s bs 72=Word(table_address r))in R.
assert(I:List.In src fresh)by(eapply List.nth_error_In;exact At).
assert(J:List.In r old)by(eapply List.nth_error_In;exact Ar).
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Read:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=dst)by(apply(reusable_address_unique s hp hp r dst(proj1(proj1 Group r Read)) Ready);congruence);subst r.
apply(indexed_peer_resident_read_key s hp src dst key (proj1(proj1 Group src Member))Key).
- change(table_bytes src=20)in Size;change(table_bytes dst=20)in Width;congruence.
- apply(proj2 Group dst src Read Member);rewrite !map_app in ND;apply NoDup_app_remove_r in ND as Outer.
intro E;apply(NoDup_app_disj (map table_address old)(map table_address fresh) Outer (table_address src));[rewrite <-E;now apply in_map|now apply in_map].
Qed.

Import string.
Import mlstring.
Import Ast.
Import Qz264a Qz1445 Qze1d Qz17 Qz3 Qzdb Qz183 Qze20.
End Qz264b.

Module Qz264c.
Import list.
Import pan_commonProps.
Import Qz1758 Qz11fa.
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
Import Qz1460 Qz67b Qz183 Qz162 Qz46 Qz9fd Qz39b Qz5f5 Qz5f6 Qz1d Qz17 Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz1532 Qz14bc Qz152b Qz1530 Qz1523 Qz14bb Qz1525 Qz14f3 Qz14be Qz14f2 Qz14bd Qz66d Qz14eb Qz1467 Qz148f Qz153b Qz1490 Qz9dc Qz13e6 Qz5f7.
Open Scope N_scope.
Import Qz174c Qzf0b Qz1554 Qz889 Qzc30 Qz6b0 Qzd66 Qz183 Qz154e Qz150d Qz14f3 Qzc2d Qz6b5 Qzd6c Qz67e Qz1430 Qz14f2 Qzefa Qzdb Qz1444 Qzd63.
Import Qz14ef Qz1753 Qz174d Qz1751.
Import Qz1754 Qz153c Qz154c Qz14d5 Qz14e3 Qz152b.
Import Qz1757 Qz1756 Qz1755 Qz1531 Qz146a Qz13e7 Qz1752 Qz1443 Qz14e9.
Import Qz1759 Qz175b Qzd6b Qz14f1.
Import Qz175c Qz18aa Qz19b2 Qz15cb Qz109f Qz12dd Qz100d Qz65a Qz659.
Import Qz19b3 Qz19b4 Qz18b4 Qz19b5.
Import Qz19b6 Qz19e2.
Import Qz1a02.
Import Qz1a0b Qz1a0d.
Import Qz1a0f Qz1967 Qz1a10.
Import Qz1a11 Qz1968 Qz1a0e Qz1a0c Qz7f.
Import Qz9f7.
Import Qz13e5 Qz1654 Qz6b3 Qz1a3b Qz1445 Qz19fe Qz2f5 Qz1427.
Import Qz1a3c.
Import Qzdea Qzd68 Qzd64 Qzd62 Qz46 Qz2645 Qz1441 Qz2649 Qzd54.
Import Qz264b Qz1642 Qz1a03.
Theorem transaction_storage_outer_geometry {F}(s:state 64 F)bs pl rows count bo arr tx log buf msg fence first packet stop hp r:
let owns:=add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->88<=w2n bs ->w2n buf+64<=w2n tx ->
leaf_table_slot s bs 72(table_address r) ->reusable_instance_ready s hp r ->
exists outer,gas_cell s tx 32=Word(table_address outer) /\table_bytes outer=20 /\reusable_instance_ready s hp outer /\
(forall b len,instance_segments outer b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,instance_segments outer b len ->segment_apart b len buf 64) /\apart_from(instance_segments outer)r.
Proof.
intros owns (h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds) H Low Buf (_ & Block) Ready.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & At & ((_ & Tx) & Size & _)).
destruct(bound_row_nth _ _ _ 6%nat account_index_table Bl eq_refl)as(dst & Ar & ((_ & Dst) & Width & _)).
change(gas_cell s tx 32=Word(table_address src))in Tx;change(gas_cell s bs 72=Word(table_address dst))in Dst.
assert(I:List.In src fresh)by(eapply List.nth_error_In;exact At).
assert(J:List.In dst old)by(eapply List.nth_error_In;exact Ar).
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Read:List.In dst((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=dst)by(apply(reusable_address_unique s hp hp r dst Ready(proj1(proj1 Group dst Read)));congruence);subst dst.
assert(Ne:table_address r<>table_address src).
{ rewrite !map_app in ND;apply NoDup_app_remove_r in ND as Outer.
intro E;apply(NoDup_app_disj (map table_address old)(map table_address fresh) Outer (table_address src));[rewrite <-E;now apply in_map|now apply in_map]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
assert(Buffer:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(proj1 Group src Member)as(Rs & Apart).
exists src;refine(conj Tx(conj Size(conj Rs(conj _ (conj _ (proj2 Group r src Read Member Ne)))))).
- destruct Rs as(Base & Width0 & Wide & Live);intros b len C.
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len C)as B.
pose proof(Apart(n2w 88) _ b len Prefix C)as Order;unfold segment_apart in Order;change(w2n(n2w 88:word 64))with 88 in Order;lia.
- intros b len C;pose proof(Apart buf 64 b len Buffer C);unfold segment_apart in *;lia.
Qed.
End Qz264c.

Module Qz264d.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1434 Qz14eb Qz665 Qz67e Qz663.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz14ea Qz149f.
Import Qz1444.
Import Qz1549 Qz154c Qz146a.
Import Qz15c2 Qzd6c Qz153c.
Import Qz15ce Qz150b Qz1507 Qz1505 Qz46 Qz50 Qz6b0 Qz1 Qz183.
Local Abbreviation index_body := (function_body guestFn_idx_start_account).
Import Qz15c Qzdea Qzf0b Qz9fa Qz186 Qz9f7 Qz46 Qzdb Qz4c.
Lemma indexed_row_key_segment_frame {F}(s t:state 64 F)hp r key:
reusable_instance_ready s hp r ->indexed_row_key s(table_address r)key ->
memaddrs t=memaddrs s ->
(forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
indexed_row_key t(table_address r)key.
Proof.
intros Ready (i & count & keys & stride & ord & leaf & C & Lt & K & S & O & Read & E) Dom Keep.
assert(Header:instance_segments r(table_address r)88)by(left;auto).
destruct Ready as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide _ _ Header)as(_ & _ & HeadEnd).
assert(Field:forall off val,off+8<=88 ->leaf_table_slot s(table_address r)off val ->leaf_table_slot t(table_address r)off val).
{ intros off val B (D & V);split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite(Keep _ _ _ Header);[exact V|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
set(arr:=table_arrays_at r)in *;set(cap:=array_capacity arr).
destruct Live as(_ & _ & _ & _ & End & pos & next & live & slots & (_ & _ & _ & Pos & _ & _ & _ & _ & _ & Count & Order) & _).
destruct Count as(_ & Count);destruct Order as(_ & Order).
pose proof(proj2 C)as C0;pose proof(proj2 O)as O0;rewrite C0 in Count;injection Count as <-;rewrite O0 in Order;injection Order as Eq.
exists i,count,keys,stride,ord,leaf;split;[exact(Field 24 _ ltac:(lia) C)|split;[exact Lt|split;[exact(Field 32 _ ltac:(lia) K)|split;[exact(Field 8 _ ltac:(lia) S)|split;[exact(Field 48 _ ltac:(lia) O)|split;[|exact E]]]]]].
assert(Seg:instance_segments r ord ((cap+1)*8))by(right;right;right;split;[exact Eq|reflexivity]).
rewrite(Keep _ _ _ Seg);[exact Read|].
unfold contained_word,order_slot;rewrite <-(n2w_w2n i)at 1 2;rewrite !word_mul_n2w,!frame_slot_offset;unfold cap,arr in *;rewrite <-Eq in End;pose proof(w2n_lt hp);lia.
Qed.
End Qz264d.

Module Qz264e.
Import list.
Import pan_commonProps.
Import Qz1758 Qz11fa.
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
Import Qz1460 Qz67b Qz183 Qz162 Qz46 Qz9fd Qz39b Qz5f5 Qz5f6 Qz1d Qz17 Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz1532 Qz14bc Qz152b Qz1530 Qz1523 Qz14bb Qz1525 Qz14f3 Qz14be Qz14f2 Qz14bd Qz66d Qz14eb Qz1467 Qz148f Qz153b Qz1490 Qz9dc Qz13e6 Qz5f7.
Open Scope N_scope.
Import Qz174c Qzf0b Qz1554 Qz889 Qzc30 Qz6b0 Qzd66 Qz183 Qz154e Qz150d Qz14f3 Qzc2d Qz6b5 Qzd6c Qz67e Qz1430 Qz14f2 Qzefa Qzdb Qz1444 Qzd63.
Import Qz14ef Qz1753 Qz174d Qz1751.
Import Qz1754 Qz153c Qz154c Qz14d5 Qz14e3 Qz152b.
Import Qz1757 Qz1756 Qz1755 Qz1531 Qz146a Qz13e7 Qz1752 Qz1443 Qz14e9.
Import Qz1759 Qz175b Qzd6b Qz14f1.
Import Qz175c Qz18aa Qz19b2 Qz15cb Qz109f Qz12dd Qz100d Qz65a Qz659.
Import Qz19b3 Qz19b4 Qz18b4 Qz19b5.
Import Qz19b6 Qz19e2.
Import Qz1a02.
Import Qz1a0b Qz1a0d.
Import Qz1a0f Qz1967 Qz1a10.
Import Qz1a11 Qz1968 Qz1a0e Qz1a0c Qz7f.
Import Qz9f7.
Import Qz13e5 Qz6b3 Qz1a3b Qz1445 Qz19fe Qz2f5 Qz1427.
Import Qz1a3c.
Import Qzdea Qzd68 Qzd64 Qzd62 Qz46 Qz2645 Qz1441 Qz2649 Qzd54.
Import Qz264b Qz1642 Qz1a03.
Import Qz1654 Qzd78 Qz15ce Qz264d.
Definition transaction_outer_words {F}(s t:state 64 F)tx:=
gas_cell t tx 32=gas_cell s tx 32 /\
forall hp src,reusable_instance_ready s hp src ->gas_cell s tx 32=Word(table_address src) ->owns_kept(instance_segments src)s t.
Lemma transaction_outer_from_workspace {F}(s t:state 64 F)bs tx msg fence first owns X:
runtime_tables_owning s bs tx msg fence first owns ->covers_runtime_lookup s bs tx msg owns X ->
owns_kept X s t ->transaction_outer_words s t tx.
Proof.
intros(h & os & fs & ws & P & Al & Lim & Block & Tx & Msg & Bound & End & Bs & Ts & Bl & Tr & Wa & G & _) Cov Keep.
specialize(Cov h os fs ws P Bl Tr Wa G).
assert(KeptWord:forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cov a C)as(b & n & O & W);exact(Keep b n a O W). }
split.
- unfold gas_cell;apply KeptWord;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
- intros hp src Rd Slot.
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(q & At & ((_ & S) & _)).
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
change(gas_cell s tx 32=Word(table_address q))in S.
assert(src=q)by(apply(reusable_address_unique s hp h src q Rd(proj1(proj1 G q Member)));congruence);subst q.
intros b len a Part W;apply KeptWord;right;right;right;exists src,b,len;auto.
Qed.
Lemma transaction_outer_ready {F}(s t:state 64 F)tx hp src:
transaction_outer_words s t tx ->memaddrs t=memaddrs s ->be t=be s ->
reusable_instance_ready s hp src ->gas_cell s tx 32=Word(table_address src) ->reusable_instance_ready t hp src.
Proof.
intros (_ & Keep) Dom Byte Ready Slot;pose proof(Keep hp src Ready Slot)as W.
destruct Ready as(Base & Width & Wide & Contents);refine(conj Base(conj Width(conj Wide _))).
exact(reusable_contents_frame s t hp hp (table_address src)(table_bytes src)(table_stride src)(table_lanes src)(table_arrays_at src) Contents (N.le_refl _) Width eq_refl Dom Byte W).
Qed.
Lemma transaction_outer_trans {F}(s t u:state 64 F)tx:
transaction_outer_words s t tx ->memaddrs t=memaddrs s ->be t=be s ->transaction_outer_words t u tx ->
transaction_outer_words s u tx.
Proof.
intros First Dom Byte (Slot & Later);split;[exact(eq_trans Slot(proj1 First))|].
intros hp src Ready Field b len a Seg W.
exact(eq_trans(Later hp src(transaction_outer_ready s t tx hp src First Dom Byte Ready Field)(eq_trans(proj1 First) Field)b len a Seg W)(proj2 First hp src Ready Field b len a Seg W)).
Qed.
End Qz264e.

Module Qz264f.
Import Qz1758 Qz11fa.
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
Import Qz1460 Qz67b Qz183 Qz162 Qz46 Qz9fd Qz39b Qz5f5 Qz5f6 Qz1d Qz17 Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz1532 Qz14bc Qz152b Qz1530 Qz1523 Qz14bb Qz1525 Qz14f3 Qz14be Qz14f2 Qz14bd Qz66d Qz14eb Qz1467 Qz148f Qz153b Qz1490 Qz9dc Qz13e6 Qz5f7.
Open Scope N_scope.
Import Qz174c Qzf0b Qz1554 Qz889 Qzc30 Qz6b0 Qzd66 Qz183 Qz154e Qz150d Qz14f3 Qzc2d Qz6b5 Qzd6c Qz67e Qz1430 Qz14f2 Qzefa Qzdb Qz1444 Qzd63.
Import Qz14ef Qz1753 Qz174d Qz1751.
Import Qz1754 Qz153c Qz154c Qz14d5 Qz14e3 Qz152b.
Import Qz1757 Qz1756 Qz1755 Qz1531 Qz146a Qz13e7 Qz1752 Qz1443 Qz14e9.
Import Qz1759 Qz175b Qzd6b Qz14f1.
Import Qz175c Qz18aa Qz19b2 Qz15cb Qz109f Qz12dd Qz100d Qz65a Qz659.
Import Qz19b3 Qz19b4 Qz18b4 Qz19b5.
Import Qz19b6 Qz19e2.
Import Qz1a02.
Import Qz1a0b Qz1a0d.
Import Qz1a0f Qz1967 Qz1a10.
Import Qz1a11 Qz1968 Qz1a0e Qz1a0c Qz7f.
Import Qz9f7.
Import Qz13e5 Qz1654 Qz6b3 Qz1a3b Qz1445 Qz19fe Qz2f5 Qz1427.
Import Qz1a3c Qz1a03.
Import Qzdea Qzd68 Qzd64 Qzd62 Qz46 Qz2645 Qz1441 Qz2649 Qzd54.
Theorem registered_storage_peer_geometry {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r:
let owns:=add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
88<=w2n bs ->w2n bs<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
forall b len,storage_peer_region s bs tx msg b len ->
(88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\segment_apart b len buf 64 /\
forall p size,instance_segments r p size ->segment_apart b len p size.
Proof.
intros owns (Runtime & h & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & Other) Low Order Buf Tx Hp Row.
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H);subst h.
destruct Row as(_ & Slot & _ & _ & _ & R & _);pose proof(proj2 Slot)as Field.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Runtime Hp)as(os & fs & ws & Bl & Tr & Wa & Gr & _).
pose proof Runtime as(ht & os0 & fs0 & ws0 & Ptr & A & Max & BL & TL & MF & Fst & Bound & _).
assert(ht=hp)by(unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;now injection Ptr);subst ht.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
assert(Buffer:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
assert(Find:forall rr,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])rr ->(forall q,List.In q rr ->reusable_instance_ready s hp q) ->List.In r rr).
{ intros rr Bind Get;destruct(row_binding_member s bs _ _ account_index_table Bind Member)as(xs & q & ys & Eq & (_ & FieldQ) & _).
assert(J:List.In q rr)by(rewrite Eq;apply in_elt);change(gas_cell s bs 72=Word(table_address q))in FieldQ.
assert(q=r)by(apply(reusable_address_unique s hp hp q r(Get q J)R);congruence);now subst q. }
assert(InOld:List.In r(old++fresh))by(apply in_or_app;left;apply(Find old B);intros q J;apply(proj1(proj1 G q(in_or_app _ _ _ (or_introl J))))).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;apply(Find os Bl);intros q J;apply(proj1(proj1 Gr q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl J))))))).
pose proof(proj2(proj1 Gr r InR))as Apart.
intros b len C;destruct(storage_peer_region_cases s bs tx msg os fs ws ix b len Bl Tr Wa Name C)as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & J & -> & -> & Diff)]]]].
- split;[lia|split;[unfold segment_apart;lia|intros p k S;exact(Apart bs 80 p k ltac:(left;left;left;left;auto) S)]].
- split;[lia|split;[unfold segment_apart;lia|intros p k S;exact(Apart tx 72 p k ltac:(left;left;right;auto) S)]].
- split;[lia|split;[unfold segment_apart;lia|]];intros p k S.
assert(Own:owns fence(w2n first-w2n fence))by(left;right;auto).
specialize(Apart fence _ p k Own S);unfold segment_apart in *;lia.
- assert(Head:instance_segments ix(table_address ix)88)by(left;auto).
pose proof(instance_span s hp ix _ _ Ready Head)as Bounds;split;[lia|split].
+ pose proof(Scratch buf 64 _ _ (conj eq_refl eq_refl)Head);unfold segment_apart in *;lia.
+ intros p k S;assert(K:builder_protected_segments bs tx(old++fresh)p k)by(right;right;exists r;auto).
pose proof(IXapart p k _ _ K Head);unfold segment_apart in *;lia.
- assert(Head:instance_segments q(table_address q)88)by(left;auto).
destruct(proj1 Gr q J)as((Base & W & Wide & Live) & SepQ).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide _ _ Head)as Bounds.
pose proof(SepQ (n2w 88) _ _ _ Prefix Head)as After;unfold segment_apart in After;change(w2n(n2w 88:word 64))with 88 in After.
split;[lia|split].
+ pose proof(SepQ buf 64 _ _ Buffer Head);unfold segment_apart in *;lia.
+ intros p k S;exact(proj2 Gr r q InR J ltac:(congruence) _ _ p k Head S).
Qed.
End Qz264f.

Module Qz2650.
Import list.
Import pan_commonProps.
Import Qz1758 Qz11fa.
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
Import Qz1460 Qz67b Qz183 Qz162 Qz46 Qz9fd Qz39b Qz5f5 Qz5f6 Qz1d Qz17 Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz1532 Qz14bc Qz152b Qz1530 Qz1523 Qz14bb Qz1525 Qz14f3 Qz14be Qz14f2 Qz14bd Qz66d Qz14eb Qz1467 Qz148f Qz153b Qz1490 Qz9dc Qz13e6 Qz5f7.
Open Scope N_scope.
Import Qz174c Qzf0b Qz1554 Qz889 Qzc30 Qz6b0 Qzd66 Qz183 Qz154e Qz150d Qz14f3 Qzc2d Qz6b5 Qzd6c Qz67e Qz1430 Qz14f2 Qzefa Qzdb Qz1444 Qzd63.
Import Qz14ef Qz1753 Qz174d Qz1751.
Import Qz1754 Qz153c Qz154c Qz14d5 Qz14e3 Qz152b.
Import Qz1757 Qz1756 Qz1755 Qz1531 Qz146a Qz13e7 Qz1752 Qz1443 Qz14e9.
Import Qz1759 Qz175b Qzd6b Qz14f1.
Import Qz175c Qz18aa Qz19b2 Qz15cb Qz109f Qz12dd Qz100d Qz65a Qz659.
Import Qz19b3 Qz19b4 Qz18b4 Qz19b5.
Import Qz19b6 Qz19e2.
Import Qz1a02.
Import Qz1a0b Qz1a0d.
Import Qz1a0f Qz1967 Qz1a10.
Import Qz1a11 Qz1968 Qz1a0e Qz1a0c Qz7f.
Import Qz9f7.
Import Qz13e5 Qz6b3 Qz1a3b Qz1445 Qz19fe Qz2f5 Qz1427.
Import Qz1a3c.
Import Qzdea Qzd68 Qzd64 Qzd62 Qz46 Qz2645 Qz1441 Qz2649 Qzd54.
Import Qz264b Qz1642 Qz1a03.
Import Qz264c Qz264e Qz264f Qz1654.
Definition storage_scan_peer {F}(s:state 64 F)bs tx msg b len:=
storage_peer_region s bs tx msg b len \/exists h src,reusable_instance_ready s h src /\gas_cell s tx 32=Word(table_address src) /\instance_segments src b len.
Lemma storage_scan_peer_keeps_outer {F}(s t:state 64 F)bs tx msg (fence:word 64):
w2n tx+72<=w2n fence ->owns_kept(storage_scan_peer s bs tx msg)s t ->transaction_outer_words s t tx.
Proof.
intros R Keep;split.
- unfold gas_cell;apply(Keep tx 72);[left;right;left;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia].
- intros hp src Ready Slot b len a Seg W;apply(Keep b len a);[right;exists hp,src;auto|exact W].
Qed.
Theorem storage_scan_peer_geometry {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r:
let owns:=add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
88<=w2n bs ->w2n bs<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
forall b len,storage_scan_peer s bs tx msg b len ->
(88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\segment_apart b len buf 64 /\
forall p size,instance_segments r p size ->segment_apart b len p size.
Proof.
intros owns Tables Low Order Buf Tx H Row b len [Old|(h & q & Rd & Slot & Seg)].
- exact(registered_storage_peer_geometry s bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r Tables Low Order Buf Tx H Row b len Old).
- pose proof Row as(_ & SlotR & _ & _ & _ & Ready & _).
destruct(transaction_storage_outer_geometry s bs pl rows count bo arr tx log buf msg fence first packet stop hp r (proj1 Tables) H Low Tx SlotR Ready)as(src & Field & _ & R & Bounds & Away & Both).
assert(q=src)by(apply(reusable_address_unique s h hp q src Rd R);congruence);subst q.
exact(conj(Bounds b len Seg)(conj(Away b len Seg)(fun p size C=>Both b len p size Seg C))).
Qed.
End Qz2650.

Module Qz2651.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1434 Qz14eb Qz665 Qz67e Qz663.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz14ea Qz149f.
Import Qz1444.
Import Qz1549 Qz154c Qz146a.
Import Qz15c2 Qzd6c Qz153c.
Import Qz15ce Qz150b Qz1507 Qz1505 Qz46 Qz50 Qz6b0 Qz1 Qz183.
Local Abbreviation index_body := (function_body guestFn_idx_start_account).
Theorem scan_index_account_operand {F}(initial x en:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
code initial=guest_table ->reached Qz1d.entry_call initial account_scan_body x ->
reached account_scan_body x index_body en ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
exists addr tab,has_word en(strlit "addr")addr /\gas_cell en tx 16=Word tab /\indexed_row_key en tab addr.
Proof.
intros C Start At Capture G.
destruct(scoped_account_index_caller account_scan_body initial x en eq_refl eq_refl C Start At)as(caller & addr & Call & In & Arg & Entry).
destruct(scoped_scan_index_item_path account_scan_body initial x caller addr iteration_index_scope C Start Call In)
as(b & item & finish & aw & i & value & Iter & Aw & T & I & Item & Origin & Exit).
pose proof(iteration_no_reentry x b (path_code _ _ C _ _ Start) Iter)as ->.
assert(Frame:state_frame en=state_frame x)by congruence.
destruct G as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & _ & Group & _).
set(spec:=Build_record_table 16 20 24 32).
destruct(row_binding_member x tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs & r & ys & Eq & (_ & Field) & Width & _).
change(gas_cell x tx 16=Word(table_address r))in Field.
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Ready.
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(state_frame item)=memaddrs(state_frame x));now rewrite Origin).
destruct(reusable_group_member_source_view x hp r Ready item Dom ltac:(intros b len a Seg Cell;change(memory(state_frame item)a=memory(state_frame x)a);now rewrite Origin))as(cnt & Count & RowsAt).
assert(E:aw=table_address r)by(pose proof(Capture aw Aw);congruence);subst aw.
destruct(item_return_cases _ _ _ _ _ _ T I Count Item)as[Bad|(Less & Body)];[discriminate Bad|].
destruct(RowsAt i Less)as(keys & stride & ord & leaf & Keys & Str & Order & Read & _).
destruct(item_tail_key _ _ _ _ _ _ _ _ _ T I Keys Str Order Read Body)as(v & Id);injection Id as Addr _.
exists addr,(table_address r);split;[exact Arg|split;[change(gas_cell(state_frame en)tx 16=Word(table_address r));rewrite Frame;exact Field|]].
change(indexed_row_key(state_frame en)(table_address r)addr);rewrite <-Origin in Frame;rewrite Frame;change(indexed_row_key item(table_address r)addr).
exists i,cnt,keys,stride,ord,leaf;repeat first[split;[assumption|]|assumption].
Qed.
End Qz2651.

Module Qz2652.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1434 Qz14eb Qz665 Qz67e Qz663.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz14ea Qz149f.
Import Qz1444.
Import Qz1549 Qz154c Qz146a.
Import Qz15c2 Qzd6c Qz153c.
Import Qz15ce Qz150b Qz1507 Qz1505 Qz46 Qz50 Qz6b0 Qz1 Qz183.
Local Abbreviation index_body := (function_body guestFn_idx_start_account).
Import Qz264d Qz2651 Qz18a6 Qzf0b Qzdea Qzd6c Qzd6b Qzdb Qz13e6 Qz13e5 Qz13e2 Qz1506 Qz175c Qz18aa Qz46 Qzd68 Qz1458 Qz1c8.
Theorem account_index_miss_key {F}(initial x en u:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in
mapped initial ->reached Qz1d.entry_call initial account_scan_body x ->
reached account_scan_body x index_body en ->reached index_body en (builder_read_bind false)u ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
runtime_tables_owning en bs tx msg fence first owns ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n buf+64<=w2n tx ->
exists addr tab,has_word u(strlit "addr")addr /\gas_cell u tx 16=Word tab /\indexed_row_key u tab addr.
Proof.
intros base owns M Root At Miss Capture R Group KB Hi.
destruct(scan_index_account_operand initial x en bs pl rows n bo arr tx log (BuilderKeyBuffer buf)msg fence first (proj1 M) Root At Capture R)as(addr & tab & Arg & Slot & Key).
destruct(reached_account_miss_frame initial en u buf addr (proj1 M)(reached_trans _ _ _ _ _ _ Root At)Miss KB Arg ltac:(pose proof(w2n_lt tx);lia))as(Au & Write).
assert(Own:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(scan_descriptor_scratch_frame en u bs tx msg fence first owns buf 64 Group Own ltac:(lia) Hi Write)as(Field & _).
destruct Group as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & _ & G & _).
set(spec:=Build_record_table 16 20 24 32).
destruct(row_binding_member en tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs & q & ys & Eq & (_ & E) & Width & _).
change(gas_cell en tx 16=Word(table_address q))in E;rewrite E in Slot;injection Slot as <-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 G q InQ)as(Ready & Apart).
exists addr,(table_address q);split;[exact Au|split;[exact(eq_trans Field E)|]].
apply(indexed_row_key_segment_frame en u h q addr Ready Key (reached_domain _ _ _ _ Miss)).
intros b len a Seg Cell;apply Write;destruct(Apart buf 64 b len Own Seg);unfold contained_word in Cell;[right|left];lia.
Qed.
End Qz2652.

Module Qz2653.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.
Import Qz1a12 Qzcfa Qz9b7.
Import SourceSemantics Parameters.
Import Qz18d1 Qz1a13 Qz18d2 Qz891 Qz29d Qz9e3 Qz436 Qz22 Qz60f Qz9ff.
Import Qz1e52 Qz1458 Qz13e6.
Import alignment.
Import Qz18b4 Qz19b5 Qz1a06 Qz1e53 Qz1e54 Qz437.
Theorem initialized_separated_account_miss input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
Tables s ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation s msg ->
evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t /\index_message_separation t msg.
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
assert(Frame:forall u v,state_frame v=state_frame u ->Tables u ->Tables v).
{ intros u v Eq;exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
pose proof(initialized_registered_prior_account input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) Ga Sg Rg Read ltac:(lia))as Ready.
pose proof(initialized_prior_account_separation input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) (index_separation_same_frame s g msg En Stable) Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(index_separation_same_frame m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
split.
- exact(Frame z t Exit(registered_account_index_allocation start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M (declaration_base _ _ _ D) AR B Low Hi Align Key (Frame m a After Ready) Sa Alloc)).
- exact(index_separation_same_frame z t msg Exit(account_allocation_separation start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M (declaration_base _ _ _ D) AR B Low Hi Align Key (Frame m a After Ready) Sa Alloc)).
Qed.
End Qz2653.

Module Qz2654.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.
Import Qz1a12 Qzcfa Qz9b7.
Import SourceSemantics Parameters.
Import Qz18d1 Qz1a13 Qz18d2 Qz891 Qz29d Qz9e3 Qz436 Qz22 Qz60f Qz9ff.
Import Qz1e52 Qz1458 Qz13e6.
Import alignment.
Import Qz18b4 Qz19b5 Qz1a06 Qz1e53 Qz1e54 Qz437.
Import Qz19bb Qz1a07 Qz1e55.
Theorem initialized_account_miss_fields input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
Tables s ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->index_scan_observations s t tx(index_scan_word owns lo bs arr buf).
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
assert(Frame:forall u v,state_frame v=state_frame u ->Tables u ->Tables v).
{ intros u v Eq;exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
pose proof(initialized_registered_prior_account input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) Ga Sg Rg Read ltac:(lia))as Ready.
destruct(initialized_prior_account_fields input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) Ga Sg Rg Read ltac:(lia))as(Rd & Rw).
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
destruct(registered_index_allocation_fields start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (Frame m a After Ready) Alloc)as(Ad & Aw).
set(wanted:=index_scan_word owns lo bs arr buf).
assert(ReadObs:index_scan_observations g m tx wanted).
{ split;[exact Rd|intros w (Lo & _ & _ & _ & b & n0 & O & Cell);exact(Rw b n0 w O Cell Lo)]. }
assert(AllocObs:index_scan_observations a z tx wanted).
{ split;[exact Ad|intros w (_ & Lw & R & Buf & _);apply Aw;[exact Lw|destruct R;auto]]. }
exact(scan_observations_trans s g t tx wanted(scan_observations_same_frame s g tx wanted En)
(scan_observations_trans g m t tx wanted ReadObs (scan_observations_trans m a t tx wanted (scan_observations_same_frame m a tx wanted After)
(scan_observations_trans a z t tx wanted AllocObs (scan_observations_same_frame z t tx wanted Exit))))).
Qed.
End Qz2654.

Module Qz2655.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qz13e4 Qz13e5 Qz5f7 Qz47b.
Import Qz145c Qz145d Qz1458 Qz68d Qz191.
Section BuilderIndex.
Context {F:Type}(start:state 64 F)(buf addr slot:word 64)(P:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body true).
Definition pending_storage_keys p:=forall s t rv,reached index_body start p s ->has_word s(strlit "kb")buf ->has_word s(strlit "addr")addr ->has_word s(strlit "key")slot ->
P(state_frame s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->P(state_frame t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,index_key_piece p ->reached index_body start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(state_frame s) ->locals t=locals s /\P(state_frame t).
Hypothesis Miss:pending_storage_keys(builder_read_bind true).




End BuilderIndex.
End Qz2655.

Module Qz2656.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz459 Qz684 Qz2ff.
Import Qz13e4 Qz13e5 Qz5f7 Qz47b.
Import Qz13e6 Qz1458 Qz13e3.
Theorem storage_builder_after_getter {F}root(start s t:state 64 F) addr key buf rv:
code start=guest_table ->reached root start(builder_read_bind true)s ->
has_word s(strlit "addr")addr ->has_word s(strlit "key")key ->has_word s(strlit "kb")buf ->
evaluate(builder_read_bind true,s)=(Some(panSem.Return rv),t) ->
exists getter mid pre last val,reached root start(builder_read_body true)getter /\
state_frame getter=state_frame s /\has_word getter(strlit "addr")addr /\has_word getter(strlit "key")key /\
evaluate(builder_read_body true,getter)=(Some(panSem.Return val),mid) /\
reached root start(index_record_alloc true)pre /\state_frame pre=state_frame mid /\
has_word pre(strlit "kb")buf /\has_word pre(strlit "addr")addr /\has_word pre(strlit "key")key /\evaluate(index_record_alloc true,pre)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\clock t=clock last /\clock last<=clock mid.
Proof.
intros C At Addr Key Buf Run;unfold builder_read_bind in At,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
assert(Time:clock last<=clock mid)by(exact(evaluate_clock _ _ _ _ Tail)).
rewrite(path_code _ _ C _ _ At)in Look.
cbn[builder_read_name]in Look;cbn[extra.OPT_MMAP eval]in Args;rewrite Addr,Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(builder_read_body true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
eexists;exists mid;eexists;exists last,val;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|]]]]]]].
repeat split;try assumption;try (unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption).
Qed.
End Qz2656.

Module Qz2657.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qz13e4 Qz13e5 Qz5f7 Qz47b.
Import Qz145c Qz145d Qz1458 Qz68d Qz191.
Section BuilderIndex.
Context {F:Type}(start:state 64 F)(buf addr slot:word 64)(P Q:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body true).
Definition storage_key_spec p:=forall s t rv,reached index_body start p s ->has_word s(strlit "kb")buf ->has_word s(strlit "addr")addr ->has_word s(strlit "key")slot ->
P(state_frame s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->Q(state_frame t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,index_key_piece p ->reached index_body start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(state_frame s) ->locals t=locals s /\P(state_frame t).
Hypothesis Hit:forall s,P s ->Q s.
Hypothesis Miss:storage_key_spec(builder_read_bind true).
Lemma storage_key_spec_copy p q:index_key_piece p ->falls_through p=true ->storage_key_spec q ->storage_key_spec(Seq p q).
Proof.
intros Piece Fall Next s t rv At K A S Live Run;destruct(returning_sequence _ _ _ _ _ Fall Run)as(mid & Put & Tail).
destruct(Key p s mid Piece (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) K Put Live)as(L & G).
apply(Next mid t rv (reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold has_word;rewrite L;exact K|unfold has_word;rewrite L;exact A|unfold has_word;rewrite L;exact S|exact G|exact Tail].
Qed.
Lemma storage_key_spec_lookup retshape args g e:
storage_key_spec(DecCall(strlit "m")retshape(strlit "htab_get")args (Seq(If g(panLang.Return e)Skip)(builder_read_bind true))).
Proof.
intros s t rv At K A S Live Run;destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(path_code _ _ (proj1 M) _ _ At)in Look;lookup_merge_table_body Look (function_body guestFn_htab_get).
pose proof(get_return_frame _ mid val (path_code _ _ (proj1 M) _ _ Enter) Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:state_frame pre=state_frame s)by(exact Frame);rewrite Exit.
destruct(index_skipped_or_returned _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit & Body)].
- rewrite H,Fr;exact(Hit _ Live).
- apply(Miss pre last rv Visit);[unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A|unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.

Theorem storage_index_key_spec {F}(start:state 64 F)(buf addr slot:word 64)(P Q:state 64 F->Prop):
mapped start ->
(forall p s t,index_key_piece p ->reached(builder_index_body true)start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(state_frame s) ->locals t=locals s /\P(state_frame t)) ->
(forall s,P s ->Q s) ->storage_key_spec start buf addr slot P Q (builder_read_bind true) ->
forall t rv,FLOOKUP(globals start)builder_key=Some(ValWord buf) ->
has_word start(strlit "addr")addr ->has_word start(strlit "key")slot ->P(state_frame start) ->evaluate(builder_index_body true,start)=(Some(panSem.Return rv),t) ->Q(state_frame t).
Proof.
intros M Key Hit Miss t rv B A S Live Run.
assert(At:reached (builder_index_body true) start (builder_index_body true) start)by(apply reached_root).
cbn[builder_index_body]in At,Run.
all:destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(x & last & Read & _ & Visit & Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final).
all:rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
all:change(FLOOKUP(globals start)builder_key=Some x)in Read;rewrite B in Read;injection Read as <-.
all:rewrite Final;change(Q(state_frame last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>
lazymatch type of Miss with storage_key_spec _ _ _ _ _ _ _=>
assert(Prefix:storage_key_spec start buf addr slot P Q q);
[|exact(Prefix en last rv Visit (bind_same _ _ _) (bind_other start (strlit "kb") (ValWord buf) (strlit "addr") addr ltac:(discriminate) A) (bind_other start (strlit "kb") (ValWord buf) (strlit "key") slot ltac:(discriminate) S) Live Tail)]end end.
all:repeat first[solve[eapply storage_key_spec_lookup;[exact M|exact Hit|exact Miss]]|
eapply storage_key_spec_copy;[exact Key|unfold index_key_piece;auto 6|reflexivity|]].
Qed.
End Qz2657.

Module Qz2658.
Import Base.
Import words.
Import list.
Import panSem.
Import Qzd6c Qzf0b Qz9fd Qz15ce Qz264d Qz1642 Qz889 Qzc30 Qz183 Qz46 Qz1 Qz67b Qz162 Qz4b Qz6b0 Qzdb Qz50.
Open Scope N_scope.

Definition indexed_transaction_address {F}(s:state 64 F) tx addr:=
exists tab,gas_cell s tx 32=Word tab /\indexed_row_key s tab addr.

Lemma indexed_transaction_address_frame {F}(s t:state 64 F)tx key:
state_frame t=state_frame s ->indexed_transaction_address s tx key ->indexed_transaction_address t tx key.
Proof.
intros E;change(indexed_transaction_address(state_frame s)tx key ->indexed_transaction_address(state_frame t)tx key);now rewrite E.
Qed.

Lemma scratch_keeps_indexed_transaction_address {F}(s t:state 64 F)bs tx msg fence first owns buf addr:
runtime_tables_owning s bs tx msg fence first owns ->owns buf 64 ->w2n buf+64<=w2n tx ->
indexed_transaction_address s tx addr ->memaddrs t=memaddrs s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
indexed_transaction_address t tx addr.
Proof.
intros(hp & old & fresh & warm & H & A & M & Bs & Tx & Rest) Own Before (tab & Slot & Key) Dom Keep.
destruct Rest as(_ & _ & _ & _ & _ & _ & Tr & _ & Group & _).
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & At & ((_ & V) & _)).
change(gas_cell s tx 32=Word(table_address src))in V;rewrite Slot in V;injection V as Eq;subst tab.
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
destruct(proj1 Group src Member)as(Ready & Apart).
exists(table_address src);split.
- unfold gas_cell in *;rewrite Keep;[exact Slot|right;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia].
- apply(indexed_row_key_segment_frame s t hp src addr Ready Key Dom).
intros b len a Seg Cell;pose proof(Apart buf 64 b len Own Seg)as Away;apply Keep;unfold contained_word in Cell;unfold segment_apart in Away;lia.
Qed.
End Qz2658.

Module Qz2659.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.
Import Qz1a12 Qzcfa Qz9b7.
Import SourceSemantics Parameters.
Import Qz18d1 Qz1a13 Qz18d2 Qz891 Qz29d Qz9e3 Qz436 Qz22 Qz60f Qz9ff.
Import Qz1e52 Qz1458 Qz13e6.
Import Qz2652 Qz1a09 Qz153e Qz13e2 Qz13e5 Qz146a.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import alignment.
Import Qz18b4 Qz19b5 Qz1a0a Qz2653.
Import Qz19bb Qz2654.
Import Qz2655 Qz2656.
Import Qz2657 Qz2658.
Theorem registered_index_from_transaction_address {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot ret(wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\index_scan_observations en u tx wanted in
mapped en ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->has_word en(strlit "addr")addr ->has_word en(strlit "key")slot ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
Tables en ->index_message_separation en msg ->indexed_transaction_address en tx addr ->
(forall s z v,reached index_body en (builder_read_body true)s ->has_word s(strlit "addr")addr ->has_word s(strlit "key")slot ->
Inv s ->indexed_transaction_address s tx addr ->evaluate(builder_read_body true,s)=(Some(panSem.Return v),z) ->Inv z) ->
(forall s z v,reached index_body en (index_record_alloc true)s ->has_word s(strlit "kb")buf ->
has_word s(strlit "addr")addr ->has_word s(strlit "key")slot ->Inv s ->evaluate(index_record_alloc true,s)=(Some(panSem.Return v),z) ->Inv z) ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->Inv t.
Proof.
intros owns Tables Inv M KB Ad K Low Hi Away Init Stable Origin Get Alloc Run.
assert(Transfer:forall u v,state_frame v=state_frame u ->Inv u ->Inv v).
{ intros u v E ((T & Sep) & O);split;[split;[exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E T)|exact(index_separation_same_frame u v msg E Sep)]|].
exact(scan_observations_trans en u v tx wanted O (scan_observations_same_frame u v tx wanted E)). }
assert(Id:forall a:state 64 F,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
apply(Transfer (state_frame t) t (eq_sym(Id t))).
set(P:=fun u=>Inv u /\indexed_transaction_address u tx addr).
assert(Pframe:forall u v,state_frame v=state_frame u ->P u ->P v).
{ intros u v E (T & O);exact(conj(Transfer u v E T)(indexed_transaction_address_frame u v tx addr E O)). }
refine(storage_index_key_spec en buf addr slot P Inv M _ _ _ t ret KB Ad K (Pframe en _ (Id en)(conj(conj(conj Init Stable)(scan_observations_same_frame en en tx wanted eq_refl))Origin)) Run).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ M Reach)as Ma.
split;[exact(proj1(builder_key_piece_frame a b buf p Piece (proj1 Ma) Key ltac:(pose proof(w2n_lt tx);lia) Ev))|].
apply(Pframe b _ (Id b));destruct(Pframe (state_frame a) a (eq_sym(Id a)) Ta)as(((T & S) & O) & Ix).
destruct(index_key_registered_scan_tables a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi T Ev)as(Tb & Fd & Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
split;[|exact(scratch_keeps_indexed_transaction_address a b bs tx msg fence first owns buf addr (proj1 T) Buf Hi Ix (proj1(evaluate_invariants _ _ _ _ Ev)) Words)].
split;[exact(conj Tb(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi T S Ev))|].
apply(scan_observations_trans en a b tx wanted O);split;[exact Fd|intros w X;exact(Words w(Away w X))].
- intros u (I & _);exact I.
- intros a b v Reach Key A S Ta Ev.
destruct(storage_builder_after_getter index_body en a b addr slot buf v (proj1 M) Reach A S Key Ev)
as(g & mid & pre & last & val & G & Fg & Ag & Kg & Rg & Site & Fp & Bp & Ap & Sp & Rp & Fb & _).
apply(Transfer b _ (Id b));apply(Transfer last b Fb).
refine(Alloc pre last v Site Bp Ap Sp _ Rp);apply(Transfer mid pre Fp).
destruct(Pframe (state_frame a) g(eq_trans Fg(eq_sym(Id a)))Ta)as(Tg & Ig);exact(Get g mid val G Ag Kg Tg Ig Rg).
Qed.
End Qz2659.

Module Qz265a.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz1aa0 Qz1454 Qz13d8 Qz13d7 Qzaea Qz891 Qz31c Qzc77 Qz1d Qz9b3 Qz436 Qz5f2 Qzcab Qz31f Qz316.
Import Qz437 Qz22 Qz9e3 Qz60f Qz43d Qz319.
Import Qz1f2f Qz1f30 Qz15ce Qz9ff.
Import Qz1458 Qz13e5 Qz2646 Qz19bd Qz1654 Qz19bb.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz2659 Qz2658.
End Qz265a.

Module Qz265b.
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
Import Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz63b Qz1456 Qzf80.
Local Lemma reached_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.
Import Qz9f7.
Import Qz264a Qz1a5a.
Theorem resident_builder_storage_read_growth input ctxt s0 k sys s t lower bs bo out hp r key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_pre_tx_storage)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
retained_read_row s hp bo out bs r ->truncate_row s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
resident_read_key hp r key ->
(forall before mid q,reached (function_body guestFn_get_pre_tx_storage)s after_storage_mark before ->retained_read_row before mid bo out bs q ->table_address q=table_address r ->storage_cache_sites before (retained_read_regions bs q)) ->
has_word s(strlit "addr")key ->evaluate(function_body guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\truncate_row t stop q /\retained_read_row t stop bo out bs q.
Proof.
intros D start Sys At U P Row Link Before Bo Out H Al Hi Floor Key Cache A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(storage_lookup_frame_reached_read (function_body guestFn_get_pre_tx_storage) s s t key rv (reached_root _ _) (proj1 Ms) A Run)
as[Frame|(en & fin & before & last & val & Visit & Entry & Addr & Mark & Back & _ & Reach & Read & Exit)].
- exists hp,r;split;[change(heap_ptr_at(state_frame t)hp);now rewrite Frame|split;[exact Al|split;[lia|split;[reflexivity|]]]].
split;[now left|];split;[exact(truncate_row_frame s t hp r Frame Link)|exact(retained_read_row_frame s t hp bo out bs r Frame Row)].
- pose proof(retained_read_row_frame s en hp bo out bs r Entry Row)as RowEn.
pose proof(truncate_row_frame s en hp r Entry Link)as LinkEn.
change(heap_ptr_at(state_frame s)hp)in H;change(mapped(state_frame s))in Ms;rewrite <-Entry in H,Ms.
destruct(resident_record_pre_state_read_growth en fin hp bs bo out r key val RowEn LinkEn Before Bo Out H Al Hi Ms Key Addr Mark)
as(mid & q & Ptr & Am & Span & Address & Loc & New & Kept).
pose proof(retained_read_row_frame fin before mid bo out bs q Back Kept)as Ready.
pose proof(truncate_row_frame fin before mid q Back New)as Linked.
change(heap_ptr_at(state_frame fin)mid)in Ptr;rewrite <-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate((function_body guestFn_get_pre_tx_storage),s)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ exact(reached_return_clock _ _ _ _ Reach). }
change(evaluate((function_body guestFn_get_pre_tx_storage),s)=(Some(panSem.Return rv),t))in Run;rewrite Run,Read in C;cbn in C;lia. }
destruct(storage_witness_retains_read_index input ctxt s0 k sys before last lower bs bo out mid q rv D
Sys Site U P Ready Linked Ptr Am (proj2 Span) Floor ltac:(now rewrite Address) (Cache before mid q Reach Ready Address) Read End)
as(stop & HP & Align & Bound & L & R).
exists stop,q;split;[change(heap_ptr_at(state_frame t)stop);now rewrite Exit|split;[exact Align|split;[lia|split;[exact Address|]]]].
split;[exact Loc|];split;[exact(truncate_row_frame last t stop q Exit L)|exact(retained_read_row_frame last t stop bo out bs q Exit R)].
Qed.
End Qz265b.

Module Qz265c.
Import Qz165d.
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
Import Qzd63 Qzdfd Qzd6b Qz67b Qz9ff Qza15 Qz60f Qzb33 Qz46 Qzb34 Qzb1e Qz5.
Import Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5.
Import Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4 Qz99a Qz99b.
Import Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz17 Qz1a2 Qz7 Qz51 Qz7f Qz1a3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b.
Import Qz31f Qz316 Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183.
Import Qz655 Qz431 Qz973 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz437 Qzdb Qz63 Qz9e6 Qz436.
Import Qz9e5 Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a.
Import Qza0b Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0.
Import Qzb52 Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qz31c Qzc6d Qzc76 Qzc77 Qz5f Qzc78.
Import Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf.
Import Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2 Qz29d Qzcd6.
Import Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c.
Import Qzd5d Qzce4 Qzce6 Qzce5 Qz50 Qz9ec Qzc2f Qzd5e Qzc30 Qz9fd Qzced Qzcda.
Import Qzd5f Qzd54 Qzd57 Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qz66d Qzd64.
Import Qzd65 Qz993 Qzd66 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz43d Qz31a Qz319 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18 Qzde7 Qzd77 Qzdea Qzd6c Qz1445 Qze55 Qze1d.
Import Qze58 Qz1446 Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz63b Qz1456 Qzf80 Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz65a Qz5f7 Qz654 Qzefd.
Import Qz0 Qz196 Qz39b Qz63d Qz2f0 Qz97e Qz3c Qz52 Qz3e Qz2f9 Qz4c.
Import Qz15d Qz3a7 Qz70 Qz159 Qz4d Qz1c8 Qz63a Qz638 Qz63c Qz650.
Import Qz651 Qz64b Qz5c5 Qz161 Qz186 Qz17c Qz652 Qz653 Qz525 Qz5e0 Qz5c6 Qz562.
Import Qz656 Qz657 Qz356 Qz5d0 Qz658 Qz52c Qz5ce Qz65e Qz65d Qz65f.
Import Qz664 Qz665 Qz67d Qz67a Qz67e Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e.
Import Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qz680 Qz98f Qz69b Qz679 Qz67c Qz990.
Import Qz69e Qzcd7 Qz3a8.
Import Qz5d1 Qz49 Qza6 Qzcd8 Qzcd9 Qz6ae Qz5c3 Qz1436 Qz143f Qz1227 Qz13e7.
Import Qz1441 Qz9fa Qzd78 Qz14ed Qz1519 Qz195 Qz15f Qz885 Qza4 Qz60 Qz13da Qz131.
Import Qz6f Qz1b Qz13db Qz154 Qz31 Qz13de Qz13df Qz172 Qz95b Qz10a8 Qz684 Qz13e1.
Import Qzc2c Qz13e2 Qza8 Qz2b8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz13e5 Qz47b Qz1457.
Import Qz13e6 Qz14a2 Qz320 Qz14fd Qz1517 Qz65c Qz1518 Qz14a3 Qz145b Qz1458 Qz68d Qzdd5.
Import Qz145c Qzcf7 Qze20 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105.
Import Qz77 Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Import Qz387 Qz249 Qzd7 Qze6 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7.
Import Qze5 Qz3b8 Qz3b9 Qz123 Qz29f Qz3bb Qz3ae Qz33d Qz64 Qzca Qz3bc.
Import Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c3 Qz3c4 Qz3c5 Qz3c6.
Import Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342.
Import Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz400.
Import Qz434 Qz432 Qz317 Qz318 Qz43b Qz43c Qz4cb Qz2b7 Qz31b Qz31d Qz31e Qz5d5.
Import Qz5dc Qz5d6 Qz5dd Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz3d Qz5a Qz12 Qz10.
Import Qzd8 Qza18 Qz14f Qz10a5 Qz13dc Qz13dd Qzfe6 Qz141a Qz10a9 Qz141b Qzfe4 Qz141c.
Import Qz141d Qz141e Qz1421 Qz1422 Qz1425 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz43 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65.
Import Qza1 Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz659 Qz65b Qz660 Qz685 Qz661.
Import Qz686 Qz662 Qz687 Qz688 Qz153 Qz689 Qz5ed Qz586 Qz68a Qz15b Qz5a8.
Import Qz68b Qz68c Qz649 Qz972 Qz5c9 Qz5cd Qz5c7 Qz163 Qz994 Qz974 Qz4d2.
Import Qz9b6 Qz9b8 Qz4d1 Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5.
Import Qz9f6 Qz4c1 Qzefa Qz1444 Qz1654 Qz160 Qz17b Qz170 Qz7d Qz107 Qz17e.
Import Qz93 Qz15e Qza5 Qz17f Qz180 Qz181 Qz17d Qz182 Qz184 Qz185 Qz517 Qz518.
Import Qz16f Qz520 Qz51e Qz16e Qz524 Qz523 Qz16d Qz52b Qz16c Qz533 Qz51c.
Import Qz9fb Qz9f8 Qz9f9 Qz9fe Qzdee Qz599 Qze04 Qzded Qzd7b Qz543 Qz564.
Import Qze05 Qze06 Qze07 Qze09 Qz544 Qz328 Qzdeb Qze0f Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qze19 Qze1a Qze15 Qze1e Qze3d Qze39 Qze3c Qze44 Qze48.
Import Qze1f Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz18 Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qz58e Qz589.
Import Qze0b Qze0d Qze0e Qzda9 Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13.
Import Qze1c Qzfd7 Qz62f Qz34b Qz2f7 Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1.
Import Qz10db Qz10dc Qz1655 Qz1657 Qz1659 Qz165b Qzc31 Qz1658 Qz165c Qz9a9 Qz6ad.
Import Qz315 Qz323 Qz324 Qz325 Qz326 Qz346 Qz347 Qz348 Qz2e Qz34c Qz34d Qz12fe.
Import Qz12f9 Qzc99 Qzdf8 Qz9ae Qzc95 Qzc62 Qzea6 Qz12ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

Local Lemma cache_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.

(* The cells the witness storage cache depends on: the ws record and the cache table segments. *)
Import Qz165e Qz1a5a Qz264a Qz265b.








(* storage_index_system_live with the reader_protected cache-site premise replaced by its
   provenance: the witness storage cache instance at the idx_start_storage entry is apart from
   the protected regions, the read table and the key buffer, and the instance reaches each
   ws_storage_trie entry unchanged. *)
End Qz265c.

Module Qz265d.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz1aa0 Qz1454 Qz13d8 Qz13d7 Qzaea Qz891 Qz31c Qzc77 Qz1d Qz9b3 Qz436 Qz5f2 Qzcab Qz31f Qz316.
Import Qz437 Qz22 Qz9e3 Qz60f Qz43d Qz319.
Import Qz1f2f Qz1f30 Qz15ce Qz9ff.
Import Qz1458 Qz13e5 Qz2646 Qz19bd Qz1654 Qz19bb.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz2647 Qz19f8 Qz19e5 Qz19b6 Qz19e2 Qz19d1 Qz1654 Qzc31 Qz1655 Qzd5f Qzf80 Qz1454 Qz1445 Qz1453 Qz1669 Qz165e Qz164a Qz164e Qz164f Qz15f7 Qze1d.
Import Qz1a08 Qz19f9 Qz19fa Qz2648 Qz14e9.
End Qz265d.

Module Qz265e.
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
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz14be Qzd6b Qz164f Qz13e7 Qz13e6 Qzd5f Qz13e5 Qzd62 Qz319 Qzdb Qz3 Qz2f5 Qz19fe Qz1 Qz14e7 Qz164e Qz437 Qzd68 Qz436 Qz1f2f Qz22 Qz18b4 Qz19bb Qz15ce Qz2659 Qz2658 Qz43d Qz17 Qz1453 Qz9e3 Qz2ff Qz60f Qz164a Qz13d7 Qz31f Qz7e Qz9ff Qz19b8 Qz19b9 Qz175c Qz19b6 Qz19e2 Qz19bd Qz1a5a Qz1445 Qzc77 Qz1a3 Qz1967 Qz67b Qz9fd Qz1d Qz19bc Qz13d8 Qz19d1 Qz165e Qz1654 Qz1655 Qz19f8 Qz1aa0 Qz1454 Qz162 Qze1d Qz4b Qzc31.
Open Scope N_scope.

Local Abbreviation alloc_body:=(index_record_alloc true).
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
(* Choose a single catalog witness at the read and allocation cuts.
   A different logical catalog for the same memory can include records
   that have no part in this scan. *)
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))storage_reader_names.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qz2f5.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member after_storage_mark)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute; reflexivity. Qed.
Theorem covered_registered_storage_witness_suffix input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) ->
storage_cache_sites s X ->Tables s ->index_message_separation s msg ->covers_runtime_lookup s bs tx msg owns X ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\contained_word b n a) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Tables t /\index_message_separation t msg) /\index_scan_observations s t tx wanted.
Proof.
intros owns Tables Decl start Sys At U Pair H Al Low Limit Nib Bounds Cache Ts Stable Cover Dc Ic Wc Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al').
unfold heap_ptr_at in P;rewrite P in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
assert(Words:forall b n a,X b n ->contained_word b n a ->memory t a=memory s a).
{ intros b len a Part W;destruct(Bounds b len Part)as(B & Size & End & Sponge & Nibbles);pose proof W as(L & E).
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
split;[split|split].
- apply(registered_scan_with_tables t bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun h p r z=>forall b k,directory_read_piece t h dir p r z b k -> X b k)).
exact(registered_scan_keeps_read_cover s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X Ms Dc H P Al' Span Cover Ic Names D Byte Words).
- exact(registered_separation_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names (builder_index_name false) ltac:(cbn;tauto)) D Byte Cover Ic Words).
- exact(scan_descriptor_owned_frame s t bs tx msg fence first owns X (proj1 Ts) Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.

Theorem covered_registered_storage_allocation {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp ret X (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial alloc_body s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->has_word s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall b n,X b n ->segment_apart b n buf 64) ->storage_index_live s hp buf X ->
Tables s ->index_message_separation s msg ->covers_runtime_lookup s bs tx msg owns X ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\contained_word b n a) ->
evaluate(alloc_body,s)=(Some(panSem.Return ret),t) ->
(Tables t /\index_message_separation t msg) /\index_scan_observations s t tx wanted.
Proof.
intros owns Tables M Base Root H Al Limit Low Buf End Align K Bounds Away Live Ts Stable Cover Dc Ic Wc Run.
destruct(storage_allocation_runtime initial s t hp buf ret bs tx msg fence first owns X M Base Root H Al Limit Low Buf End Align K Bounds Away Live (proj1 Ts) Cover Run)as((top & P & Al' & Span & Ix) & Runtime & Words).
pose proof(path_mapped _ _ _ _ M Root)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof(storage_allocation_frame_keys)as All;apply List.forallb_forall with(x:=k) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & At);exact(run_keeps_key _ _ Closed (alloc_body,s)(proj1 Ms)At _ _ Run). }
split;[split|split].
- apply(registered_scan_with_tables t bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun h p r z=>forall b k,directory_read_piece t h dir p r z b k -> X b k)).
exact(registered_scan_keeps_read_cover s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X Ms Dc H P Al' Span Cover Ic Names D Byte Words).
- exact(registered_separation_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names (builder_index_name false) ltac:(cbn;tauto)) D Byte Cover Ic Words).
- exact(scan_descriptor_owned_frame s t bs tx msg fence first owns X (proj1 Ts) Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.

Theorem covered_initialized_storage_getter input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower ret (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_pre_tx_storage)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
sourceBase<=w2n bs ->Tables s ->index_message_separation s msg ->has_word s(strlit "addr")addr ->gas_cell s tx 32=Word outer ->indexed_row_key s outer addr ->
(forall a,wanted a ->exists b n,owns b n /\contained_word b n a) ->
(forall u hp,reached(function_body guestFn_get_pre_tx_storage)s after_storage_mark u ->Tables u ->heap_ptr_at u hp ->
exists nib X,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) /\
storage_cache_sites u X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) ->
evaluate(function_body guestFn_get_pre_tx_storage,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Tables t /\index_message_separation t msg) /\index_scan_observations s t tx wanted.
Proof.
intros owns Tables D start Sys At U Pair Low Initial Sep Arg Slot Row Owned Cache Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
refine(full_registered_storage_getter s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer ret wanted Ms Initial Sep Arg Slot Row Owned _ Run).
intros u v Reach Local Tu Su Tail.
pose proof(proj1 Tu)as(hp & os & fs & ws & H & Al & Limit & Before & Tx & Fence & After & Bound & _).
destruct(Cache u hp Reach Tu H)as(nib & X & Nib & Bounds & Sites & Cover & Dc & Ic & Wc).
pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Tail in Time;cbn[snd]in Time.
exact(covered_registered_storage_witness_suffix input ctxt s0 k sys u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X wanted D Sys(reached_trans _ _ _ _ _ _ At Reach)U Pair H Al ltac:(lia) Limit Nib Bounds Sites Tu Su Cover Dc Ic Wc Tail ltac:(lia)).
Qed.

Theorem covered_initialized_index_from_transaction_address input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys index_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->has_word en(strlit "addr")addr ->has_word en(strlit "key")slot ->
Tables en ->index_message_separation en msg ->
(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n /\contained_word b n a) ->
indexed_transaction_address en tx addr ->
(forall u hp,reached index_body en after_storage_mark u ->Tables u ->heap_ptr_at u hp ->
exists nib X,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) /\
storage_cache_sites u X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) ->
(forall u hp,reached index_body en (index_record_alloc true)u ->Tables u ->heap_ptr_at u hp ->
exists X,(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live u hp buf X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Tables t /\index_message_separation t msg) /\index_scan_observations en t tx wanted.
Proof.
intros owns Tables D start Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(registered_index_from_transaction_address en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot ret wanted(path_mapped _ _ _ _ M Root) KB A K BsHi BufHi Away Init Sep Source _ _ Run).
- intros g z v G Arg Key ((Tg & Sg) & Og) (outer & Slot & Row) Get.
pose proof(reached_return_time _ _ _ _ G)as Time;rewrite Run,Get in Time;cbn[snd]in Time.
destruct(covered_initialized_storage_getter input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G) U Pair Low Tg Sg Arg Slot Row Owned
(fun u hp Path=>Cache u hp(reached_trans _ _ _ _ _ _ G Path))Get ltac:(lia))as(Post & O).
exact(conj Post(scan_observations_trans en g z tx wanted Og O)).
- intros u z v Site Key Arg Slot ((Tu & Su) & Ou) Alloc.
pose proof(proj1 Tu)as(hp & os & fs & ws & H & Pal & Limit & Before & Tx & Fence & After & Bound & _).
destruct(Fresh u hp Site Tu H)as(X & Bounds & Aside & Live & Cover & Dc & Ic & Wc).
destruct(covered_registered_storage_allocation start u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp v X wanted M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)H Pal Limit ltac:(lia) ltac:(unfold sourceBase in Low;lia) ltac:(lia) Al Key Bounds Aside Live Tu Su Cover Dc Ic Wc Alloc)as(Post & O).
exact(conj Post(scan_observations_trans en u z tx wanted Ou O)).
Qed.
End Qz265e.

Module Qz265f.
Import Qz265d.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz1aa0 Qz1454 Qz13d8 Qz13d7 Qzaea Qz891 Qz31c Qzc77 Qz1d Qz9b3 Qz436 Qz5f2 Qzcab Qz31f Qz316.
Import Qz437 Qz22 Qz9e3 Qz60f Qz43d Qz319.
Import Qz1f2f Qz1f30 Qz15ce Qz9ff.
Import Qz1458 Qz13e5 Qz2646 Qz19bd Qz1654 Qz19bb.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz2647 Qz19f8 Qz19e5 Qz19b6 Qz19e2 Qz19d1 Qz1654 Qzc31 Qz1655 Qzd5f Qzf80 Qz1454 Qz1445 Qz1453 Qz1669 Qz165e Qz164a Qz164e Qz164f Qz15f7 Qze1d.
Import Qz1a08 Qz19f9 Qz2648 Qz14e9.
Import Qz1a11 Qz2649 Qz19fa Qz19ef.
End Qz265f.

Module Qz2660.
Import Qzd54 Qz680 Qz39b.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz1aa0 Qz1454 Qz13d8 Qz13d7 Qzaea Qz891 Qz31c Qzc77 Qz1d Qz9b3 Qz436 Qz5f2 Qzcab Qz31f Qz316.
Import Qz437 Qz22 Qz9e3 Qz60f Qz43d Qz319.
Import Qz1f2f Qz1f30 Qz15ce Qz9ff.
Import Qz1458 Qz13e5 Qz2646 Qz19bd Qz1654 Qz19bb.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz2647 Qz19f8 Qz19e5 Qz19d1 Qz1654 Qzc31 Qz1655 Qzd5f Qzf80 Qz1454 Qz1453 Qz1669 Qz165e Qz164a Qz164e Qz164f Qz15f7 Qze1d.
Import Qz1a08 Qz19f9 Qz19fa Qz2648 Qz14e9.
Import Qz1a11 Qz1a0b Qz19b6 Qz19e2.
Import Qz1445.
Lemma registered_read_row_above_block {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp r:
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
retained_read_row en hp bo bo bs r ->
forall b len,instance_segments r b len ->w2n bs+80<=w2n b.
Proof.
intros(_ & top & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & _) (_ & Slot & Low & Cap & _ & Ready & _) b len Piece.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member en bs _ _ account_index_table B Member)as(xs & q & ys & Eq & Bind & _).
assert(InR:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 G q InR)as(Rq & Aq).
assert(E:table_address r=table_address q)by(pose proof(proj2 Slot)as S;pose proof(proj2 Bind)as V;change(gas_cell en bs 72=Word(table_address q))in V;congruence).
assert(r=q)by(exact(reusable_address_unique en hp top r q Ready Rq E));subst q.
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Pref:regular(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(Aq _ _ b len Pref Piece)as Dis;unfold segment_apart in Dis;change(w2n(n2w 88:word 64))with 88 in Dis.
destruct Ready as(Base & Width & Wide & Content);pose proof(reusable_table_contents_segments en hp _ _ _ _ Content Base Wide b len Piece)as Range;lia.
Qed.
End Qz2660.

Module Qz2661.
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
Import Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz63b Qz1456 Qzf80.
Local Lemma reached_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.
Import Qz9f7.
End Qz2661.

Module Qz2662.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Example storage_allocation_frame_keys:
forallb(fun k=>forallb(Qz2f5.entry_ok k builder_fill_member)(functions guestAst) &&keeps_key k builder_fill_member alloc_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qze58 Qze55 Qz1758 Qz11fa Qz1a0e Qze1d Qz1445 Qz1453 Qzd78.
Theorem storage_allocation_retains_read_row {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X bo out r:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial alloc_body s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->has_word s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall b n,X b n ->segment_apart b n buf 64) ->storage_index_live s hp buf X ->
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
retained_read_row s hp bo out bs r ->truncate_row s hp r ->
evaluate(alloc_body,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\truncate_row t top r /\retained_read_row t top bo out bs r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Row Link Run.
destruct(storage_allocation_runtime initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)
as((top & Pt & AlT & Span & Ix) & Runtime & Words).
destruct(runtime_group_snapshot s bs tx msg fence first hp region Tables H)as(os & fs & ws & B & T & W & Group & _).
assert(Keep:forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H B T W Group a C)as(p & len & R & Cell);exact(Words p len a R Cell). }
destruct Row as(Bs & (D & Old) & BL & BH & Lo & R & Str & Outside & Miss & Sep).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(gas_cell s bs 72=Word(table_address q))in Field.
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Group q J))R);congruence);subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(L:truncate_row t top r).
{ apply(widen_truncate_row t hp top r (proj1 Span));apply(truncate_row_segments s t hp r Link Dom Byte).
intros b len a Seg Cell;apply Keep;right;right;right;exists r,b,len;auto. }
exists top;refine(conj Pt(conj AlT(conj Span(conj L _)))).
pose proof Runtime as(h & oo & ff & ww & Ptr & A & Max & BLt & Tx & Fence & After & Bound & BsT & _).
refine(conj BsT(conj(conj _ _) (conj BL(conj _ (conj Lo(conj (proj1 L)(conj Str(conj Outside(conj Miss Sep))))))))).
- rewrite Dom;exact D.
- unfold gas_cell in Old|-*;rewrite Keep;[exact Old|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- lia.
Qed.
End Qz2662.

Module Qz2663.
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
Import Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz63b Qz1456 Qzf80.
Import Qz1458 Qz1459 Qz145a Qz13e6 Qz13e7.
Import Qz145c Qz13e5.
Definition builder_index_body(storage:bool):=function_body(if storage then guestFn_idx_start_storage else guestFn_idx_start_account).
Import Qz2661 Qz2662 Qzf0b Qz1967 Qz1654.
End Qz2663.

Module Qz2664.
Import Qz265a Qz2658.
Import Qz265c Qz1a5a Qz264b Qz15ce.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz1aa0 Qz1454 Qz13d8 Qz13d7 Qzaea Qz891 Qz31c Qzc77 Qz1d Qz9b3 Qz436 Qz5f2 Qzcab Qz31f Qz316.
Import Qz437 Qz22 Qz9e3 Qz60f Qz43d Qz319.
Import Qz1f2f Qz1f30 Qz15ce Qz9ff.
Import Qz1458 Qz13e5 Qz2646 Qz19bd Qz1654 Qz19bb.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz2647 Qz19f8 Qz19e5 Qz19b6 Qz19e2 Qz19d1 Qz1654 Qzc31 Qz1655 Qzd5f Qzf80 Qz1454 Qz1445 Qz1453 Qz1669 Qz165e Qz164a Qz164e Qz164f Qz15f7 Qze1d.
Import Qz19fe.
End Qz2664.

Module Qz2665.
Import Qz265a Qz2658.
Import Qz265c Qz1a5a Qz264b Qz15ce.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz1aa0 Qz1454 Qz13d8 Qz13d7 Qzaea Qz891 Qz31c Qzc77 Qz1d Qz9b3 Qz436 Qz5f2 Qzcab Qz31f Qz316.
Import Qz437 Qz22 Qz9e3 Qz60f Qz43d Qz319.
Import Qz1f2f Qz1f30 Qz15ce Qz9ff.
Import Qz1458 Qz13e5 Qz2646 Qz19bd Qz1654 Qz19bb.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz2647 Qz19f8 Qz19e5 Qz19b6 Qz19e2 Qz19d1 Qz1654 Qzc31 Qz1655 Qzd5f Qzf80 Qz1454 Qz1445 Qz1453 Qz1669 Qz164a Qz164e Qz164f Qz15f7 Qze1d.
Import Qz19fe.
Import Qz1a11 Qz1a3b Qz1a3c Qz2663 Qz2664 Qz165e Qz437.
End Qz2665.

Module Qz2666.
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
Import Qz13e7 Qzd5f Qz319 Qz3 Qz2f5 Qz1 Qz165d Qz994 Qz437 Qz436 Qz22 Qz1ad Qz43d Qz17 Qz2ff Qz60f Qz9e5 Qz13d7 Qz63b Qz31f Qz7e Qz50 Qz1445 Qz1456 Qzc77 Qzd78 Qzefd Qz1a3 Qzd6c Qz5 Qz67b Qz9fd Qz1d Qz13d8 Qz165e Qz1654 Qz1655 Qz1454 Qz162 Qz9f7 Qz165c Qz4b Qzc31.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

Local Lemma cache_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.

(* The cells the witness storage cache depends on: the ws record and the cache table segments. *)
Theorem scan_reader_keeps_cached input ctxt s0 k sys u v lower bs bo out hp r key rv(P:word 64->N->Prop)ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys get_body u ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
retained_read_row u hp bo out bs r ->
heap_ptr_at u hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
(forall b n,P b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n bs<=w2n b) ->apart_from P r ->
sourceBase<=w2n ws ->witness_storage_cache u hp ws item ->apart_from P item ->
(forall b n,cache_cells ws item b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->apart_from(cache_cells ws item)r ->
(forall before cache h,reached get_body u after_storage_mark before ->heap_ptr_at before h ->w2n h<=w2n heap_limit ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->witness_storage_cache before h ws item ->
reached after_storage_mark before cache_body cache ->exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item) ->
has_word u(strlit "addr")key ->evaluate(get_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
(exists stop,heap_ptr_at v stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit) /\
forall b n a,P b n ->contained_word b n a ->memory v a=memory u a.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Bounds Apart
WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mu.
split.
{ destruct(returning_marked_heap_floor get_body u v(w2n hp)rv (proj1 Mu) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop & Ptr & Span).
pose proof(Qz437.declaration_base _ _ _ D)as Base.
assert(Range:heap_in_range u).
{ exists hp;split;[exact H|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);pose proof(proj1(proj2(proj2(proj2 Row))));split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(get_body,u)(reached_trans _ _ _ _ _ _ Sys At) eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Pt & _ & _ & Align).
unfold heap_ptr_at in Ptr;rewrite Ptr in Pt;injection Pt as <-.
exists stop;auto. }
intros b n a Pb Cell.
destruct(storage_lookup_frame_reached_read get_body u u v key rv(reached_root _ _)(proj1 Mu)A Run)
as[Frame|(en & fin & before & last & rv' & Visit & Entry & Addr & Mark & Back & _ & Reach & Read & Exit)].
- exact(f_equal(fun x=>memory x a)Frame).
- pose proof(retained_read_row_frame u en hp bo out bs r Entry Row)as RowEn.
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
pose proof RowEn as(Bs & Slot & _ & _ & _ & Ready & _).
destruct(returning_block_mark en fin bs(table_address r)rv'(proj1 Men)Bs Slot Mark)as(en2 & fin2 & val & k2 & E2 & X2 & _ & T & K & V & SetRun).
assert(Ready2:reusable_instance_ready en2 hp r).
{ destruct Ready as(L & W & Wd & C);split;[exact L|split;[exact W|split;[exact Wd|]]].
apply(reusable_contents_frame en en2 hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl).
- change(memaddrs(state_frame en2)=memaddrs(state_frame en));rewrite E2;reflexivity.
- change(be(state_frame en2)=be(state_frame en));rewrite E2;reflexivity.
- intros b0 n0 c0 _ _;change(memory(state_frame en2)c0=memory(state_frame en)c0);rewrite E2;reflexivity. }
assert(H2:heap_ptr_at en2 hp)by(change(heap_ptr_at(state_frame en2)hp);rewrite E2;exact Hen).
assert(M2:mapped en2)by(change(mapped(state_frame en2));rewrite E2;exact Men).
assert(SetKeep:forall(Q:word 64->N->Prop),(forall b n,Q b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->apart_from Q r ->
forall b n a,Q b n ->contained_word b n a ->memory fin a=memory en a).
{ intros Q QB QA b0 n0 a0 Qb Ca;destruct(QB b0 n0 Qb)as(Q1 & Q2 & Q3).
change(memory(state_frame fin)a0=memory(state_frame en)a0);rewrite X2,<-E2;change(memory fin2 a0=memory en2 a0).
exact(reusable_set_segment en2 fin2 hp r k2(n2w 1)val Ready2 H2 Hi M2 T K V SetRun b0 n0 a0 Q1 Q2 Q3
(proj1(apart_as_segments Q r)QA b0 n0 Qb)Ca). }
assert(Rec:memory fin a=memory en a).
{ refine(SetKeep P _ Apart b n a Pb Cell);intros b0 n0 Q;destruct(Bounds b0 n0 Q)as(Q1 & Q2 & Q3 & _);lia. }
destruct(returning_marked_heap_floor (function_body guestFn_record_pre_state_read) en fin(w2n hp)rv' (proj1 Men) eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hen(conj(N.le_refl _)Hi)))Mark)as(mid & Ptr & Span).
assert(BeforeBs:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(state_frame before))(strlit "bs")=Some(ValWord bs));rewrite Back.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _(proj1 Qz9e5.block_pointer_after_init)(function_body guestFn_record_pre_state_read,en)(proj1 Men)eq_refl _ _ Mark);exact Bs. }
change(heap_ptr_at(state_frame fin)mid)in Ptr;rewrite <-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Mb.
assert(WsG:FLOOKUP(globals fin)(strlit "ws")=FLOOKUP(globals en)(strlit "ws")).
{ change(FLOOKUP(globals(state_frame fin))(strlit "ws")=FLOOKUP(globals(state_frame en))(strlit "ws"));rewrite X2,<-E2.
exact(run_keeps_key _ _(proj1 cache_setter_retains_ws)(function_body guestFn_htab_set,en2)(proj1 M2)(proj2 cache_setter_retains_ws)_ _ SetRun). }
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Byte & _).
assert(WB:witness_storage_cache before mid ws item).
{ apply(witness_cache_frame_eq fin before mid ws item Back).
apply(witness_cache_segment_frame en fin hp mid ws item(witness_cache_frame_eq u en hp ws item Entry WC)(proj1 Span)Dom Byte WsG).
exact(SetKeep _ CacheBounds CacheApart). }
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate(get_body,u)))<=clock(snd(evaluate(after_storage_mark,before))))by exact(cache_return_clock _ _ _ _ Reach).
rewrite Run,Read in C;cbn in C;lia. }
assert(EndB:lower<=clock(snd(evaluate(after_storage_mark,before))))by(rewrite Read;exact End).
assert(Sites:storage_cache_sites before P).
{ apply(initialized_decoder_cache_sites start before P lower M (Qz437.declaration_base _ _ _ D) U Pr (reached_trans _ _ _ _ _ _ Sys Site) EndB Mb).
intros cache AtC;destruct(Entries before cache mid Reach Ptr(proj2 Span)EndB WB AtC)as(h' & Hc & Wc).
exists ws,(table_address item);split;[exact WsLow|exists h',item;exact(conj Hc(conj eq_refl(conj Wc CacheSep)))]. }
destruct(Bounds b n Pb)as(B88 & B24 & Bhp & Bbs).
assert(Suffix:memory last a=memory before a).
{ refine(storage_suffix_word input ctxt s0 k sys before last rv bs mid a lower P D Sys Site U Pr Ptr(proj2 Span)BeforeBs Floor _ _ Sites Read End).
- unfold contained_word in Cell;lia.
- exists b,n;split;[exact Pb|split;[exact Cell|split;[exact B88|split;[exact B24|lia]]]]. }
rewrite(f_equal(fun x=>memory x a)Exit:memory v a=memory last a),Suffix.
rewrite(f_equal(fun x=>memory x a)Back:memory before a=memory fin a),Rec.
exact(f_equal(fun x=>memory x a)Entry).
Qed.
End Qz2666.

Module Qz2667.
Import Qz5f7.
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
Import Qz2a0 Qz2666 Qz13e7 Qz13e2 Qzd5f Qz145c Qz13e5 Qzdb Qz3 Qz2f5 Qz1 Qz437 Qz436 Qz46 Qz22 Qz68d Qz191 Qz17 Qz1458 Qz1453 Qz2ff Qz60f ProtectedGlobal Qz13d7 Qz7e Qz50 Qz1445 Qz1456 Qzc2c Qzd78 Qz1a3 Qzd6c Qz5 Qz49 Qz67b Qz9fd Qz1d Qz13d8 Qz192a Qz165e Qz1654 Qz1655 Qz1657 Qz162 Qz9f7 Qz131 Qz4b Qzc31.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

Theorem scan_key_piece {F}(s t:state 64 F) p buf hp bs bo out r:
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
retained_read_row s hp bo out bs r ->heap_ptr_at s hp ->
(forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64) ->
evaluate(p,s)=(None,t) ->
locals t=locals s /\heap_ptr_at t hp /\retained_read_row t hp bo out bs r.
Proof.
intros Piece M K Fit Row H Apart Run.
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K Fit Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall b n a,retained_read_regions bs r b n ->contained_word b n a ->memory t a=memory s a).
{ intros b n a Region [Low End];specialize(Apart b n Region);unfold segment_apart in Apart;apply Around;lia. }
assert(Linked:reusable_instance_ready t hp r).
{ pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Row))))))as(L & W & Wide & C).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl Dom Byte).
intros b n a Seg Cell;exact(Keep b n a (or_intror Seg) Cell). }
split;[exact Loc|split;[unfold heap_ptr_at;now rewrite Same| ]].
destruct Row as(Bs & (D & Old) & BL & BH & Lo & Ready & Stride & Outside & Miss & Dis).
split;[now rewrite Same|split;[split;[now rewrite Dom|unfold gas_cell in *;rewrite(Keep bs 80 _ (or_introl(conj eq_refl eq_refl)));[exact Old|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[exact Linked|auto]]]].
Qed.

Definition scan_index {F} hp bs bo out r(s:state 64 F):=heap_ptr_at s hp /\retained_read_row s hp bo out bs r.
Lemma scan_index_frame {F} hp bs bo out r(s t:state 64 F):state_frame t=state_frame s ->scan_index hp bs bo out r s ->scan_index hp bs bo out r t.
Proof.
intros Frame(H & R);split;[change(heap_ptr_at(state_frame t)hp);now rewrite Frame|exact(retained_read_row_frame s t hp bo out bs r Frame R)].
Qed.
Section Cached.
Context {F:Type}(initial:state 64 F)(en:state 64 F)(h0 buf addr hp bs bo out ws:word 64)(r ix item:table_instance)(owns:word 64->N->Prop)(lower:N).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached Qz1d.entry_call initial index_body en.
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
scan_index hp bs bo out r getter ->has_word getter(strlit "addr")addr ->
FLOOKUP(globals getter)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready getter hp ix ->
witness_storage_cache getter hp ws item ->
evaluate(get_body,getter)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
placed_index_live ix h0 buf owns mid /\owns_kept owns getter mid.

Definition scan_cached_at(s:state 64 F):=scan_index hp bs bo out r s /\has_word s(strlit "addr")addr /\has_word s(strlit "kb")buf /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\instance_ready s hp ix /\witness_storage_cache s hp ws item.
Definition scan_cached_ok p:=forall(s t:state 64 F)rv,reached index_body en p s ->scan_cached_at s ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->placed_index_live ix h0 buf owns t /\owns_kept owns s t.

Lemma scan_cached_live s:scan_cached_at s ->placed_index_live ix h0 buf owns s.
Proof.
intros((H & _) & _ & _ & G & Ready & _);exists hp,ix;exact(conj H(conj Al(conj Range(conj G(conj Width(conj Ready(conj Sep(conj eq_refl(or_introl eq_refl))))))))).
Qed.
Lemma scan_cached_fit:w2n buf+64<=dimword 64.
Proof. pose proof(w2n_lt h0);lia. Qed.
Lemma scan_cached_mapped p s:reached index_body en p s ->mapped s.
Proof. intro At;exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At)). Qed.

Lemma scan_cached_key p q:index_key_piece p ->falls_through p=true ->scan_cached_ok q ->scan_cached_ok(Seq p q).
Proof.
intros Piece Fall Next s t rv At(Idx & A & K & G & Ready & WC)Run Time.
pose proof(scan_cached_mapped _ _ At)as Ms.
destruct(returning_sequence _ _ _ _ _ Fall Run)as(u & Put & Tail).
destruct Idx as(H & Row).
destruct(scan_key_piece s u p buf hp bs bo out r Piece Ms K scan_cached_fit Row H Apart Put)as(Loc & Hu & Ru).
destruct(builder_key_piece_frame s u buf p Piece(proj1 Ms)K scan_cached_fit Put)as(_ & Around).
assert(Same:forall k,FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(routine_keeps_global_sound k 5)p _ s u _(proj1 Ms)Put).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Put)as(Dom & _ & Byte & _).
assert(ReadyU:instance_ready u hp ix).
{ destruct Ready as(L & W & Wide & C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s u hp hp _ _ _(table_lanes ix)_ C(N.le_refl _)W eq_refl Dom Byte).
intros b n cell Seg Cell;apply Around.
pose proof(Sep buf 64 b n(or_intror(conj eq_refl eq_refl))Seg)as Ap2;unfold segment_apart,contained_word in *;lia. }
assert(WU:witness_storage_cache u hp ws item).
{ apply(witness_cache_segment_frame s u hp hp ws item WC(N.le_refl _)Dom Byte(Same _)).
intros b n a Cc Cell;apply Around;pose proof(CacheBuf b n Cc)as Ap2;unfold segment_apart,contained_word in *;lia. }
assert(Fu:scan_cached_at u).
{ split;[exact(conj Hu Ru)|split;[unfold has_word;rewrite Loc;exact A|split;[unfold has_word;rewrite Loc;exact K|split;[rewrite Same;exact G|split;[exact ReadyU|exact WU]]]]]. }
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))Fu Tail Time)as(Fin & Kept).
split;[exact Fin|intros b len a O Cell;rewrite(Kept b len a O Cell);apply Around].
pose proof(Away b len O)as Ap2;unfold segment_apart,contained_word in *;lia.
Qed.

Lemma scan_cached_read_bind:scan_cached_ok(builder_read_bind true).
Proof.
intros s t rv At(Idx & A & K & G & Ready & WC)Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Men.
destruct(builder_after_getter true index_body en s t addr buf rv(proj1 Men)At A K Run)
as(getter & mid & pre & last & val & GetAt & Entry & Arg & Get & PreAt & Back & Buffer & Tail & Exit & Cl & Lower).
destruct(Getter getter mid val GetAt(scan_index_frame hp bs bo out r s getter Entry Idx)Arg
ltac:(change(FLOOKUP(globals(state_frame getter))(builder_index_name true)=Some(ValWord(table_address ix)));rewrite Entry;exact G)
(ready_frame s getter hp ix Entry Ready)(witness_cache_frame_eq s getter hp ws item Entry WC)Get ltac:(lia))as(LiveMid & K1).
pose proof(placed_index_allocation initial index_body en h0 buf owns M Base Root Owned Away BufLow BufHigh BufAl Low ix)as LA.
destruct(LA pre last rv PreAt Buffer(placed_index_frame ix h0 buf owns mid pre Back LiveMid)Tail)as(Fin & K2).
split;[exact(placed_index_frame ix h0 buf owns last t Exit Fin)|].
intros b len a O Cell.
rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a),(K2 b len a O Cell).
rewrite(f_equal(fun x=>memory x a)Back:memory pre a=memory mid a),(K1 b len a O Cell).
exact(f_equal(fun x=>memory x a)Entry).
Qed.

Lemma scan_cached_lookup retshape args g e:
scan_cached_ok(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(builder_read_bind true))).
Proof.
intros s t rv At Fs Run Time.
pose proof(scan_cached_mapped _ _ At)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(function_body guestFn_htab_get).
pose proof(get_return_frame(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:state_frame pre=state_frame s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(index_skipped_or_returned _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit & Body)].
- split;[exact(placed_index_frame ix h0 buf owns s t(eq_trans Exit(eq_trans Hit Fr))(scan_cached_live s Fs))|].
intros b len a _ _;rewrite(f_equal(fun x=>memory x a)(eq_trans Exit Hit):memory t a=memory pre a);exact(Same a).
- destruct Fs as(Idx & A & K & G & Ready & WC).
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Fp:scan_cached_at pre).
{ split;[exact(scan_index_frame hp bs bo out r s pre Fr Idx)|split;[unfold has_word;rewrite Loc by discriminate;exact A|split;[unfold has_word;rewrite Loc by discriminate;exact K|split]]].
- change(FLOOKUP(globals(state_frame pre))(builder_index_name true)=Some(ValWord(table_address ix)));rewrite Fr;exact G.
- split;[exact(ready_frame s pre hp ix Fr Ready)|exact(witness_cache_frame_eq s pre hp ws item Fr WC)]. }
destruct(scan_cached_read_bind pre last rv Visit Fp Body ltac:(lia))as(Fin & Kept).
split;[exact(placed_index_frame ix h0 buf owns last t Exit Fin)|].
intros b len a O Cell;rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a),(Kept b len a O Cell);exact(Same a).
Qed.

Theorem scan_cached_index_body t rv:
scan_cached_at(set_var(strlit "kb")(ValWord buf)en) ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
placed_index_live ix h0 buf owns t /\owns_kept owns en t.
Proof.
intros Fx Key Run Time.
pose proof(reached_root index_body en)as At.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(x & last & Read & _ & Visit & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final).
rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
change(FLOOKUP(globals en)builder_key=Some x)in Read;rewrite Key in Read;injection Read as <-.
assert(Ex:state_frame t=state_frame last)by(rewrite Final;reflexivity).
assert(Tl:lower<=clock last).
{ assert(Cl:clock t=clock last)by(rewrite Final;reflexivity);lia. }
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:scan_cached_ok q);
[|destruct(P st last rv Visit Fx Tail Tl)as(Fin & Kept)] end.
- repeat first[solve[apply scan_cached_lookup]|apply scan_cached_key;[unfold index_key_piece;auto 6|reflexivity|]].
- split;[exact(placed_index_frame ix h0 buf owns last t Ex Fin)|].
intros b len a O Cell;rewrite(f_equal(fun s=>memory s a)Ex:memory t a=memory last a),(Kept b len a O Cell);reflexivity.
Qed.
End Cached.

Theorem scan_placed_reader input ctxt s0 k sys u v lower bs bo out hp r key rv h0 buf owns ix ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys get_body u ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
retained_read_row u hp bo out bs r ->
heap_ptr_at u hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->

w2n h0<=w2n hp ->FLOOKUP(globals u)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->
instance_ready u hp ix ->apart_from(with_builder_buffer owns buf)ix ->
(forall b n,reader_protected owns buf ix b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n bs<=w2n b) ->
apart_from(reader_protected owns buf ix)r ->
sourceBase<=w2n ws ->witness_storage_cache u hp ws item ->apart_from(reader_protected owns buf ix)item ->
(forall b n,cache_cells ws item b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->apart_from(cache_cells ws item)r ->
(forall before cache h,reached get_body u after_storage_mark before ->heap_ptr_at before h ->w2n h<=w2n heap_limit ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->witness_storage_cache before h ws item ->
reached after_storage_mark before cache_body cache ->exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item) ->
has_word u(strlit "addr")key ->evaluate(get_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
placed_index_live ix h0 buf owns v /\owns_kept owns u v.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Low Name Width Ready Sep Bounds Apart
WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
destruct(scan_reader_keeps_cached input ctxt s0 k sys u v lower bs bo out hp r key rv _ ws item D Sys At U Pr Row H Al Hi Floor
Bounds Apart WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut)
as((stop & Ptr & Ast & Span) & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- exists stop,ix;split;[exact Ptr|split;[exact Ast|split;[lia|]]].
split;[rewrite(run_keeps_key _ _(proj1 storage_index_global_closed)(get_body,u)(proj1 Mu)(proj2 storage_index_global_closed)_ _ Run);exact Name|].
split;[exact Width|split;[|exact(conj Sep(conj eq_refl(or_introl eq_refl)))]].
destruct Ready as(L & W & Wide & C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame u v hp stop _ _ _(table_lanes ix)_ C(proj1 Span)W eq_refl Dom Byte).
intros b n cell Seg Cell;exact(Keep b n cell(or_intror Seg)Cell).
- intros b n a O Cell;exact(Keep b n a(or_introl(or_introl O))Cell).
Qed.

(* storage_index_system_live with the reader_protected cache-site premise replaced by its
   provenance: the witness storage cache instance at the idx_start_storage entry is apart from
   the protected regions, the read table and the key buffer, and the instance reaches each
   ws_storage_trie entry unchanged. *)
Theorem scan_placed_index input ctxt s0 k sys en t lower bs bo out hp r addr buf rv h0 owns ix ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys index_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
retained_read_row en hp bo out bs r ->
heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->

has_word en(strlit "addr")addr ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
(forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0 /\w2n bs<=w2n b) ->(forall b len,owns b len ->segment_apart b len buf 64) ->
88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n h0 ->aligned 3 buf ->sourceBase<=w2n h0 ->w2n h0<=w2n hp ->
FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->
instance_ready en hp ix ->apart_from(with_builder_buffer owns buf)ix ->w2n bs<=w2n(table_address ix) ->
apart_from owns r ->apart_from(instance_segments ix)r ->
sourceBase<=w2n ws ->witness_storage_cache en hp ws item ->apart_from(reader_protected owns buf ix)item ->
(forall b n,cache_cells ws item b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->apart_from(cache_cells ws item)r ->
(forall b n,cache_cells ws item b n ->segment_apart b n buf 64) ->
(forall before cache h,reached index_body en after_storage_mark before ->heap_ptr_at before h ->w2n h<=w2n heap_limit ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->witness_storage_cache before h ws item ->
reached after_storage_mark before cache_body cache ->exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
placed_index_live ix h0 buf owns t /\owns_kept owns en t.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Addr Key Apart Owned Away BufLow BufBs BufHigh BufAl Low H0
Name Width Ready Sep IxBs ApOwns ApIx WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(Qz437.declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
assert(Own':forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0)by(intros b len O;specialize(Owned b len O);lia).
assert(Rng:w2n h0<=w2n hp<=w2n heap_limit)by lia.
eapply(scan_cached_index_body start en h0 buf addr hp bs bo out ws r ix item owns lower);try eassumption;
[|split;[exact(scan_index_frame hp bs bo out r en(set_var(strlit "kb")(ValWord buf)en)eq_refl(conj H Row))|split;[|split;[|split;[|split]]]]].
- intros getter mid val GetAt(Hg & Rg)Arg NameG ReadyG WG Get Lower.
apply(scan_placed_reader input ctxt s0 k sys getter mid lower bs bo out hp r addr val h0 buf owns ix ws item D Sys(reached_trans _ _ _ _ _ _ At GetAt)
U Pr Rg Hg Al Hi Floor);
[exact H0|exact NameG|exact Width|exact ReadyG|exact Sep| | |
exact WsLow|exact WG|exact CacheSep|exact CacheBounds|exact CacheApart|
intros before cache h Seen;exact(Entries before cache h(reached_trans _ _ _ _ _ _ GetAt Seen))|
exact Arg|exact Get|exact Lower].
+ intros b n[[O|(-> & ->)]|Seg].
* specialize(Owned b n O);lia.
* lia.
* pose proof ReadyG as(L & _ & Wide & C).
destruct(table_contents_segments getter hp _ _ _ _ C L Wide b n Seg)as(B1 & B2 & B3).
pose proof(ready_segments_above getter hp ix ReadyG b n Seg);lia.
+ intros b n c len[[O|(-> & ->)]|Seg]SegR.
* exact(ApOwns b n c len O SegR).
* pose proof(Apart c len(or_intror SegR))as Ap2;unfold segment_apart in *;lia.
* exact(ApIx b n c len Seg SegR).
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr].
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity].
- exact Name.
- exact(ready_frame en _ hp ix eq_refl Ready).
- exact(witness_cache_frame_eq en _ hp ws item eq_refl WC).
Qed.
End Qz2667.

Module Qz2668.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzdb Qz3 Qz2f5 Qz1 Qz994 Qz52c Qz46 Qz183 Qz17 Qz50 Qz67a Qz1a5a Qz1445 Qz1456 Qzefd Qz5 Qz67b Qz9fd Qz657 Qz5ce Qz1657 Qz6b0 Qzcf7 Qz162 Qz9f7 Qz66e Qz1444 Qz1446 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import alignment.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
(* The block read mark is a fresh-only table. The returned array
   locations follow from insertion, without a deletion journal. *)
Theorem scan_set_growth {F}(s t:state 64 F) hp bs bo out r key value ret:
retained_read_row s hp bo out bs r ->instance_ready s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
resident_read_key hp r key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address q=table_address r /\(q=r \/ w2n hp<=w2n(array_keys(table_arrays_at q))) /\retained_read_row t stop bo out bs q.
Proof.
intros Row Fresh Before Bo Out H Al Limit M Supported T K V Run.
pose proof Row as(Bs & (D & Old) & BL & BH & Lo & Ready & Stride & Outside & Miss & Sep).
destruct(setter_keeps_frontier(w2n hp)s t _ M (ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run Logic.I)as(stop & Ptr & Grow).
destruct(setter_keeps_heap_alignment s t _ M (ex_intro _ hp(conj H Al))Run Logic.I)as(h & P & A).
rewrite Ptr in P;injection P as <-.
pose proof(run_keeps_key (strlit "bs") _ (proj2(proj2 fresh_call_visible)) (function_body guestFn_htab_set,s) (proj1 M) eq_refl _ _ Run)as Name.
assert(Slot:leaf_table_slot t bs 72(table_address r)).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold gas_cell;rewrite <-Old;unfold gas_cell.
apply(reusable_set_segment s t hp r key value ret Ready H Limit M T K V Run bs 80).
- exact BL.
- lia.
- exact BH.
- destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((Header & Nodes & Order) & Keys & Ends & _) & _).
unfold table_outside_segment,segment_apart;repeat split;left;lia.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }

destruct Fresh as(Base & W & Wide & Min & Ak & An & Ao & End & Shape).
set(tab:=table_address r)in *;set(a:=table_arrays_at r)in *;set(size:=table_bytes r)in *;set(stride:=table_stride r)in *.
destruct Shape as[(Lay & Head & Empty)|(pos & next & Ready0 & Range & Twice)].
- destruct(empty_table_set_ready s t tab (n2w 1) size stride (array_keys a)(array_nodes a)(array_order a)(n2w 0)(array_capacity a)(Word value) ret M T V Empty Head ltac:(change(1<=2*array_half a);lia) ltac:(change(0<2*array_half a);lia) Lay Run)as(G & Live).
assert(R:instance_ready t stop r).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact(N.le_trans _ _ _ End(proj1 Grow))|right]]]]].
exists(n2w 1),(n2w 2);split;[eapply singleton_ready_routed;[change(1<=2*array_half a);lia|exact Live]|change(0<2<=2*array_half a /\2=2*1);lia]. }
exists stop,r;refine(conj Ptr(conj A(conj Grow(conj eq_refl(conj(or_introl eq_refl)_))))).
exact(updated_retained_read_row s t hp stop bs bo out r r Row (fresh_instance_is_reusable t stop r R) eq_refl eq_refl (proj1 Grow) Name Slot Bo Out (or_introl eq_refl)).
- set(P:=fun ks ns ord cap=>(ks=array_keys a /\ns=array_nodes a /\ord=array_order a /\cap=array_capacity a) \/ks=hp).
assert(Entry:owned_heap_table s hp tab size stride P).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;split;[left;repeat split;reflexivity|].
exact(conj Ready0(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End))))))). }
destruct(insert_owned_heap_table s t tab hp key (Word value) ret size stride (table_lanes r) P Entry
ltac:(intros;right;reflexivity) H Al Limit Base W eq_refl
ltac:(intros ks ns ord cap p nx Rd [(-> & -> & -> & ->)| ->];[exact Supported|];
destruct Supported as(Foot & Fit & _);exact(conj Foot(conj Fit(query_before_arrays s tab hp ns ord p size stride cap key (proj1(proj1 Rd)) Foot Fit))))
M T K V Run)as(top & Pt & Align & Room & ks & ns & ord & half & p & nx & Origin & Rd & Count & Twice' & Min' & Ak' & An' & Ao' & End').
set(new:=Build_table_arrays ks ns ord half).
assert(R:instance_ready t top(replace_arrays r new)).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min'|split;[exact Ak'|split;[exact An'|split;[exact Ao'|split;[exact End'|right]]]]].
exists p,nx;auto. }
assert(Loc:replace_arrays r new=r \/ w2n hp<=w2n(array_keys(table_arrays_at(replace_arrays r new)))).
{ destruct Origin as[(-> & -> & -> & Cap)| ->];[left|right;reflexivity].
assert(E:half=array_half a)by(change(2*half=2*array_half a)in Cap;lia);subst half;unfold new,a;destruct r as[addr bytes lanes arrays];destruct arrays;reflexivity. }
exists top,(replace_arrays r new);refine(conj Pt(conj Align(conj Room(conj eq_refl(conj Loc _))))).
exact(updated_retained_read_row s t hp top bs bo out r _ Row (fresh_instance_is_reusable t top _ R) eq_refl eq_refl (proj1 Room) Name Slot Bo Out Loc).
Qed.
Theorem scan_mark_growth {F}(s t:state 64 F) hp bs bo out r key ret:
retained_read_row s hp bo out bs r ->instance_ready s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
resident_read_key hp r key ->
has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address q=table_address r /\(q=r \/ w2n hp<=w2n(array_keys(table_arrays_at q))) /\retained_read_row t stop bo out bs q.
Proof.
intros Row Fresh Before Bo Out H Al Limit M Supported Key Run.
destruct(returning_block_mark s t bs (table_address r) ret (proj1 M) (proj1 Row) (proj1(proj2 Row)) Run)
as(en & fin & val & k & Entry & Exit & Name & T & K & V & SetRun).
unfold has_word in Name,Key;rewrite Key in Name;injection Name as <-.
pose proof(retained_read_row_frame s en hp bo out bs r Entry Row)as RowEn.
pose proof(Qz1657.ready_frame s en hp r Entry Fresh)as LinkEn.
change(heap_ptr_at(state_frame s)hp)in H;change(mapped(state_frame s))in M;rewrite <-Entry in H,M.
destruct(scan_set_growth en fin hp bs bo out r key (n2w 1) val RowEn LinkEn Before Bo Out H Al Limit M Supported T K V SetRun)
as(stop & q & Ptr & A & Grow & Address & Place & Retained).
exists stop,q;split;[change(heap_ptr_at(state_frame t)stop);now rewrite Exit|split;[exact A|split;[exact Grow|]]].
split;[exact Address|];split;[exact Place|];exact(retained_read_row_frame fin t stop bo out bs q Exit Retained).
Qed.
End Qz2668.

Module Qz2669.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2668 Qz6b5 Qz13e6 Qz319 Qzdb Qz3 Qz2f5 Qz1 Qz437 Qz436 Qz46 Qz22 Qz1ad Qz99a Qz43d Qz11fa Qz17 Qz1453 Qz2ff Qz60f Qz9e5 Qzb06 Qz13d7 Qz19d Qz63b Qz31f Qz7e Qz50 Qzefa Qz1a5a Qz1445 Qz1456 Qzc77 Qzd78 Qz1a3 Qz1967 Qz1758 Qzdea Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz1d Qz19bc Qz1654 Qz1657 Qz1454 Qz162 Qz9f7 Qzd66 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Local Lemma reached_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.
Theorem scan_witness_row input ctxt s0 k sys en last lower bs bo out hp r rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
retained_read_row en hp bo out bs r ->
heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n(table_address r) ->
storage_cache_sites en (retained_read_regions bs r) ->
evaluate(after_storage_mark,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
exists next,heap_ptr_at last next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
retained_read_row last next bo out bs r.
Proof.
intros D start Sys Here U P Row Hp Al Hi Floor Before Sites Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Row as(Bs & (SlotD & SlotV) & BL & BH & Lo & Ready & Stride & Outside & Miss & Sep).
assert(Old:forall b n a,retained_read_regions bs r b n ->contained_word b n a ->w2n bs<=w2n a ->memory last a=memory en a).
{ intros b n a Region Cell Low;apply(storage_suffix_word input ctxt s0 k sys en last rv bs hp a lower (retained_read_regions bs r) D Sys Here U P Hp Hi Bs Floor Low);[|exact Sites|exact Run|exact Time].
exists b,n;split;[exact Region|split;[exact Cell|]];destruct Region as[(-> & ->)|Seg];[lia|].
destruct Ready as(L & Width & Wide & Content);exact(reusable_table_contents_segments en hp _ _ _ _ Content L Wide b n Seg). }
destruct(returning_marked_heap_floor after_storage_mark en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(New:reusable_instance_ready last next r).
{ pose proof Ready as(B0 & W0 & S0 & C0).
split;[exact B0|split;[exact W0|split;[exact S0|]]].
apply(reusable_contents_frame en last hp next _ _ _(table_lanes r)_ C0(proj1 Span)W0 eq_refl Dom Byte).
intros b n a Seg [Low End];destruct Ready as(L & Width & Wide & Content).
destruct(reusable_table_contents_segments en hp _ _ _ _ Content L Wide b n Seg)as(_ & _ & Fit).
apply(Old b n a (or_intror Seg)(conj Low End)). destruct Content as(_ & _ & _ & _ & _ & pos & nx & live & slots & ((Header & Nodes & Order) & Keys & Ends & _) & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
exists next;split;[exact H|split;[exact Align|split;[exact Span|]]].
split;[rewrite(run_keeps_key _ _ (proj1 Qz9e5.block_pointer_after_init) (after_storage_mark,en) C eq_refl _ _ Run);exact Bs|].
split;[split;[now rewrite Dom|unfold gas_cell in *;rewrite(Old bs 80 _ (or_introl(conj eq_refl eq_refl)));[exact SlotV|unfold contained_word|];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact BL|split;[lia|split;[exact Lo|split;[exact New|auto]]]].
Qed.

Theorem scan_builder_growth input ctxt s0 k sys s t lower bs bo out hp r key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_pre_tx_storage)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
retained_read_row s hp bo out bs r ->instance_ready s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
resident_read_key hp r key ->
(forall before mid q,reached (function_body guestFn_get_pre_tx_storage)s after_storage_mark before ->retained_read_row before mid bo out bs q ->table_address q=table_address r ->storage_cache_sites before (retained_read_regions bs q)) ->
has_word s(strlit "addr")key ->evaluate(function_body guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\retained_read_row t stop bo out bs q.
Proof.
intros D start Sys At U P Row Link Before Bo Out H Al Hi Floor Key Cache A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(storage_lookup_frame_reached_read (function_body guestFn_get_pre_tx_storage) s s t key rv (reached_root _ _) (proj1 Ms) A Run)
as[Frame|(en & fin & before & last & val & Visit & Entry & Addr & Mark & Back & _ & Reach & Read & Exit)].
- exists hp,r;split;[change(heap_ptr_at(state_frame t)hp);now rewrite Frame|split;[exact Al|split;[lia|split;[reflexivity|]]]].
split;[now left|];exact(retained_read_row_frame s t hp bo out bs r Frame Row).
- pose proof(retained_read_row_frame s en hp bo out bs r Entry Row)as RowEn.
pose proof(Qz1657.ready_frame s en hp r Entry Link)as LinkEn.
change(heap_ptr_at(state_frame s)hp)in H;change(mapped(state_frame s))in Ms;rewrite <-Entry in H,Ms.
destruct(scan_mark_growth en fin hp bs bo out r key val RowEn LinkEn Before Bo Out H Al Hi Ms Key Addr Mark)
as(mid & q & Ptr & Am & Span & Address & Loc & Kept).
pose proof(retained_read_row_frame fin before mid bo out bs q Back Kept)as Ready.
change(heap_ptr_at(state_frame fin)mid)in Ptr;rewrite <-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate((function_body guestFn_get_pre_tx_storage),s)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ exact(reached_return_clock _ _ _ _ Reach). }
change(evaluate((function_body guestFn_get_pre_tx_storage),s)=(Some(panSem.Return rv),t))in Run;rewrite Run,Read in C;cbn in C;lia. }
destruct(scan_witness_row input ctxt s0 k sys before last lower bs bo out mid q rv D
Sys Site U P Ready Ptr Am (proj2 Span) Floor ltac:(now rewrite Address) (Cache before mid q Reach Ready Address) Read End)
as(stop & HP & Align & Bound & R).
exists stop,q;split;[change(heap_ptr_at(state_frame t)stop);now rewrite Exit|split;[exact Align|split;[lia|split;[exact Address|]]]].
split;[exact Loc|];exact(retained_read_row_frame last t stop bo out bs q Exit R).
Qed.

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
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import panLang.
Theorem scan_allocation_row {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X bo out r:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial alloc_body s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->has_word s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall b n,X b n ->segment_apart b n buf 64) ->storage_index_live s hp buf X ->
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
retained_read_row s hp bo out bs r ->
evaluate(alloc_body,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\retained_read_row t top bo out bs r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Row Run.
destruct(storage_allocation_runtime initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)
as((top & Pt & AlT & Span & Ix) & Runtime & Words).
destruct(runtime_group_snapshot s bs tx msg fence first hp region Tables H)as(os & fs & ws & B & T & W & Group & _).
assert(Keep:forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H B T W Group a C)as(p & len & R & Cell);exact(Words p len a R Cell). }
destruct Row as(Bs & (D & Old) & BL & BH & Lo & R & Str & Outside & Miss & Sep).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(gas_cell s bs 72=Word(table_address q))in Field.
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Group q J))R);congruence);subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(L:reusable_instance_ready t top r).
{ destruct R as(B0 & W0 & S0 & C0).
split;[exact B0|split;[exact W0|split;[exact S0|]]].
apply(reusable_contents_frame s t hp top _ _ _(table_lanes r)_ C0(proj1 Span)W0 eq_refl Dom Byte).
intros b len a Seg Cell;apply Keep;right;right;right;exists r,b,len;auto. }
exists top;refine(conj Pt(conj AlT(conj Span _))).
pose proof Runtime as(h & oo & ff & ww & Ptr & A & Max & BLt & Tx & Fence & After & Bound & BsT & _).
refine(conj BsT(conj(conj _ _) (conj BL(conj _ (conj Lo(conj L(conj Str(conj Outside(conj Miss Sep))))))))).
- rewrite Dom;exact D.
- unfold gas_cell in Old|-*;rewrite Keep;[exact Old|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- lia.
Qed.
End Qz2669.

Module Qz266a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz2669 Qz2667 Qz6b5 Qz13e6 Qz13e5 Qzd62 Qzdb Qz3 Qz1 Qz437 Qzd68 Qz436 Qz46 Qz22 Qz1a09 Qz18b4 Qz1a0a Qz19b5 Qz264b Qz2658 Qz17 Qz1458 Qz1453 Qz2ff Qz60f Qzd63 Qz13d7 Qz7e Qz9ff Qz50 Qzefa Qz18aa Qz175c Qz1445 Qz145d Qz1a3 Qz1967 Qzf0b Qz5 Qz67b Qz9fd Qz1d Qz2656 Qz2657 Qz1654 Qz1a39 Qz1454 Qz162 Qz9f7 Qzd66 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Theorem scan_row_separation input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first out hp r addr slot rv:
let region:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first region in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (builder_index_body true)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
retained_read_row s hp bo out bs r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
indexed_transaction_address s tx addr ->
has_word s(strlit "addr")addr ->FLOOKUP(globals s)builder_key=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->(forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64) ->
(forall before mid q,reached(builder_index_body true)s after_storage_mark before ->
retained_read_row before mid bo out bs q ->table_address q=table_address r ->storage_cache_sites before (retained_read_regions bs q)) ->
sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->index_message_separation s msg ->has_word s(strlit "key")slot ->
(forall g z v,reached (builder_index_body true)s (builder_read_body true)g ->has_word g(strlit "addr")addr ->Tables g ->index_message_separation g msg ->indexed_transaction_address g tx addr ->evaluate(builder_read_body true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z) ->
(forall pre mid,reached(builder_index_body true)s (index_record_alloc true)pre ->
Tables pre ->heap_ptr_at pre mid ->exists X,(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n mid) /\(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live pre mid buf X /\runtime_tables_owning pre bs tx msg fence first region /\covers_runtime_lookup pre bs tx msg region X) ->
evaluate(builder_index_body true,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\retained_read_row t stop bo out bs q /\(q=r \/row_apart_from_storage_index t q).
Proof.
intros region Tables D start Sys At U Pair Row Before Bo Out H Al Hi Floor KeyS Addr KB Fit Apart Cache HpLow BufLow BufEnd BufAl Low High Ts Sep Slot Getter Fresh Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root;pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun u=>scan_index hp bs bo out r u /\Tables u /\index_message_separation u msg /\indexed_transaction_address u tx addr).
set(Q:=fun u:state 64 HostMemory.HostMemory=>exists h q,heap_ptr_at u h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\retained_read_row u h bo out bs q /\(q=r \/row_apart_from_storage_index u q)).
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
assert(Pre:forall u v,state_frame v=state_frame u ->P u ->P v).
{ intros u v E (Ir & Tu & Su & Xu);exact(conj(scan_index_frame hp bs bo out r u v E Ir)(conj(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Tu)(conj(index_separation_same_frame u v msg E Su)(indexed_transaction_address_frame u v tx addr E Xu)))). }
assert(Post:forall u v,state_frame v=state_frame u ->Q u ->Q v).
{ intros u v E(h & q & Ph & Ah & Span & Eq & Loc & R & Choice);destruct(scan_index_frame h bs bo out q u v E(conj Ph R))as(Hv & Rv);exists h,q;refine(conj Hv(conj Ah(conj Span(conj Eq(conj Loc(conj Rv _))))));destruct Choice as[X|Y];[now left|right;exact(row_apart_storage_frame u v q E Y)]. }
apply(Post (state_frame t) t(eq_sym(Id t))).
refine(storage_index_key_spec s buf addr slot P Q Ms _ _ _ t rv KB Addr Slot (Pre s _ (Id s)(conj(conj H Row)(conj Ts(conj Sep KeyS)))) Run).
- intros p a b Piece Reach K Ev Pa;pose proof(path_mapped _ _ _ _ Ms Reach)as Ma.
destruct(Pre _ a(eq_sym(Id a))Pa)as((Ha & Ra) & Ta & Sa & Xa).
destruct(scan_key_piece a b p buf hp bs bo out r Piece Ma K Fit Ra Ha Apart Ev)as(Loc & Hb & Rb).
destruct(index_key_registered_scan_tables a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Ev)as(Tb & _ & Words).
assert(Buf:region buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(scratch_keeps_indexed_transaction_address a b bs tx msg fence first region buf addr (proj1 Ta) Buf High Xa (proj1(evaluate_invariants _ _ _ _ Ev)) Words)as Xb.
split;[exact Loc|apply(Pre b _ (Id b));exact(conj(conj Hb Rb)(conj Tb(conj(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Sa Ev)Xb)))].
- intros u ((Hu & Ru) & _);exists hp,r;exact(conj Hu(conj Al(conj(conj(N.le_refl _)Hi)(conj eq_refl(conj(or_introl eq_refl)(conj Ru(or_introl eq_refl))))))).
- intros a b v Reach K A Sl Pa Ev.
destruct(storage_builder_after_getter (builder_index_body true)s a b addr slot buf v(proj1 Ms)Reach A Sl K Ev)as(g & mid & pre & z & val & G & Fg & Ag & Kg & Get & Site & Fp & Bp & Ap & Sp & Alloc & Exit & Cl & Lower).
destruct(Pre (state_frame a)g(eq_trans Fg(eq_sym(Id a)))Pa)as((Hg & Rg) & Tg & Sg & Xg).
pose proof(reached_return_time _ _ _ _ Reach)as End;rewrite Run,Ev in End;cbn[snd]in End.
assert(Lg:instance_ready g hp r).
{ destruct Tg as(_ & h0 & pts & recs & zs & os & fs & ac & P0 & _ & Bl & _ & Gr & Strong & _).
assert(h0=hp)by(unfold heap_ptr_at in P0,Hg;rewrite Hg in P0;now injection P0);subst h0.
destruct(row_binding_member g bs _ _ account_index_table Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field0) & _).
assert(J:List.In q os)by(rewrite Eq;apply in_elt).
change(gas_cell g bs 72=Word(table_address q))in Field0.
assert(q=r)by(apply(reusable_address_unique g hp hp q r(proj1(proj1 Gr q(in_or_app _ _ _(or_introl J))))(proj1(proj2(proj2(proj2(proj2(proj2 Rg)))))));pose proof(proj2(proj1(proj2 Rg)));congruence).
subst q;exact(Strong r(in_or_app _ _ _(or_introl J))(or_introl J)). }
pose proof Xg as(outer & Field & Indexed).
pose proof(indexed_transaction_key_resident_at_block_read g bs tx msg fence first hp region outer addr r (proj1 Tg) Hg Field Indexed (proj1(proj2 Rg))(proj1(proj2(proj2(proj2(proj2(proj2 Rg)))))))as Resident.
destruct(scan_builder_growth input ctxt s0 k sys g mid lower bs bo out hp r addr val D Sys(reached_trans _ _ _ _ _ _ At G) U Pair Rg Lg Before Bo Out Hg Al Hi Floor Resident
(fun before h q V=>Cache before h q(reached_trans _ _ _ _ _ _ G V))Ag Get ltac:(lia))
as(h & q & Hm & Am & Span & Eq & Loc & Rm).
pose proof(Getter g mid val G Ag Tg Sg Xg Get ltac:(lia))as Tm.
pose proof(registered_scan_tables_frame mid pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fp Tm)as Tp.
destruct(scan_index_frame h bs bo out q mid pre Fp(conj Hm Rm))as(Hp & Rp).
destruct(Fresh pre h Site Tp Hp)as(X & Bounds & Aside & Live & Tables0 & Cover).
destruct(scan_allocation_row start pre z h buf v bs tx msg fence first region X bo out q M(Qz437.declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)
Hp Am(proj2 Span) ltac:(lia) BufLow ltac:(lia) BufAl Bp Bounds Aside Live Tables0 Cover Rp Alloc)as(top & Pt & AlT & Grow & Rt).
pose proof(allocation_block_row_separation start pre z h buf v bs tx msg fence first region X q M(Qz437.declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site) Hp Am(proj2 Span) ltac:(lia) BufLow ltac:(lia) BufAl Bp Bounds Aside Live Tables0 Cover (proj1(proj2(proj2(proj2(proj2(proj2 Rp))))))(proj2(proj1(proj2 Rp))) Alloc)as NewSep.
apply(Post z (state_frame b)(eq_trans (Id b) Exit));exists top,q;refine(conj Pt(conj AlT(conj _ (conj Eq(conj Loc(conj Rt(or_intror NewSep)))))));lia.
Qed.
End Qz266a.

Module Qz266b.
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
Import Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz63b Qz1456 Qzf80.
Import Qz1458 Qz1459 Qz145a Qz13e6 Qz13e7.
Import Qz145c Qz13e5.
Import Qz145d.
Import Qz2661 Qzf0b Qz1967 Qz1654.
Import Qzd68 Qz18b4 Qz2662 Qz145b Qz2657 Qz2656 Qz175c Qz18aa Qz19b5 Qz1a09 Qz1a0a Qz19b6 Qz19e2 Qz1757 Qzd62 Qzd6b.
Import Qz2658 Qz264b Qz265b Qz15ce.
Import Qz1a39.
Theorem indexed_block_read_row_separation input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first out hp r addr slot rv:
let region:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first region in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (builder_index_body true)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
retained_read_row s hp bo out bs r ->truncate_row s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
indexed_transaction_address s tx addr ->
has_word s(strlit "addr")addr ->FLOOKUP(globals s)builder_key=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->(forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64) ->
(forall before mid q,reached(builder_index_body true)s after_storage_mark before ->
retained_read_row before mid bo out bs q ->table_address q=table_address r ->storage_cache_sites before (retained_read_regions bs q)) ->
sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->index_message_separation s msg ->has_word s(strlit "key")slot ->
(forall g z v,reached (builder_index_body true)s (builder_read_body true)g ->has_word g(strlit "addr")addr ->Tables g ->index_message_separation g msg ->indexed_transaction_address g tx addr ->evaluate(builder_read_body true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z) ->
(forall pre mid,reached(builder_index_body true)s (index_record_alloc true)pre ->
Tables pre ->heap_ptr_at pre mid ->exists X,(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n mid) /\(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live pre mid buf X /\runtime_tables_owning pre bs tx msg fence first region /\covers_runtime_lookup pre bs tx msg region X) ->
evaluate(builder_index_body true,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\truncate_row t stop q /\retained_read_row t stop bo out bs q /\(q=r \/row_apart_from_storage_index t q).
Proof.
intros region Tables D start Sys At U Pair Row Link Before Bo Out H Al Hi Floor KeyS Addr KB Fit Apart Cache HpLow BufLow BufEnd BufAl Low High Ts Sep Slot Getter Fresh Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root;pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun u=>in_index hp bs bo out r u /\Tables u /\index_message_separation u msg /\indexed_transaction_address u tx addr).
set(Q:=fun u:state 64 HostMemory.HostMemory=>exists h q,heap_ptr_at u h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\truncate_row u h q /\retained_read_row u h bo out bs q /\(q=r \/row_apart_from_storage_index u q)).
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
assert(Pre:forall u v,state_frame v=state_frame u ->P u ->P v).
{ intros u v E (Ir & Tu & Su & Xu);exact(conj(in_index_frame hp bs bo out r u v E Ir)(conj(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Tu)(conj(index_separation_same_frame u v msg E Su)(indexed_transaction_address_frame u v tx addr E Xu)))). }
assert(Post:forall u v,state_frame v=state_frame u ->Q u ->Q v).
{ intros u v E(h & q & Ph & Ah & Span & Eq & Loc & L & R & Choice);destruct(in_index_frame h bs bo out q u v E(conj Ph(conj L R)))as(Hv & Lv & Rv);exists h,q;refine(conj Hv(conj Ah(conj Span(conj Eq(conj Loc(conj Lv(conj Rv _)))))));destruct Choice as[X|Y];[now left|right;exact(row_apart_storage_frame u v q E Y)]. }
apply(Post (state_frame t) t(eq_sym(Id t))).
refine(storage_index_key_spec s buf addr slot P Q Ms _ _ _ t rv KB Addr Slot (Pre s _ (Id s)(conj(conj H(conj Link Row))(conj Ts(conj Sep KeyS)))) Run).
- intros p a b Piece Reach K Ev Pa;pose proof(path_mapped _ _ _ _ Ms Reach)as Ma.
destruct(Pre _ a(eq_sym(Id a))Pa)as((Ha & La & Ra) & Ta & Sa & Xa).
destruct(key_piece_read_index a b p buf hp bs bo out r Piece Ma K Fit Ra La Ha Apart Ev)as(Loc & Hb & Lb & Rb).
destruct(index_key_registered_scan_tables a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Ev)as(Tb & _ & Words).
assert(Buf:region buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(scratch_keeps_indexed_transaction_address a b bs tx msg fence first region buf addr (proj1 Ta) Buf High Xa (proj1(evaluate_invariants _ _ _ _ Ev)) Words)as Xb.
split;[exact Loc|apply(Pre b _ (Id b));exact(conj(conj Hb(conj Lb Rb))(conj Tb(conj(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Sa Ev)Xb)))].
- intros u ((Hu & Lu & Ru) & _);exists hp,r;exact(conj Hu(conj Al(conj(conj(N.le_refl _)Hi)(conj eq_refl(conj(or_introl eq_refl)(conj Lu (conj Ru(or_introl eq_refl)))))))).
- intros a b v Reach K A Sl Pa Ev.
destruct(storage_builder_after_getter (builder_index_body true)s a b addr slot buf v(proj1 Ms)Reach A Sl K Ev)as(g & mid & pre & z & val & G & Fg & Ag & Kg & Get & Site & Fp & Bp & Ap & Sp & Alloc & Exit & Cl & Lower).
destruct(Pre (state_frame a)g(eq_trans Fg(eq_sym(Id a)))Pa)as((Hg & Lg & Rg) & Tg & Sg & Xg).
pose proof(reached_return_time _ _ _ _ Reach)as End;rewrite Run,Ev in End;cbn[snd]in End.
pose proof Xg as(outer & Field & Indexed).
pose proof(indexed_transaction_key_resident_at_block_read g bs tx msg fence first hp region outer addr r (proj1 Tg) Hg Field Indexed (proj1(proj2 Rg))(proj1 Lg))as Resident.
destruct(resident_builder_storage_read_growth input ctxt s0 k sys g mid lower bs bo out hp r addr val D Sys(reached_trans _ _ _ _ _ _ At G) U Pair Rg Lg Before Bo Out Hg Al Hi Floor Resident
(fun before h q V=>Cache before h q(reached_trans _ _ _ _ _ _ G V))Ag Get ltac:(lia))
as(h & q & Hm & Am & Span & Eq & Loc & Lm & Rm).
pose proof(Getter g mid val G Ag Tg Sg Xg Get ltac:(lia))as Tm.
pose proof(registered_scan_tables_frame mid pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fp Tm)as Tp.
destruct(in_index_frame h bs bo out q mid pre Fp(conj Hm(conj Lm Rm)))as(Hp & Lp & Rp).
destruct(Fresh pre h Site Tp Hp)as(X & Bounds & Aside & Live & Tables0 & Cover).
destruct(storage_allocation_retains_read_row start pre z h buf v bs tx msg fence first region X bo out q M(Qz437.declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)
Hp Am(proj2 Span) ltac:(lia) BufLow ltac:(lia) BufAl Bp Bounds Aside Live Tables0 Cover Rp Lp Alloc)as(top & Pt & AlT & Grow & Lt & Rt).
pose proof(allocation_block_row_separation start pre z h buf v bs tx msg fence first region X q M(Qz437.declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site) Hp Am(proj2 Span) ltac:(lia) BufLow ltac:(lia) BufAl Bp Bounds Aside Live Tables0 Cover (proj1 Lp)(proj2(proj1(proj2 Rp))) Alloc)as NewSep.
apply(Post z (state_frame b)(eq_trans (Id b) Exit));exists top,q;refine(conj Pt(conj AlT(conj _ (conj Eq(conj Loc(conj Lt (conj Rt(or_intror NewSep))))))));lia.
Qed.
End Qz266b.

Module Qz266c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz14e8 Qz14e7 Qz14be Qz14f3 Qz1a25 Qz50 Qz17 Qz9fd Qz9f7 Qz19fe Qz1429 Qz162 Qz67b Qz14ef Qz66d Qz1431.
Open Scope N_scope.

Theorem register_relocated_catalog_instance {F}(s t:state 64 F)hp top dir parts records zones ix next:
catalog_directory s hp dir parts records zones ->catalog_instance s hp parts records zones ix ->
mapped s ->memaddrs t=memaddrs s ->be t=be s ->heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
instance_ready t top next ->table_address next=table_address ix ->
(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->
exists more,catalog_directory t top dir more records zones /\catalog_instance t top more records zones next.
Proof.
intros D (Ri & Protect) M Dom Byte H Grow Name Keep Rn Addr Rel.
pose proof D as(Ptr & _ & _ & Bounds & _ & Lists).
pose proof(read_mark_relocated_segments s t hp top (instance_segments ix) ix next Ptr H Rn Addr Rel (fun _ _ S=>S))as Pieces.
set(more:=if N.leb(w2n hp+24)(w2n top) then with_builder_region parts hp top else parts).
assert(Shape:more=parts \/(more=with_builder_region parts hp top /\w2n hp+24<=w2n top)).
{ unfold more;destruct(N.leb_spec(w2n hp+24)(w2n top));auto. }
exists more;split;[exact(catalog_directory_piece_frame s t hp top dir parts more records zones D M Dom Byte H Grow Shape Name Keep)|split;[exact Rn|]].
intros b len Seg;destruct(Pieces b len Seg)as[Old|(Min & Wide & Start & End)].
- destruct(Protect b len Old)as((p & width & InP & L & U) & Away);split;[exists p,width;split;[unfold more;destruct(_ <=? _);[now left|exact InP]|auto]|exact Away].
- specialize(Start hp Ptr);specialize(End top H).
assert(B:w2n hp+24<=w2n top)by lia;apply N.leb_le in B.
split;[exists hp,(w2n top-w2n hp);split;[unfold more;rewrite B;right;auto|lia]|].
split;[intros ad A;left;destruct(catalog_records _ _ _ _ _ Lists ad A)as(q & k & J & L & U);pose proof(Bounds q k J);lia|].
intros ad k q width A Z;left;pose proof(catalog_limit _ _ _ _ _ Lists ad k q width A Z);lia.
Qed.
End Qz266c.

Module Qz266d.
Import Base.
Import words.
Import panSem.
Import Qzd6c Qz9fd Qz67b Qz162 Qz39b Qz9fa Qz9f7 Qz525 Qz186.
Open Scope N_scope.

Lemma reusable_relocation_keeps_peers {F}(s:state 64 F)(hp:word 64) top r q (X:word 64->N->Prop):
reusable_instance_ready s top q ->table_address q=table_address r ->
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
(forall b len,X b len ->w2n b+len<=w2n hp) ->apart_from X r ->apart_from X q.
Proof.
intros R Address [->|Low] Below Old;[exact Old|].
destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & ls & free & Lay & _).
destruct Lay as((_ & Nodes & Ord) & Keys & Ends & _).
intros b len c k Own Seg;specialize(Below b len Own).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- rewrite Address;apply(Old b len _ _ Own);left;auto.
- left;lia.
- left;lia.
- left;lia.
Qed.
End Qz266d.

Module Qz266e.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz1445 Qzd6c Qz39b Qzefa Qz266d Qz9f7 Qz162 Qz13e7 Qz1444 Qzdb Qz4b Qz183 Qz9fd Qz67b.
Open Scope N_scope.

Definition builder_storage_peer_facts {F}(s:state 64 F)bs bo buf (extra:word 64->N->Prop) :=
forall hp r ix,heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->instance_ready s hp ix ->
(forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,extra b len ->segment_apart b len buf 64) /\apart_from extra r /\apart_from extra ix.

Lemma returning_storage_peer_facts {F}(t:state 64 F)bs bo buf (X:word 64->N->Prop) (hp top:word 64) r q ix next:
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) ->
(forall b len,X b len ->segment_apart b len buf 64) ->apart_from X r ->apart_from X ix ->
heap_ptr_at t top ->w2n hp<=w2n top ->retained_read_row t top bo bo bs q ->
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address next)) ->instance_ready t top next ->
table_address q=table_address r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
table_address next=table_address ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->
builder_storage_peer_facts t bs bo buf X.
Proof.
intros Bound Buf ReadApart IndexApart Top Rise ReadQ Next ReadyNext QAddr QMove IAddr IMove.
assert(Below:forall b n,X b n ->w2n b+n<=w2n hp)by(intros b n K;exact(proj1(proj2(proj2(Bound b n K))))).
pose proof ReadQ as(_ & Field & _ & _ & _ & Rq & _).
intros h a b Ph Ra Nb Sb Rb.
assert(a=q).
{ destruct Ra as(_ & Fa & _ & _ & _ & A & _).
apply(reusable_address_unique t h top a q A Rq);pose proof(proj2 Fa);pose proof(proj2 Field);congruence. }
subst a.
assert(b=next)by(apply(reusable_address_unique t h top b next(fresh_instance_is_reusable t h b Rb)(fresh_instance_is_reusable t top next ReadyNext));rewrite Next in Nb;now injection Nb);subst b.
unfold heap_ptr_at in Ph,Top;rewrite Top in Ph;injection Ph as <-.
split;[intros b len K;specialize(Bound b len K);lia|split;[exact Buf|split]].
- exact(reusable_relocation_keeps_peers t hp top r q X Rq QAddr QMove Below ReadApart).
- exact(reusable_relocation_keeps_peers t hp top ix next X (fresh_instance_is_reusable t top next ReadyNext) IAddr IMove Below IndexApart).
Qed.




Lemma builder_storage_peer_subset {F}(s:state 64 F)bs bo buf (X Y:word 64->N->Prop):
builder_storage_peer_facts s bs bo buf X ->(forall b len,Y b len ->X b len) ->builder_storage_peer_facts s bs bo buf Y.
Proof.
intros Facts Sub h r ix H Ret Name W Ready;destruct(Facts h r ix H Ret Name W Ready)as(Bd & Buf & R & I).
split;[intros b len P;exact(Bd b len(Sub b len P))|split;[intros b len P;exact(Buf b len(Sub b len P))|split]].
- intros b len p k P Sg;exact(R b len p k(Sub b len P)Sg).
- intros b len p k P Sg;exact(I b len p k(Sub b len P)Sg).
Qed.
End Qz266e.

Module Qz266f.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qz1a39 Qz1a3d Qz1a34 Qz1a33 Qz1a2c Qz1a2d Qz1a20 Qz843 Qzd6c Qzefa Qz1444 Qz9fd Qzdb Qz162 Qz13e7 Qz4b Qz9f7 Qz67b.

(* Across idx_start_storage: the heap only grows, and the live storage index at t keeps the header the entry global named,
   with the entry arrays or arrays above the entry heap, and stays apart from the key buffer. *)
Definition storage_index_moved {F}(en t:state 64 F)(buf:word 64):=
(forall h0 h,heap_ptr_at en h0 ->heap_ptr_at t h ->w2n h0<=w2n h) /\
forall h ix,heap_ptr_at t h ->FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready t h ix ->
exists h0 ref,heap_ptr_at en h0 /\FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ref)) /\instance_ready en h0 ref /\
table_address ix=table_address ref /\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))) /\apart_from(fun b len=>b=buf /\len=64)ix.

(* The table at bs+72 is apart from the live storage index even when it is only reusable-ready. *)
Definition reusable_row72_apart {F}(t:state 64 F)bs:=
forall h st r,heap_ptr_at t h ->FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st)) ->instance_ready t h st ->
reusable_instance_ready t h r ->table_address r=load_table(memory t)bs 72 ->builder_indices_apart r st.

Theorem updated_row72_reusable {F}(s t:state 64 F)bs hp top ix next old q:
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
gas_cell s bs 72=Word(table_address old) ->instance_ready s hp old ->
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address next)) ->instance_ready t top next ->
table_address next=table_address ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->
gas_cell t bs 72=Word(table_address q) ->reusable_instance_ready t top q ->
(q=old \/row_apart_from_storage_index t q) ->scan_index_separation s bs ->
reusable_row72_apart t bs.
Proof.
intros P Nx Rx Read Rold Nt Rnext Loc Move Field Rq Class (Pair & Block).
assert(Identify:forall h st,FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st)) ->instance_ready t h st ->st=next).
{ intros h st N R;apply(reusable_address_unique t h top st next(fresh_instance_is_reusable t h st R)(fresh_instance_is_reusable t top next Rnext));rewrite Nt in N;now injection N. }
intros h st r H N Rs Rr Eq;rewrite(Identify h st N Rs).
change(table_address r=theWord(gas_cell t bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(r=q)by(exact(reusable_address_unique t h top r q Rr Rq Eq));subst r.
destruct Class as[->|Apart];[|rewrite <-(Identify h st N Rs);exact(Apart h st H N Rs)].
apply builder_indices_apart_sym;apply(builder_indices_apart_relocate s t hp top ix old next Rold Rnext Loc Move).
apply builder_indices_apart_sym;apply(Block hp ix old P Nx Rx Rold);change(table_address old=theWord(gas_cell s bs 72));now rewrite Read.
Qed.
End Qz266f.

Module Qz2670.
Import Qz2667 Qz266a Qz19fb Qz19fe.
Import Qz2650 Qz264e.
Import Qz1a3f.
Import Qz265a Qz2658.
Import Qz265c Qz1a5a Qz264b Qz15ce.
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
Import Qz19b8 Qz265e.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz1aa0 Qz1454 Qz13d8 Qz13d7 Qzaea Qz891 Qz31c Qzc77 Qz1d Qz9b3 Qz436 Qz5f2 Qzcab Qz31f Qz316.
Import Qz437 Qz22 Qz9e3 Qz60f Qz43d Qz319.
Import Qz1f2f Qz1f30 Qz15ce Qz9ff.
Import Qz1458 Qz13e5 Qz2646 Qz19bd Qz1654 Qz19bb.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz2647 Qz19f8 Qz19e5 Qz19b6 Qz19e2 Qz19d1 Qz1654 Qzc31 Qz1655 Qzd5f Qzf80 Qz1454 Qz1445 Qz1453 Qz1669 Qz164a Qz164e Qz164f Qz15f7 Qze1d.
Import Qz19fe.
Import Qz1a11 Qz1a3b Qz1a3c Qz2663 Qz2664 Qz165e Qz437.

Import Qz266b Qz1a3d Qz1a3e Qz1a34 Qz2f5.
Local Example storage_keeps_account_index_binding:
forallb(Qz2f5.entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\keeps_key(builder_index_name false)after_builder_name index_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz266c Qz192a Qz1a2b Qz1a27 Qz1a38 Qz1a25.
Import Qz266e Qz266f.
Theorem indexed_storage_workspace_return input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r readout (wanted:word 64->Prop):
let kept:=storage_index_private_reads en hp dir registry R ks ns ord half parts records zones in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys index_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->has_word en(strlit "addr")addr ->has_word en(strlit "key")slot ->
Tables en ->index_message_separation en msg ->
(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n /\contained_word b n a) ->
indexed_transaction_address en tx addr ->
(forall u hp,reached index_body en after_storage_mark u ->Tables u ->heap_ptr_at u hp ->
exists nib X,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) /\
storage_cache_sites u X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) ->
(forall u hp,reached index_body en (index_record_alloc true)u ->Tables u ->heap_ptr_at u hp ->
exists X,(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live u hp buf X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) ->
xgroup_inv X origin en hp registry R packet ->private_storage_apart registry R records zones ->
catalog_directory en hp dir parts records zones ->sourceBase<=w2n dir ->
accounts_at en hp dir(prot_regions registry R X)(acc_vals registry)ks ns ord half ->
retained_read_row en hp bo readout bs r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n readout+48<=w2n hp ->
heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
(forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64) ->
(forall before mid q,reached index_body en after_storage_mark before ->retained_read_row before mid bo readout bs q ->
table_address q=table_address r ->storage_cache_sites before(retained_read_regions bs q)) ->
(forall b len,kept b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) ->(forall b len,kept b len ->segment_apart b len buf 64) ->
88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->sourceBase<=w2n hp ->
FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->
instance_ready en hp ix ->apart_from(with_builder_buffer kept buf)ix ->w2n bs<=w2n(table_address ix) ->
apart_from kept r ->apart_from(instance_segments ix)r ->
sourceBase<=w2n ws ->witness_storage_cache en hp ws item ->apart_from(reader_protected kept buf ix)item ->
(forall b n,cache_cells ws item b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->apart_from(cache_cells ws item)r ->
(forall b n,cache_cells ws item b n ->segment_apart b n buf 64) ->
(forall before cache h,reached index_body en after_storage_mark before ->heap_ptr_at before h ->w2n h<=w2n heap_limit ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->witness_storage_cache before h ws item ->
reached after_storage_mark before cache_body cache ->exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item) ->

account_scan_workspace en bs tx buf arr msg owns X ->
forall peers:word 64->N->Prop,
(forall b len,storage_scan_peer en bs tx msg b len ->peers b len) ->
(forall b len,peers b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) ->
(forall b len,peers b len ->segment_apart b len buf 64) ->
apart_from(with_builder_buffer peers buf)ix ->apart_from peers r ->apart_from(reader_protected peers buf ix)item ->
scan_index_separation en bs ->instance_ready en hp r ->catalog_instance en hp parts records zones ix ->(forall b len,instance_segments ix b len ->X b len) ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(account_scan_workspace t bs tx buf arr msg owns(read_mark_regions en t X) /\
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (indexed_storage_scan_ownership (read_mark_regions en t X) t dir packet) /\named_storage_index_covered t(read_mark_regions en t X) /\ scan_index_separation t bs /\storage_index_header_floor t bs) /\index_message_separation t msg /\(index_scan_observations en t tx wanted /\transaction_outer_words en t tx /\owns_kept peers en t /\builder_storage_peer_facts t bs bo buf peers /\storage_index_moved en t buf /\reusable_row72_apart t bs).
Proof.
intros kept owns Tables D start Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Group Private Dir Db AT Row Before Bo Out H Pal Hi Floor Apart CacheRows Sizes Diff BufLow BufBs BufEnd BufAl HpLow Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Work peers Includes Bounds Buffer IxPeer RowPeer CachePeer Sep0 ReadyRow CI CoverIx Run Cut.
destruct(covered_initialized_index_from_transaction_address input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret wanted D Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Run Cut)as((Ts & Stable) & Obs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Men.
destruct(scan_placed_index input ctxt s0 k sys en t lower bs bo readout hp r addr buf ret hp kept ix ws item D Sys At U Pair Row H Pal Hi Floor A KB Apart Sizes Diff BufLow BufBs BufEnd BufAl HpLow(N.le_refl _) Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Cut)as((top2 & next & Ptr2 & Al2 & Grow2 & Name2 & Width2 & Ready2 & Apart2 & Addr2 & Origin2) & Keep2).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts")).
{ destruct Ts as(_ & h & ps & rs & zs & os & fs & idx & P & Dt & _);rewrite (proj1(proj2 Dt)),(proj1(proj2 Dir));reflexivity. }
pose proof(register_storage_after_physical_growth X (read_mark_regions en t X) origin en t hp registry R packet dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet(w2n stop-w2n packet)msg fence first owns Group Private Dir Db Men AT (ex_intro _ top2(conj Ptr2(conj Al2 Grow2))) Keep2 Dom Byte Names Ts (fun h Ht=>read_mark_regions_extend en t hp h X H Ht))as Reg.
destruct(register_relocated_catalog_instance en t hp top2 dir parts records zones ix next Dir CI Men Dom Byte Ptr2 (proj1 Grow2) Names (fun b len Dp a C=>Keep2 b len a(or_intror Dp)C) Ready2 Addr2 Origin2)as(more & EndDir & CN).
assert(NextReg:=register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (read_mark_regions en t X) top2 more records zones next Reg EndDir Name2 Width2 CN).
assert(NextCover:named_storage_index_covered t(read_mark_regions en t X)).
{ intros h other PH Ng Rg;assert(other=next)by(apply(reusable_address_unique t h top2 other next(fresh_instance_is_reusable t h other Rg)(fresh_instance_is_reusable t top2 next Ready2));rewrite Name2 in Ng;now injection Ng).
subst other;exact(read_mark_relocated_segments en t hp top2 X ix next H Ptr2 Ready2 Addr2 Origin2 CoverIx). }
pose proof(proj2(scan_placed_index input ctxt s0 k sys en t lower bs bo readout hp r addr buf ret hp peers ix ws item D Sys At U Pair Row H Pal Hi Floor A KB Apart Bounds Buffer BufLow BufBs BufEnd BufAl HpLow(N.le_refl _) Id Width Ready IxPeer IxBs RowPeer Both WsLow WC CachePeer CacheBounds CacheApart CacheBuf Entries Run Cut))as AllPeerWords.
assert(PeerWords:owns_kept(storage_peer_region en bs tx msg) en t)by(intros b len a Part W;exact(AllPeerWords b len a (Includes b len(or_introl Part)) W)).
assert(OuterWords:transaction_outer_words en t tx).
{ destruct(proj1 Init)as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & _);exact(storage_scan_peer_keeps_outer en t bs tx msg fence Tx (fun b len a Part W=>AllPeerWords b len a(Includes b len Part) W)). }
assert(Getter:forall g z v,reached index_body en (builder_read_body true)g ->has_word g(strlit "addr")addr ->Tables g ->index_message_separation g msg ->indexed_transaction_address g tx addr ->evaluate(builder_read_body true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg (outer & SlotField & Indexed) Get Time.
exact(proj1(proj1(covered_initialized_storage_getter input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G) U Pair Low Tg Sg Arg SlotField Indexed Owned (fun u h Site=>Cache u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en (index_record_alloc true)pre ->Tables pre ->heap_ptr_at pre h ->exists Z,(forall b n,Z b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n h) /\(forall b n,Z b n ->segment_apart b n buf 64) /\storage_index_live pre h buf Z /\runtime_tables_owning pre bs tx msg fence first owns /\covers_runtime_lookup pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Fresh pre h Site Tb Ph)as(Z & B & Diff0 & Live & C & Rest);exists Z;exact(conj B(conj Diff0(conj Live(conj(proj1 Tb) C)))). }
destruct(scan_row_separation input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first readout hp r addr slot ret D Sys At U Pair Row Before Bo Out H Pal Hi Floor Source A KB ltac:(pose proof(w2n_lt hp);lia) Apart CacheRows HpLow BufLow BufEnd BufAl BsHi BufHi Init Sep K Getter FreshRow Run Cut)
as(h & q & P & _ & _ & Eq & Loc & Ret & Choice).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))as ReadyQ.
assert(TopEq:h=top2)by(unfold heap_ptr_at in P,Ptr2;rewrite Ptr2 in P;now injection P);subst h.
destruct storage_keeps_account_index_binding as(Closed & AtKey).
assert(Orig:=storage_peer_account_origin en t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Init (run_keeps_key _ _ Closed (_,en)(proj1 Men) AtKey _ _ Run) PeerWords).
pose proof(updated_storage_index_separation en t bs hp top2 ix next r q H Id Ready (proj2(proj1(proj2 Row))) ReadyRow Name2 Ready2 Addr2 Origin2 (proj2(proj1(proj2 Ret)))ReadyQ Choice Orig Sep0)as SepT.
assert(Bound:storage_index_header_floor t bs).
{ intros h' other P' N' R';assert(other=next)by(apply(reusable_address_unique t h' top2 other next(fresh_instance_is_reusable t h' other R')(fresh_instance_is_reusable t top2 next Ready2));rewrite Name2 in N';now injection N').
subst other;rewrite Addr2;exact IxBs. }
assert(NextPeers:builder_storage_peer_facts t bs bo buf peers).
{ intros h a other Ph Ra N S G.
assert(h=top2)by(unfold heap_ptr_at in Ph,Ptr2;rewrite Ptr2 in Ph;now injection Ph);subst h.
assert(a=q).
{ apply(reusable_address_unique t top2 top2 a q (proj1(proj2(proj2(proj2(proj2(proj2 Ra)))))) ReadyQ).
pose proof(proj2(proj1(proj2 Ra)));pose proof(proj2(proj1(proj2 Ret)));congruence. }
subst a;exact((returning_storage_peer_facts t bs bo buf peers hp top2 r q ix next Bounds Buffer RowPeer (fun b len p w C Sg=>IxPeer b len p w(or_introl C) Sg) Ptr2 (proj1 Grow2) Ra Name2 Ready2 Eq Loc Addr2 Origin2) top2 q other Ptr2 Ra N S G). }
assert(Moved:storage_index_moved en t buf).
{ split.
{ intros h0 h P0 P';unfold heap_ptr_at in P0,P',H,Ptr2;rewrite H in P0;rewrite Ptr2 in P';injection P0 as <-;injection P' as <-;exact(proj1 Grow2). }
intros h other P' N' R';assert(other=next)by(apply(reusable_address_unique t h top2 other next(fresh_instance_is_reusable t h other R')(fresh_instance_is_reusable t top2 next Ready2));rewrite Name2 in N';now injection N').
subst other;exists hp,ix;refine(conj H(conj Id(conj Ready(conj Addr2(conj Origin2 _))))).
intros b len p w Bf Sg;exact(Apart2 b len p w(or_intror Bf)Sg). }
pose proof(updated_row72_reusable en t bs hp top2 ix next r q H Id Ready (proj2(proj1(proj2 Row))) ReadyRow Name2 Ready2 Addr2 Origin2 (proj2(proj1(proj2 Ret)))ReadyQ Choice Sep0)as Row72.
refine(conj(conj _ (conj NextReg(conj NextCover(conj SepT Bound))))(conj Stable (conj Obs (conj OuterWords(conj AllPeerWords (conj NextPeers(conj Moved Row72))))))).
apply(storage_workspace_from_peer_words en t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp r readout ret Men Run Init
(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg) Work PeerWords H Row);exists top2,q;auto.
Qed.
End Qz2670.

Module Qz2671.
Import Qzd54 Qz680 Qz39b.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz1aa0 Qz1454 Qz13d8 Qz13d7 Qzaea Qz891 Qz31c Qzc77 Qz1d Qz9b3 Qz436 Qz5f2 Qzcab Qz31f Qz316.
Import Qz437 Qz22 Qz9e3 Qz60f Qz43d Qz319.
Import Qz1f2f Qz1f30 Qz15ce Qz9ff.
Import Qz1458 Qz13e5 Qz2646 Qz19bd Qz1654 Qz19bb.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz2647 Qz19f8 Qz19e5 Qz19d1 Qz1654 Qzc31 Qz1655 Qzd5f Qzf80 Qz1454 Qz1445 Qz1453 Qz1669 Qz165e Qz164a Qz164e Qz164f Qz15f7 Qze1d.
Import Qz1a08 Qz19f9 Qz19fa Qz2648 Qz14e9.
Import Qz1a11 Qz1a0b Qz19b6 Qz19e2.
Import Qz1a27 Qz1a25 Qz14f3.
Theorem indexed_storage_workspace_layout {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X en dir packet) ->
account_scan_workspace en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
exists origin registry R ks ns ord half parts records zones hp row st,
let kept:=storage_index_private_reads en hp dir registry R ks ns ord half parts records zones in
FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address st)) /\table_bytes st=60 /\catalog_instance en hp parts records zones st /\
heap_ptr_at en hp /\xgroup_inv X origin en hp registry R packet /\private_storage_apart registry R records zones /\
catalog_directory en hp dir parts records zones /\sourceBase<=w2n dir /\accounts_at en hp dir(prot_regions registry R X)(acc_vals registry)ks ns ord half /\
leaf_table_slot en bs 72(table_address row) /\instance_ready en hp row /\table_bytes row=20 /\table_stride row=24 /\
catalog_address_floor dir records zones(w2n bs) /\catalog_protected_region parts records zones buf 64 /\
apart_from kept row /\retained_read_row en hp bo bo bs row /\w2n bs+80<=w2n(table_address row) /\
forall b len,kept b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b /\segment_apart b len buf 64.
Proof.
intros (Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & st & Named & SizeSt & ProtectedSt) & IX)
(_ & Xbuf & Prefix & Index & _) Bound End BsLow BoLow BoFit.
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro en hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member en bs _ _ account_index_table B Member)as(xs & row & ys & Eq & Slot & W & Str).
assert(Old:List.In row old)by(rewrite Eq;apply in_elt).
assert(InR:List.In row(old++fresh))by(apply in_or_app;auto).
pose proof(Strong row InR(or_introl Old))as RR.
assert(Lo:catalog_address_floor dir records zones(w2n bs)).
{ destruct Floor as(D & Rec & Z);split;[lia|split;[intros ad A;specialize(Rec ad A);lia|intros ad k b size A J;specialize(Z ad k b size A J);lia]]. }
assert(Buf:catalog_protected_region parts records zones buf 64)by(exact(proj1(proj2(proj2(proj2 Regions))))).
exists origin,registry,R,ks,ns,ord,half,parts,records,zones,hp,row,st;cbn zeta;split;[exact Named|split;[exact SizeSt|split;[exact ProtectedSt|]]].
refine(conj H(conj Group(conj Private(conj Dir(conj Addr(conj AT(conj Slot(conj RR(conj W(conj Str(conj Lo(conj Buf _)))))))))))).
split.
- intros b len p size Kept Piece.
exact(storage_private_reads_apart X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir
(Index hp row H RR(or_introl(proj2 Slot))p size Piece)(Sep row InR p size Piece)b len Kept).
- set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Owned:regular bo 72)by(unfold regular,plus_tx_record,withdrawal_block_regions,journal_output_regions,request_output_regions;auto 12).
assert(Pref:regular(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(proj2(proj1 G row InR))as Apart.
assert(Outside:table_outside_segment bo 72 (table_address row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))(array_order(table_arrays_at row))(array_capacity(table_arrays_at row))(table_stride row)).
{ repeat split;apply(Apart bo 72 _ _ Owned);unfold instance_segments,array_segments,table_segment;auto 8. }
pose proof Runtime as(h & os & fs & ws & HP & A & Max & BL & TL & MF & Fst & Limit0 & Bs & _).
unfold heap_ptr_at in HP,H;rewrite H in HP;injection HP as <-.
split.
+ unfold retained_read_row;refine(conj Bs(conj Slot(conj BsLow(conj _ (conj _ (conj(fresh_instance_is_reusable en hp row RR)(conj Str(conj Outside(conj _ _)))))))));try lia.
* intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
* intros b len a Piece Cell E;subst a;pose proof(Apart bo 72 b len Owned Piece);unfold contained_word in Cell;rewrite frame_slot_offset in Cell by lia;unfold segment_apart in *;lia.
+ split.
* pose proof(Apart (n2w 88)(w2n bs+80-88)(table_address row)88 Pref(or_introl(conj eq_refl eq_refl)))as Past;unfold segment_apart in Past;change(w2n(n2w 88:word 64))with 88 in Past;pose proof(proj1 RR)as RowLow;change sourceBase with 2701131776 in RowLow;lia.
* intros b len Kept;destruct(storage_private_reads_bounds X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Kept)as(L & Size & Last).
refine(conj L(conj Size(conj Last(conj _ _)))).
-- exact(storage_private_reads_floor X origin en hp dir registry R ks ns ord half parts records zones packet (w2n bs)(w2n arr+128-88) Group AT Dir Lo Prefix ltac:(lia) b len Kept).
-- exact(storage_private_reads_apart X origin en hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xbuf Buf b len Kept).
Qed.
End Qz2671.

Module Qz2672.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qz4b Qz1444 Qz1654 Qz67b Qz6b0 Qz50 Qz13e7 Qzd6c Qz162 Qzefa Qzd78 Qzc30 Qz889 Qz6b5 Qz9fd Qzdb Qz183 Qz1441 Qzdea Qz18b6 Qz1a2c Qz843 Qz266f Qz1a40.

(* The cells idx_start_storage keeps for the protected rows: the block record below its bs+72 slot,
   the transaction record, and the segments of every row but the one at bs+72. *)
Definition start_kept (bs tx:word 64)(rows:list table_instance)(b:word 64)(len:N):Prop:=
(b=bs /\len=72) \/(b=tx /\len=72) \/exists q,List.In q rows /\instance_segments q b len.

Lemma block_row_offsets:forall spec,List.In spec block_rows ->record_offset spec+8<=72.
Proof. intros spec I;cbn[block_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.

Lemma rows_kept_ready {F}(s t:state 64 F)hu h bs tx rows:
memaddrs t=memaddrs s ->be t=be s ->w2n hu<=w2n h ->owns_kept(start_kept bs tx rows)s t ->
(forall r,List.In r rows ->reusable_instance_ready s hu r) ->forall r,List.In r rows ->reusable_instance_ready t h r.
Proof.
intros D Be Le Keep Rd r In;destruct(Rd r In)as(L & W & Wide & Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(reusable_contents_frame s t hu h _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In S))))C).
Qed.

(* P1: idx_start_storage keeps S1-S3, given the kept cells, the moved index and the bs+72 row
   separation at its return. *)
Theorem storage_index_protected_start {F}(s t:state 64 F)bs tx buf arr hu os0 r72 fs:
memaddrs t=memaddrs s ->be t=be s ->heap_ptr_at s hu ->
List.Forall2(represents_block_row s bs)block_rows os0 ->represents_block_row s bs account_index_table r72 ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r((os0++[r72])++fs) ->reusable_instance_ready s hu r) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hu ->
owns_kept(start_kept bs tx(os0++fs))s t ->
storage_index_moved s t buf ->reusable_row72_apart t bs ->
storage_index_protected s bs tx buf arr ->storage_index_protected t bs tx buf arr.
Proof.
intros D Be Hu Bl0 B72 Tr Rd BsBuf BufTx TxHu Keep(Grow & Moved)Row72 P h' old' fresh' ix H' B' T' R' G' I'.
destruct(Moved h' ix H' G' I')as(h0 & ref & H0 & G0 & I0 & Addr & Rel & Buf).
unfold heap_ptr_at in H0,Hu;rewrite Hu in H0;injection H0 as <-.
assert(Bl:List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])(os0++[r72]))
by(apply List.Forall2_app;[exact Bl0|constructor;[exact B72|constructor]]).
destruct(P hu(os0++[r72])fs ref Hu Bl Tr Rd G0 I0)as(S1 & S2 & S3).
pose proof(Grow hu h' Hu H')as Le.
assert(Lift:forall b len,w2n b+len<=w2n hu ->(forall c k,instance_segments ref c k ->segment_apart b len c k) ->
forall c k,instance_segments ix c k ->segment_apart b len c k).
{ intros b len E A c k S;destruct(relocated_index_segment t hu h' ref ix c k I' Addr Rel S)as[O|Hi];[exact(A c k O)|left;lia]. }
assert(Kept:forall r,List.In r(os0++fs) ->reusable_instance_ready t h' r).
{ apply(rows_kept_ready s t hu h' bs tx(os0++fs)D Be Le Keep).
intros r In;apply Rd;apply List.in_app_iff in In;apply List.in_app_iff;destruct In as[In|In];[left;apply List.in_app_iff;now left|now right]. }
assert(KeepRec:forall base,(base=bs \/base=tx) ->forall a,contained_word base 72 a ->memory t a=memory s a).
{ intros base [->| ->] a C;[exact(Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)|exact(Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)]. }
pose proof(w2n_lt buf);pose proof(w2n_lt hu).
assert(Bt:List.Forall2(represents_block_row t bs)block_rows os0)
by(exact(represents_list_kept s t bs block_rows os0 72 D ltac:(lia) block_row_offsets(KeepRec bs(or_introl eq_refl))Bl0)).
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fs)
by(exact(represents_list_kept s t tx tx_rows fs 72 D ltac:(lia) tx_offsets(KeepRec tx(or_intror eq_refl))Tr)).
destruct(List.Forall2_app_inv_l _ _ B')as(o1 & o2 & B1 & B2 & ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(reusable_rows_unique t h' h' bs block_rows o1 os0 B1 Bt);[intros r I;apply R';apply List.in_app_iff;left;apply List.in_app_iff;now left|].
intros r I;apply Kept;apply List.in_app_iff;now left. }
assert(E2:fresh'=fs).
{ apply(reusable_rows_unique t h' h' tx tx_rows fresh' fs T' Tt);[intros r I;apply R';apply List.in_app_iff;now right|].
intros r I;apply Kept;apply List.in_app_iff;now right. }
subst o1 fresh'.
split;[rewrite Addr;exact S1|split;[|exact Buf]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p & In & PS)]].
- apply(Lift(n2w 88)(w2n bs+80-88) ltac:(change(w2n(n2w 88:word 64))with 88;lia) (fun c k=>S2 _ _ c k(or_introl(conj eq_refl eq_refl))) c k Sg).
- apply(Lift tx 72 ltac:(lia) (fun c k=>S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl)))) c k Sg).
- apply List.in_app_iff in In;destruct In as[In|In];[apply List.in_app_iff in In;destruct In as[In|[->|[]]]|].
+ assert(Ip:List.In p((os0++[r72])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;now left).
destruct(Rd p Ip)as(L & W & Wide & Live).
destruct(reusable_table_contents_segments s hu _ _ _ _ Live L Wide b len PS)as(_ & _ & End).
apply(Lift b len End(fun c k=>S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))) c k Sg).
+ assert(At:table_address p=load_table(memory t)bs 72).
{ destruct Br as((_ & Slot) & _);assert(O:record_offset account_index_table=72)by(vm_compute;reflexivity).
rewrite O in Slot;change(table_address p=theWord(gas_cell t bs 72));rewrite Slot;reflexivity. }
assert(Ip:List.In p((os0++[p])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;right;now left).
exact(Row72 h' ix p H' G' I'(R' p Ip)At b len c k PS Sg).
+ assert(Ip:List.In p((os0++[r72])++fs))by(apply List.in_app_iff;now right).
destruct(Rd p Ip)as(L & W & Wide & Live).
destruct(reusable_table_contents_segments s hu _ _ _ _ Live L Wide b len PS)as(_ & _ & End).
apply(Lift b len End(fun c k=>S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))) c k Sg).
Qed.

Import Qzf0b Qz1445.
Lemma in_skip_row(os0 fs:list table_instance)r72 q:List.In q(os0++fs) ->List.In q((os0++[r72])++fs).
Proof. intros I;apply List.in_app_iff in I;apply List.in_app_iff;destruct I as[I|I];[left;apply List.in_app_iff;now left|now right]. Qed.

(* The with_peers geometry for start_kept at the call: the rows other than bs+72, the block record
   below its bs+72 slot and the transaction record sit in [bs,hp), apart from the key buffer, the
   read row and the live storage index (S2 at the entry). *)
Theorem start_kept_geometry {F}(s:state 64 F)bs tx buf arr msg fence first owns bo:
runtime_tables_owning s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->owns buf 64 ->owns tx 72 ->
88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
storage_index_protected s bs tx buf arr ->
exists hu os0 r72 fs,heap_ptr_at s hu /\List.Forall2(represents_block_row s bs)block_rows os0 /\represents_block_row s bs account_index_table r72 /\
List.Forall2(represents_block_row s tx)tx_rows fs /\(forall r,List.In r((os0++[r72])++fs) ->reusable_instance_ready s hu r) /\w2n tx+72<=w2n hu /\
(forall hp r ix,heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->instance_ready s hp ix ->
(forall b len,start_kept bs tx(os0++fs)b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,start_kept bs tx(os0++fs)b len ->segment_apart b len buf 64) /\apart_from(start_kept bs tx(os0++fs))r /\apart_from(start_kept bs tx(os0++fs))ix).
Proof.
intros(hu & os & fs & ws & Hu & _ & _ & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tr & _ & Gr & Uniq & _) Pre Bf Tx Low BsBuf BufTx P.
destruct(List.Forall2_app_inv_l _ _ Bl)as(os0 & o2 & B0 & B2 & ->).
inversion B2 as[|spec r72 sl ol B72 Bnil];subst.
inversion Bnil;subst.
assert(InAll:forall r,List.In r((os0++[r72])++fs) ->List.In r(((os0++[r72])++fs)++ws))by(intros r I;apply List.in_app_iff;now left).
assert(Rd:forall r,List.In r((os0++[r72])++fs) ->reusable_instance_ready s hu r)by(intros r I;exact(proj1(proj1 Gr r(InAll r I)))).
assert(Ap:forall r,List.In r((os0++[r72])++fs) ->apart_from owns r)by(intros r I;exact(proj2(proj1 Gr r(InAll r I)))).
assert(I72:List.In r72((os0++[r72])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;right;now left).
assert(Distinct:forall q,List.In q(os0++fs) ->table_address r72<>table_address q).
{ intros q I E.
rewrite !List.map_app,<-!List.app_assoc in Uniq;cbn[List.app List.map]in Uniq.
apply(List.NoDup_remove_2 _ _ _ Uniq).
apply List.in_app_iff in I;rewrite E;destruct I as[I|I];apply List.in_app_iff;[left;now apply List.in_map|right;apply List.in_app_iff;left;now apply List.in_map]. }
assert(Above:forall q b len,List.In q((os0++[r72])++fs) ->instance_segments q b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hu /\88<=w2n b /\24<=len).
{ intros q b len I S;destruct(Rd q I)as(L & W & Wide & Live).
destruct(reusable_table_contents_segments s hu _ _ _ _ Live L Wide b len S)as(B1 & B3 & B4).
pose proof(Ap q I _ _ b len Pre S)as A;unfold segment_apart in A;change(w2n(n2w 88:word 64))with 88 in A;lia. }
assert(O:record_offset account_index_table=72)by(vm_compute;reflexivity).
assert(TxHu:w2n tx+72<=w2n hu)by lia.
exists hu,os0,r72,fs;refine(conj Hu(conj B0(conj B72(conj Tr(conj Rd(conj TxHu _)))))).
intros hp r ix H Ret Name Size Ready.
unfold heap_ptr_at in H,Hu;rewrite Hu in H;injection H as <-.
assert(r=r72).
{ destruct Ret as(_ & (_ & Slot) & _ & _ & _ & RdR & _).
destruct B72 as((_ & G72) & _);rewrite O in G72.
apply(reusable_address_unique s hu hu r r72 RdR(Rd r72 I72));rewrite Slot in G72;now injection G72. }
subst r.
destruct(P hu(os0++[r72])fs ix Hu Bl Tr Rd Name Ready)as(S1 & S2 & S3).
split;[|split;[|split]].
- intros b len [(-> & ->)|[(-> & ->)|(q & I & S)]];[lia|lia|].
destruct(Above q b len(in_skip_row os0 fs r72 q I)S);lia.
- intros b len [(-> & ->)|[(-> & ->)|(q & I & S)]];unfold segment_apart;[lia|lia|].
pose proof(Ap q(in_skip_row os0 fs r72 q I)buf 64 b len Bf S)as A;unfold segment_apart in A;lia.
- intros b len c k K Sc;pose proof(Above r72 c k I72 Sc)as(Cb & _).
destruct K as[(-> & ->)|[(-> & ->)|(q & I & S)]].
+ unfold segment_apart;lia.
+ exact(Ap r72 I72 tx 72 c k Tx Sc).
+ exact(proj2 Gr r72 q(InAll r72 I72)(InAll q(in_skip_row os0 fs r72 q I))(Distinct q I)b len c k S Sc).
- intros b len c k K Sc;destruct K as[(-> & ->)|[(-> & ->)|(q & I & S)]].
+ pose proof(S2(n2w 88)(w2n bs+80-88)c k(or_introl(conj eq_refl eq_refl))Sc)as A;unfold segment_apart in A|-*;change(w2n(n2w 88:word 64))with 88 in A;lia.
+ exact(S2 tx 72 c k(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
+ exact(S2 b len c k(or_intror(or_intror(ex_intro _ q(conj(in_skip_row os0 fs r72 q I)S))))Sc).
Qed.
End Qz2672.

Module Qz2673.
Import Qz2644.
Import Qz2650 Qz264e.
Import Qz1a3f.
Import Qz265a Qz2658.
Import Qz265c Qz1a5a Qz264b Qz15ce.
Import Qz265d.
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
Import Qz19b8 Qz265e.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz99a Qz19b7 Qz1667 Qzc6c Qzb06 Qz2f5.
Import Qz1654 Qz1967 Qz13e6 Qz13e2 Qz1d.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd68 Qzd6b Qz1967 ProtectedGlobal Qz2ff Qz46 Qz19b8 Qz19b9 Qz175c Qz19bb Qz18b4 Qz19bc Qz1757 Qz14e8.
Import panLang.
Import Qz1aa0 Qz1454 Qz13d8 Qz13d7 Qzaea Qz891 Qz31c Qzc77 Qz1d Qz9b3 Qz436 Qz5f2 Qzcab Qz31f Qz316.
Import Qz437 Qz22 Qz9e3 Qz60f Qz43d Qz319.
Import Qz1f2f Qz1f30 Qz15ce Qz9ff.
Import Qz1458 Qz13e5 Qz2646 Qz19bd Qz1654 Qz19bb.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz2647 Qz19f8 Qz19e5 Qz19b6 Qz19e2 Qz19d1 Qz1654 Qz1655 Qzd5f Qzf80 Qz1454 Qz1445 Qz1453 Qz1669 Qz165e Qz164a Qz164e Qz164f Qz15f7 Qze1d.
Import Qz1a08 Qz19f9 Qz2648 Qz14e9.
Import Qz1a11 Qz2649 Qz19fa Qz19ef.
Import Qz265f Qz2660 Qz12f9 Qz1eeb Qzc31.
Import Qz264f Qz1a3c Qz2665 Qz19fe.
Import Qz2670 Qz1a38 Qz2671 Qz1a27 Qz1a34 Qz1a22 Qz1a25 Qz843.
Import Qz266e Qz266f.
Import Qz2672 Qz1822 Qz9ec.
(* Cache arrays can move above bs on a trie miss. Only the cells used
   by the current scan and its caller need to be disjoint from them. *)
Definition scan_extra {F}(en:state 64 F)bs tx arr (X:word 64->N->Prop) b len:Prop:=
X b len \/ (b=block_key_address bs /\len=receipt_region_size (block_key_address bs) arr) \/
exists h os r72 fs,heap_ptr_at en h /\
List.Forall2(represents_block_row en bs)block_rows os /\represents_block_row en bs account_index_table r72 /\
List.Forall2(represents_block_row en tx)tx_rows fs /\
(forall r,List.In r((os++[r72])++fs) ->reusable_instance_ready en h r) /\
start_kept bs tx(os++fs)b len.

Import Qz211a.
(* X is an overapproximation, which may contain every new allocation
   including a relocated witness cache. Only the iterator and the
   actual named storage index require disjointness here. *)
Definition scan_live_regions {F}(en:state 64 F)sources b len:Prop:=
storage_iterator_segments sources b len \/
exists h ix,heap_ptr_at en h /\FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ix)) /\
instance_ready en h ix /\instance_segments ix b len.

Definition scan_cache_separated {F}(en:state 64 F)hp bs tx arr buf msg dir packet X scope r item:Prop:=
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) \/
(apart_from(instance_segments item)r /\apart_from(fun b len=>b=buf /\len=64)item /\
apart_from(storage_scan_peer en bs tx msg)item /\
(forall b len,w2n bs<=w2n b ->scan_extra en bs tx arr scope b len ->
forall p width,instance_segments item p width ->segment_apart b len p width) /\
cache_directory_packet en hp bs buf dir packet X r item).

Definition scoped_storage_sites {F}(start en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop)(X scope:word 64->N->Prop):Prop:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
forall hp r ix,heap_ptr_at en hp ->retained_read_row en hp bo bo bs r ->
FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->instance_ready en hp ix ->
exists addr slot ws item,has_word en(strlit "addr")addr /\has_word en(strlit "key")slot /\
(forall u hp,reached index_body en after_storage_mark u ->Tables u ->heap_ptr_at u hp ->
exists nib X,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) /\
storage_cache_sites u X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) /\
(forall u hp,reached index_body en (index_record_alloc true)u ->Tables u ->heap_ptr_at u hp ->
exists X,(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live u hp buf X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) /\
(forall before mid q,reached index_body en after_storage_mark before ->retained_read_row before mid bo bo bs q ->
table_address q=table_address r ->storage_cache_sites before(retained_read_regions bs q)) /\
sourceBase<=w2n ws /\
witness_storage_cache en hp ws item /\
(w2n ws+40<=w2n bs /\scan_cache_separated en hp bs tx arr buf msg dir packet X scope r item) /\apart_from(instance_segments ix)item /\
witness_cache_after_workspaces start ws /\
let peers:=storage_scan_peer en bs tx msg in
apart_from(with_builder_buffer peers buf)ix.
Theorem indexed_workspace_with_scope input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret (wanted:word 64->Prop) X(extra scope:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys index_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X en dir packet) ->
account_scan_workspace en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
sourceBase<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
index_message_separation en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n /\contained_word b n a) ->
(forall h,heap_ptr_at en h ->w2n bo+72<=w2n h) ->
(forall hp st,heap_ptr_at en hp ->FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address st)) ->instance_ready en hp st ->w2n bs<=w2n(table_address st)) ->scan_index_separation en bs ->
(forall h st,heap_ptr_at en h ->FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address st)) ->instance_ready en h st ->forall b len,instance_segments st b len ->X b len) ->
(forall addr,has_word en(strlit "addr")addr ->indexed_transaction_address en tx addr) ->
(forall hp r ix,heap_ptr_at en hp ->retained_read_row en hp bo bo bs r ->
FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->instance_ready en hp ix ->
(forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,extra b len ->segment_apart b len buf 64) /\apart_from extra r /\apart_from extra ix) ->
(forall b len,extra b len ->scan_extra en bs tx arr scope b len) ->
scoped_storage_sites start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(account_scan_workspace t bs tx buf arr msg owns(read_mark_regions en t X) /\
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership (read_mark_regions en t X) t dir packet) /\named_storage_index_covered t(read_mark_regions en t X) /\scan_index_separation t bs /\storage_index_header_floor t bs) /\index_message_separation t msg /\(index_scan_observations en t tx wanted /\transaction_outer_words en t tx /\owns_kept extra en t /\builder_storage_peer_facts t bs bo buf extra /\storage_index_moved en t buf /\reusable_row72_apart t bs /\owns_kept(storage_scan_peer en bs tx msg)en t).
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room HeaderFloor Separation Covers ArgKey Geometry ScopeX Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(indexed_storage_workspace_layout en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin & registry & R & ks & ns & ord & half & parts & records & zones & hp & r & ix & Name & Size & (Live & CProt) & H & Group & Priv & Dir & Db & AT & Bind & Ready & W & Str & Bound & Buffer & Apart & Ret & RowLow & PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr & slot & ws & item & A & S & Suffix & Alloc & CacheSites & WsLow & WC & (HeadEnd & CacheSeg) & Peer & InitialCache & PI).
pose proof(ArgKey addr A)as Key.
pose proof(HeaderFloor hp ix H Name Live)as IxLow.
assert(ReadRowAddr:table_address r=load_table(memory en)bs 72)by(change(table_address r=theWord(gas_cell en bs 72));now rewrite(proj2 Bind)).
pose proof(apart_instances r ix (proj2 Separation hp ix r H Name Live Ready ReadRowAddr))as RowsApart.
assert(SepBuf:forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64).
{ intros b0 size [(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _).
assert(ht=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(row_binding_member en bs _ _ account_index_table Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & _).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(gas_cell en bs 72=Word(table_address q))in Field.
assert(q=r)by(apply(reusable_address_unique en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J) buf 64 b0 size Scratch Seg)as Apart0;unfold segment_apart in *;lia. }
pose proof WC as(_ & _ & _ & WsBefore & Base & Wide & Stride & Contents).
assert(Bounds:forall b n,instance_segments item b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(exact(table_contents_segments _ _ _ _ _ _ Contents Base Stride)).
pose proof(Bounds (table_address item)88(or_introl(conj eq_refl eq_refl)))as HB.
assert(CacheBounds:forall b n,cache_cells ws item b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b len [(-> & ->)|C];[unfold sourceBase in WsLow;lia|exact(Bounds b len C)]. }
pose proof(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(storage_scan_peer_geometry en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp r Ts BsLow Order BsBuf BufTx H Ret)as Geo.
assert(PB:forall b len,storage_scan_peer en bs tx msg b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b)by(intros b len C;exact(proj1(Geo b len C))).
assert(PA:forall b len,storage_scan_peer en bs tx msg b len ->segment_apart b len buf 64)by(intros b len C;exact(proj1(proj2(Geo b len C)))).
assert(PR:apart_from(storage_scan_peer en bs tx msg)r)by(intros b len p width C Seg;exact(proj2(proj2(Geo b len C))p width Seg)).
pose proof(registered_read_row_above_block en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns hp r Ts Ret)as Above.
assert(CacheRead:apart_from(cache_cells ws item)r).
{ intros b len p size Cell Piece;specialize(Above p size Piece);destruct Cell as[(-> & ->)|C];unfold segment_apart;[lia|destruct CacheSeg as[L|[R0 _]];[specialize(L b len C);lia|exact(R0 b len p size C Piece)]]. }
assert(CacheBuf:forall b n,cache_cells ws item b n ->segment_apart b n buf 64).
{ intros b len [(-> & ->)|C];unfold segment_apart;[lia|destruct CacheSeg as[L|[_ [B0 _]]];[specialize(L b len C);lia|pose proof(B0 buf 64 b len(conj eq_refl eq_refl)C);unfold segment_apart in *;lia]]. }
pose proof(proj1 Ts)as(ht & os & fs & ws0 & Ptr & Pal & Lim & BL & TL & MF & Fst & Limit & _).
assert(ht=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
destruct(Geometry hp r ix H Ret Name Size Live)as(EB & EA & ER & EI).
set(combined:=fun b len=>storage_scan_peer en bs tx msg b len \/extra b len).
assert(CB:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b)by(intros b len [C|C];[exact(PB b len C)|exact(EB b len C)]).
assert(CA:forall b len,combined b len ->segment_apart b len buf 64)by(intros b len [C|C];[exact(PA b len C)|exact(EA b len C)]).
assert(CR:apart_from combined r)by(intros b len p w [C|C] Sg;[exact(PR b len p w C Sg)|exact(ER b len p w C Sg)]).
assert(CI:apart_from(with_builder_buffer combined buf)ix).
{ intros b len p w [[C|C]|Buf] Sg;[exact(PI b len p w(or_introl C) Sg)|exact(EI b len p w C Sg)|exact(PI b len p w(or_intror Buf) Sg)]. }
enough(Post:(account_scan_workspace t bs tx buf arr msg owns(read_mark_regions en t X) /\
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership (read_mark_regions en t X) t dir packet) /\named_storage_index_covered t(read_mark_regions en t X) /\scan_index_separation t bs /\storage_index_header_floor t bs) /\index_message_separation t msg /\index_scan_observations en t tx wanted /\transaction_outer_words en t tx /\owns_kept combined en t /\builder_storage_peer_facts t bs bo buf combined /\storage_index_moved en t buf /\reusable_row72_apart t bs).
{ destruct Post as(Wfinal & SepFinal & ObsFinal & OuterFinal & KeepFinal & FactsFinal & MovedFinal & ApartFinal);exact(conj Wfinal(conj SepFinal(conj ObsFinal(conj OuterFinal(conj (fun b len a E C=>KeepFinal b len a(or_intror E) C) (conj(builder_storage_peer_subset t bs bo buf combined extra FactsFinal(fun _ _ E=>or_intror E))(conj MovedFinal(conj ApartFinal(fun b len a E C=>KeepFinal b len a(or_introl E) C))))))))). }
assert(Select:private_scan_frame en hp bs buf dir packet X r ix item).
{ destruct CacheSeg as[L|(_ & _ & _ & _ & Choose)];[|exact(Choose ix Name Live)].
exists origin,registry,R,ks,ns,ord,half,parts,records,zones.
refine(conj Group(conj Priv(conj Dir(conj Db(conj AT(conj CProt(conj Apart(conj _ PrivateBounds)))))))).
intros b len p w C Seg;pose proof(PrivateBounds b len C);specialize(L p w Seg);unfold segment_apart;lia. }
clear Group Priv Dir Db AT CProt Apart PrivateBounds Bound Buffer origin registry R ks ns ord half parts records zones.
destruct Select as(origin & registry & R & ks & ns & ord & half & parts & records & zones & Group & Priv & Dir & Db & AT & CProt & Apart & CacheFrame & PrivateBounds).
refine(indexed_storage_workspace_return input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r bo wanted D Sys At U Pair Low BsBuf BufTx Al KB A S Ts Sep Away Owned Key Suffix Alloc Group Priv Dir Db AT Ret RowLow Room ltac:(lia) H Pal Lim Front SepBuf CacheSites _ _ ltac:(lia) ltac:(lia) ltac:(lia) Al ltac:(lia) Name Size Live _ IxLow Apart RowsApart WsLow WC _ CacheBounds CacheRead CacheBuf _ Work combined (fun _ _ C=>or_introl C) CB CA CI CR _ Separation Ready (conj Live CProt)(Covers hp ix H Name Live) Run Cut).
- intros b len C;destruct(PrivateBounds b len C)as(L & K & E & Before0 & _);auto.
- intros b len C;exact(proj2(proj2(proj2(proj2(PrivateBounds b len C))))).
- intros b len p width [C|(-> & ->)] SegI;pose proof(Covers hp ix H Name Live p width SegI)as Own.
+ exact(storage_private_reads_apart X origin en hp dir registry R ks ns ord half parts records zones packet p width Group AT Dir Own(CProt p width SegI)b len C).
+ exact(PI buf 64 p width (or_intror(conj eq_refl eq_refl)) SegI).
- intros b len p width [[C|(-> & ->)]|I] Which.
+ exact(CacheFrame b len p width C Which).
+ destruct CacheSeg as[L|(_ & Ap & _)];[specialize(L p width Which);unfold segment_apart;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+ exact(Peer b len p width I Which).
- intros before cache h Path Ptr0 Limit0 Time Ready0 Cache.
exact(storage_cache_entries input ctxt s0 k sys before cache h lower ws item D Sys (reached_trans _ _ _ _ _ _ At Path) U Pair InitialCache Ptr0 Limit0 Ready0 Time Cache).
- intros b len p width [[C|(-> & ->)]|I] Which.
+ pose proof(CB b len C)as(_ & _ & _ & BL0);destruct CacheSeg as[L|(_ & _ & Peers & More & _)];[specialize(L p width Which);unfold segment_apart;lia|destruct C as[C|C];[exact(Peers b len p width C Which)|exact(More b len BL0(ScopeX b len C)p width Which)]].
+ destruct CacheSeg as[L|(_ & Ap & _)];[specialize(L p width Which);unfold segment_apart;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+ exact(Peer b len p width I Which).
Qed.
End Qz2673.

Module Qz2674.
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
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1cc4 Qz1f39 Qz6b5 Qz13e7 Qzd62 Qzdb Qz2673 Qzefa Qz1822 Qz1553 Qz1445 Qz1642 Qz67b Qz9fd Qz9ec Qz2645 Qz2650 Qz6b0.
Open Scope N_scope.

(* Project just the live rows of the registered cache layout. The
   iterator sources and the storage index are separate from that group. *)
Theorem scan_cache_peers {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf msg fence first ws item kb sources r ix:
cache_prefix en ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
cache_locations pl bs msg item ->
retained_read_row en hp bo bo bs r ->
FLOOKUP(globals en)(builder_index_name false)=Some(ValWord(table_address ix)) ->
w2n bs<=w2n(table_address ix) ->
(forall p k,instance_segments item p k ->w2n msg+176<=w2n p ->
forall b len,instance_segments ix b len ->segment_apart b len p k) ->
w2n bs<=w2n buf ->w2n buf+64<=w2n tx ->
w2n bs<=w2n(block_key_address bs) ->w2n(block_key_address bs)<=w2n arr+128 ->w2n arr+128<=w2n msg ->
apart_from(scan_live_regions en sources)item ->
apart_from(instance_segments item)r /\apart_from(fun b len=>b=buf /\len=64)item /\
apart_from(storage_scan_peer en bs tx msg)item /\
apart_from(scan_extra en bs tx arr(scan_live_regions en sources))item.
Proof.
intros(_ & _ & _ & h & os & fs & warm & (_ & _ & _ & Bt & Tf & Fm & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _) & Cache)
Loc (_ & (_ & Field) & _ & _ & _ & R & _) Name IxLo IxHi BufLo BufHi KeyLo KeyHi ArrHi Live.
assert(Band:forall b len,w2n bs<=w2n b ->w2n b+len<=w2n msg+176 ->
forall p k,instance_segments item p k ->segment_apart b len p k).
{ intros b len L U p k Seg;specialize(Loc p k Seg);unfold segment_apart;lia. }
assert(Rows:forall q,List.In q((os++fs)++warm) ->apart_from(instance_segments q)item).
{ intros q I;apply apart_instances;intros b len p k S;apply(Cache q I b len p k(or_intror S)). }
split.
{ destruct(bound_row_nth _ _ _ 6%nat account_index_table Bl eq_refl)as(q & J & ((_ & Slot) & _)).
change(gas_cell en bs 72=Word(table_address q))in Slot.
assert(I:List.In q((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact J).
assert(q=r)by(apply(reusable_address_unique en h hp q r(proj1(proj1 Gr q I))R);congruence).
subst q;exact(apart_instances _ _ (Rows r I)). }
split;[intros b len p k (-> & ->);apply Band;lia|split].
- intros b len p k [Peer|(h0 & q & Ready & Slot & Seg)] Piece.
+ destruct(storage_peer_region_cases en bs tx msg os fs warm ix b len Bl Tr Wa Name Peer)
as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & -> & -> & _)]]]];try solve[apply Band;[lia|lia|exact Piece]].
* destruct(Loc p k Piece)as[(_ & L)|High];[right;lia|exact(IxHi p k Piece High _ _ (or_introl(conj eq_refl eq_refl)))].
* apply(Rows q I _ _ p k);[left;auto|exact Piece].
+ destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & At & ((_ & Tx) & _)).
change(gas_cell en tx 32=Word(table_address src))in Tx.
assert(I:List.In src((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(reusable_address_unique en h0 h q src Ready(proj1(proj1 Gr src I)));congruence);subst q.
exact(Rows src I _ _ _ _ Seg Piece).
- intros b len p k [Scope|[(-> & ->)|(h0 & old & r72 & fresh & Ptr & B & B72 & T & Rd & Keep)]] Piece.
+ exact(Live _ _ _ _ Scope Piece).
+ apply Band;[lia|unfold receipt_region_size;lia|exact Piece].
+ assert(E:old++[r72]=os).
{ refine(reusable_bound_rows_agree en h0 h bs (block_rows++[account_index_table]) (old++[r72]) os _ Bl _ _).
- apply List.Forall2_app;[exact B|constructor;[exact B72|constructor]].
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
assert(G:fresh=fs).
{ apply(reusable_bound_rows_agree en h0 h tx _ _ _ T Tr).
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
destruct Keep as[(-> & ->)|[(-> & ->)|(q & I & Seg)]];try solve[apply Band;[lia|lia|exact Piece]].
refine(Rows q _ b len p k Seg Piece).
rewrite <-E,<-G;repeat rewrite in_app_iff in *;tauto.
Qed.
End Qz2674.

Module Qz2675.
Import Qz67b.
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
Import lemmas.
Import Parameters.
Import alignment.
Import Qzd6b Qz1cc4 Qz2674 Qz2644 Qz1f39 Qz13e7 Qzd62 Qzd68 Qz2673 Qzdfe Qz19b6 Qz1445 Qz9fd Qz9ec Qz1a11 Qz162 Qz9f7 Qzc31.
Open Scope N_scope.

(* An initial cache is below the block record. After a relocation
   use the live rows and the directory chosen for this scan. *)
Definition scan_cache_at {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources ws item:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
witness_storage_cache en bs ws item \/
((exists kb,cache_prefix en ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first) /\
cache_locations pl bs msg item /\apart_from(scan_live_regions en sources)item /\
(forall h ix,heap_ptr_at en h ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready en h ix ->forall p k,instance_segments item p k ->w2n msg+176<=w2n p ->
forall b len,instance_segments ix b len ->segment_apart b len p k) /\
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(cache_registered en bs dir packet X item)).

Theorem scan_cache_at_entry {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources ws item r:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
account_scan_workspace en bs tx buf arr msg owns X ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
88<=w2n bs ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
heap_ptr_at en hp ->retained_read_row en hp bo bo bs r ->
scan_cache_at en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->
witness_storage_cache en hp ws item /\scan_cache_separated en hp bs tx arr buf msg dir packet X (scan_live_regions en sources) r item.
Proof.
intros owns Work (Lo & Hi) End Bs Floor Buf Tx H Ret [Early|((kb & Prefix) & Loc & Live & Index & Reg)].
- destruct Early as(Name & Slot & W & Space & L & Width & Wide & Contents).
split.
+ pose proof(proj1(proj2(proj2(proj2 Ret))))as Limit.
refine(conj Name(conj Slot(conj W(conj Space(conj L(conj Width(conj Wide _))))))).
destruct Contents as(Min & Ak & An & Ao & E & Rest);refine(conj Min(conj Ak(conj An(conj Ao(conj _ Rest)))));lia.
+ left;intros b len I;pose proof(table_contents_segments en bs _ _ _ _ Contents L Wide b len I);lia.
- pose proof(proj1 Prefix)as(h & Ph & _ & _ & _ & Cache).
assert(h=hp)by(unfold heap_ptr_at in H,Ph;rewrite H in Ph;now injection Ph);subst h.
pose proof Reg as((h & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _) & top & ps & rs & zs & os & fs & ix & Ptr & _ & _ & _ & _ & _ & _ & Name & _ & Low & Ready & _).
destruct(scan_cache_peers en hp bs pl rows n bo arr tx log buf msg fence first ws item kb sources r ix Prefix Loc Ret Name ltac:(lia)(Index top ix Ptr Name Ready)ltac:(lia) Tx ltac:(lia) ltac:(lia) ltac:(lia) Live)
as(Read & Scratch & Peers & More).
split;[exact Cache|right].
exact(conj Read(conj Scratch(conj Peers(conj (fun b len (_:w2n bs<=w2n b) C p w=>More b len p w C)
(cache_private_frame en hp bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X r item Reg Work ltac:(lia) Floor Bs H Ret))))).
Qed.
End Qz2675.

Module Qz2676.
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
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz14be Qzd6b Qz6b5 Qz13e7 Qzd62 Qz14e9 Qz14f3 Qz3 Qz14e7 Qzd68 Qz46 Qzc30 Qzd63 Qzefa Qz19b8 Qz19b6 Qz1967 Qzdea Qzd6c Qz67b Qz9fd Qz1657 Qz1599 Qz162 Qz9f7 Qz889 Qz1444.
Open Scope N_scope.

Import panLang.
Definition scan_read_regions {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix b len:Prop:=
(b=bs /\len=80) \/ (b=tx /\len=72) \/ (b=msg /\len=176) \/
(b=pl /\len=64) \/ (b=bo /\len=72) \/
directory_read_piece s hp dir parts records zones b len \/instance_segments ix b len \/
exists os fs ws q,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os /\
List.Forall2(represents_block_row s tx)tx_rows fs /\List.Forall2(represents_block_row s msg)message_access_rows ws /\
reusable_instance_group s hp owns((os++fs)++ws) /\List.In q((os++fs)++ws) /\instance_segments q b len.

Lemma scan_read_lookup {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix:
heap_ptr_at s hp ->
covers_runtime_lookup s bs tx msg owns (scan_read_regions s hp bs tx msg pl bo owns dir parts records zones ix).
Proof.
intros Hp h os fs ws H B T W G a [C|[C|[C|(q & b & n & I & S & C)]]].
- exists bs,80;split;[left;auto|exact C].
- exists tx,72;split;[right;left;auto|exact C].
- exists msg,176;split;[right;right;left;auto|exact C].
- assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H);subst h.
exists b,n;split;[do 7 right;exists os,fs,ws,q;auto 8|exact C].
Qed.

Lemma scan_read_early {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix:
w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->
forall a,system_early_catalog_cells pl bo a ->
exists b n,scan_read_regions s hp bs tx msg pl bo owns dir parts records zones ix b n /\contained_word b n a.
Proof.
intros P B a [<-|[<-|[<-|[<-|[]]]]].
all:first [exists pl,64;split;[do 3 right;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]
|exists bo,72;split;[do 4 right;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]].
Qed.

Lemma scan_read_bounds {F}(s:state 64 F)hp bs tx msg pl bo (arr:word 64) buf (owns:word 64->N->Prop) dir parts records zones ix floor:
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n msg ->w2n msg+176<=w2n hp ->
owns(n2w 88)(w2n bs+80-88) ->owns buf 64 ->
catalog_directory s hp dir parts records zones ->catalog_address_floor dir records zones floor ->w2n bs<=floor ->
catalog_protected_region parts records zones buf 64 ->
instance_ready s hp ix ->w2n arr+128<=w2n(table_address ix) ->apart_from(fun b n=>b=buf /\n=64)ix ->
forall b len,scan_read_regions s hp bs tx msg pl bo owns dir parts records zones ix b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n pl<=w2n b /\segment_apart b len buf 64.
Proof.
intros L P B O A K T M Prefix Buffer Dir Floor BF (Cov & Rows & Lists) R Low Ap b len C.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(os & fs & ws & q & _ & _ & _ & G & J & S)]]]]]]].
1-5:unfold segment_apart;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(directory_piece_bounds s hp dir parts records zones Dir b len D).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len D).
pose proof(catalog_pieces_apart s hp dir parts records zones buf 64 Cat Cov Rows Lists b len D);unfold segment_apart in *;lia.
- pose proof(ready_segments_above s hp ix R b len I).
destruct R as(Base & _ & Wide & Live).
pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide b len I).
pose proof(Ap buf 64 b len(conj eq_refl eq_refl)I);unfold segment_apart in *;lia.
- destruct(proj1 G q J)as((Base & _ & Wide & Live) & Away).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len S).
pose proof(Away _ _ _ _ Prefix S)as Before.
pose proof(Away _ _ _ _ Buffer S).
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Before;lia.
Qed.

(* Register the footprint once for the exact directory carried by the
   scan. The caller supplies only the operation-specific property P. *)
Definition scan_region_property {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64)
(P:(word 64->N->Prop)->Prop):=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->P(scan_read_regions s hp bs tx msg pl bo owns dir parts records zones ix)).

Lemma scan_region_frame {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) P:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s hp ->
scan_region_property s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P ->
exists X,P X /\
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n pl<=w2n b /\segment_apart b len buf 64) /\
covers_runtime_lookup s bs tx msg owns X /\
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,system_early_catalog_cells pl bo a ->exists b n,X b n /\contained_word b n a).
Proof.
intros owns L A B O K T F0 Hp
(Runtime & h & parts & records & zones & old & fresh & ix & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat & PropX) & Last).
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H);subst h.
pose proof Runtime as(th & os & fs & ws & Ptr & _ & _ & _ & TL & MF & Fst & Limit & _).
assert(th=hp)by(unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;now injection Ptr);subst th.
pose(X:=scan_read_regions s hp bs tx msg pl bo owns dir parts records zones ix).
exists X;split;[exact(PropX ix Name Ready)|split].
- assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Buffer:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
exact(scan_read_bounds s hp bs tx msg pl bo arr buf owns dir parts records zones ix floor L A B O K T ltac:(lia) ltac:(lia)
Prefix Buffer Dir Floor F0 (proj1(proj2(proj2(proj2 Regions)))) Ready Start Scratch).
- split;[exact(scan_read_lookup s hp bs tx msg pl bo owns dir parts records zones ix Hp)|split].
+ split;[exact Runtime|exists hp,parts,records,zones,old,fresh,ix].
do 17(split;[assumption|]);split;[split;[exact Heat|intros b len C;do 5 right;left;exact C]|exact Last].
+ split.
* intros q N R b len Seg.
rewrite Name in N;injection N as E.
assert(ix=q)by(exact(reusable_address_unique s hp hp ix q(fresh_instance_is_reusable s hp ix Ready)(fresh_instance_is_reusable s hp q R)E)).
subst q;do 6 right;left;exact Seg.
* exact(scan_read_early s hp bs tx msg pl bo owns dir parts records zones ix ltac:(pose proof(w2n_lt bs);lia) ltac:(pose proof(w2n_lt arr);lia)).
Qed.
End Qz2676.

Module Qz2677.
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
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz1cc4 Qz2676 Qz1f39 Qz13e7 Qzd62 Qz14e9 Qz14f3 Qz14e7 Qzd68 Qzefa Qz19b6 Qz1553 Qz67b Qz9fd Qz1657 Qz162 Qz1444 Qzc31.
Open Scope N_scope.

Import panLang.

(* Only relocated arrays can reach the builder's directory and account
   index. The block, transaction and warm rows are the bound cache peers. *)
Definition marked_cache_packet {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) ws item:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
(exists kb,cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf)msg fence first) /\
cache_locations pl bs msg item /\
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>forall p k,instance_segments item p k ->w2n msg+176<=w2n p ->
catalog_protected_region ps rs zs p k /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b len,instance_segments ix b len ->segment_apart b len p k).

Theorem marked_cache_cover {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
marked_cache_packet s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->
exists h,heap_ptr_at s h /\witness_storage_cache s h ws item /\
scan_region_property s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>apart_from Y item).
Proof.
intros PL BS BO A T Lo
((kb & (h & Ptr & _ & _ & _ & Ready) & _ & _ & top & os & fs & ws0 &
(_ & _ & _ & Bt & Tf & Fm & _ & _ & _ & _ & B & Tr & W & Group & _) & Peers) &
Loc & Runtime & hp & parts & records & zones & old & fresh & index &
H & Dir & Bl & Tx & G & Strong & Sep & Name & Width & Start & Live & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Far) & Last).
exists h;split;[exact Ptr|split;[exact Ready|]].
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R b len p k C Seg.
pose proof(Loc p k Seg)as Place.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr & J & S)]]]]]]].
1-5:unfold segment_apart;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
destruct Place as[Low|High].
+ pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len D);right;lia.
+ destruct(proj1(Far p k Seg High))as(Cov & Rec & Lists).
pose proof(catalog_pieces_apart s hp dir parts records zones p k Cat Cov Rec Lists b len D);unfold segment_apart in *;lia.
- destruct Place as[Low|High];[|exact(proj2(Far p k Seg High)ix N R b len I)].
rewrite Name in N;injection N as E.
assert(index=ix)by(exact(reusable_address_unique s hp hp index ix(fresh_instance_is_reusable s hp index Live)(fresh_instance_is_reusable s hp ix R)E)).
subst ix;pose proof(ready_segments_above s hp index R b len I);right;lia.
- assert(oo=os)by(apply(reusable_bound_rows_agree s hp top bs _ _ _ B0 B);
intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(reusable_bound_rows_agree s hp top tx _ _ _ T0 Tr);
intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws0)by(apply(reusable_bound_rows_agree s hp top msg _ _ _ W0 W);
intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(Peers q J p k b len(or_intror Seg)S);unfold segment_apart in *;lia.
Qed.

Import Qz175c Qz9f7 Qzdea.
Theorem initial_marked_cache_cover {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
88<=w2n pl ->w2n pl+64<=w2n ws ->witness_storage_cache s bs ws item ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) ->
exists h,heap_ptr_at s h /\witness_storage_cache s h ws item /\
scan_region_property s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>apart_from Y item).
Proof.
intros PL BS BO A T Lo L Early (Name & Slot & W & Space & Low & Width & Wide & Contents)
(Runtime & hp & parts & records & zones & old & fresh & index &
H & Dir & Bl & Tx & G & Strong & Sep & Named & Size & Start & Live & Apart & Scratch & Safe & Floor & Bound & Regions &
Heat & Last).
pose proof Runtime as(top & _ & _ & _ & Ptr & _ & _ & Bt & Tf & Fm & M & End & _).
assert(top=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
exists hp;split;[exact H|split].
{ refine(conj Name(conj Slot(conj W(conj Space(conj Low(conj Width(conj Wide _))))))).
destruct Contents as(Min & Ak & An & Ao & E & Rest);refine(conj Min(conj Ak(conj An(conj Ao(conj _ Rest)))));lia. }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R b len p k C Seg.
pose proof(table_contents_segments s bs _ _ _ _ Contents Low Wide p k Seg).
pose proof(ready_segments_above s bs item (conj Low(conj Width(conj Wide Contents)))p k Seg).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr & J & S)]]]]]]].
1-5:unfold segment_apart;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len D);right;lia.
- rewrite Named in N;injection N as E.
assert(index=ix)by(exact(reusable_address_unique s hp hp index ix(fresh_instance_is_reusable s hp index Live)(fresh_instance_is_reusable s hp ix R)E)).
subst ix;pose proof(ready_segments_above s hp index R b len I);right;lia.
- pose proof(proj2(proj1 Gr q J)(n2w 88)(w2n bs+80-88)b len
ltac:(left;left;left;do 5 right;auto) S)as Away.
destruct(proj1(proj1 Gr q J))as(Base & _ & WideQ & LiveQ).
pose proof(reusable_table_contents_segments s hp _ _ _ _ LiveQ Base WideQ b len S).
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qz2677.

Module Qz2678.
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
Import lemmas.
Import Parameters.
Import alignment.
Import Qzd6b Qz1cc4 Qz2674 Qz2644 Qz1f39 Qz13e7 Qzd62 Qzd68 Qz2673 Qzdfe Qz19b6 Qz1445 Qz9fd Qz9ec Qz1a11 Qz162 Qz9f7 Qzc31.
Open Scope N_scope.


Import Qz2675 Qz2677 Qz67b.

(* The directory selected at scan entry protects all relocated arrays.
   Only those arrays need separation from the account index. *)
Definition scan_cache_start {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources ws item:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
(w2n pl+64<=w2n ws /\witness_storage_cache en bs ws item) \/
((exists kb,cache_prefix en ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first) /\
cache_locations pl bs msg item /\apart_from(scan_live_regions en sources)item /\
(forall h ix,heap_ptr_at en h ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready en h ix ->forall p k,instance_segments item p k ->w2n msg+176<=w2n p ->
forall b len,instance_segments ix b len ->segment_apart b len p k) /\
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(cache_registered en bs dir packet X item)).


Theorem scan_cache_start_split {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:
scan_cache_start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->
scan_cache_at en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item /\
((w2n pl+64<=w2n ws /\witness_storage_cache en bs ws item) \/
marked_cache_packet en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item).
Proof.
intros [Early|(Prefix & Loc & Live & Index & Reg)].
- split;[left;exact(proj2 Early)|now left].
- split;[right;exact(conj Prefix(conj Loc(conj Live(conj Index Reg))))|right].
destruct Reg as(Runtime & hp & parts & records & zones & old & fresh & ix &
H & Dir & Bl & Tx & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & _ & Far) & Last).
split;[exact Prefix|split;[exact Loc|split;[exact Runtime|]]].
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros p k J L;split;[|intros q N R;exact(Index hp q H N R p k J L)].
destruct(Far p k J)as[Low|(_ & Clear)];[|exact Clear].
destruct Runtime as(_ & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & _);lia.
Qed.
End Qz2678.

Module Qz2679.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz25eb Qz2678 Qz2644 Qz1f39 Qz13e7 Qzd62 Qz266e Qzd68 Qz2673 Qzdfe Qz19b6 Qz1445 Qzf0b Qz67b Qz9fd Qz9ec Qz1a40 Qz1657 Qz211a Qz162 Qzc31.
Open Scope N_scope.
Import alignment.

Import Parameters.

Definition scan_cache_geometry {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources ws item:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
(w2n pl+64<=w2n ws /\witness_storage_cache en bs ws item) \/
((exists h,heap_ptr_at en h /\witness_storage_cache en h ws item) /\cache_locations pl bs msg item /\
runtime_tables_owning en bs tx msg fence first(scan_high_arrays msg item) /\
(forall p k,scan_high_arrays msg item p k ->
(forall b len,scan_live_regions en sources b len ->segment_apart b len p k) /\
forall h ix,heap_ptr_at en h ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready en h ix ->forall b len,instance_segments ix b len ->segment_apart b len p k) /\
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(cache_registered en bs dir packet X item)).

Theorem scan_cache_geometry_start {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r:
sourceBase<=w2n ws ->w2n ws+40<=w2n bs ->storage_key_order bs tx ->w2n bs<=w2n arr+128 ->
storage_index_protected s bs tx buf arr ->builder_storage_peer_facts s bs bo buf(storage_iterator_segments sources) ->
heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
scan_cache_geometry s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->
scan_cache_start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Proof.
intros Low End Key Bound Prot Peers Ptr Ret [Cold|((top & P & Ready) & Loc & High & Gap & Reg)];[now left|right].
split;[exists(block_key_address bs);exact(scan_cache_from_high s bs pl rows n bo arr tx log buf msg fence first packet stop ws item top Low End Key P Ready Loc (proj1 Reg) High)|].
split;[exact Loc|split;[|split;[|exact Reg]]].
- destruct Reg as(_ & h & ps & rs & zs & os & fs & ix & H & D & Bl & Tr & G & Strong & Sep & Name & Width & Lo & R & Apart & Scratch & Safe & Floor & Bd & Regions & (_ & (_ & st & Named & Size & Live & _) & _) & Last).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H);subst h.
intros b len p k C J;destruct(Loc p k J)as[(_ & E)|A];[right|exact(proj1(Gap p k(conj J A))b len C)].
destruct C as[Src|(h1 & q & H1 & Nq & Rq & S)].
+ pose proof(proj1(Peers hp r st Ptr Ret Named Size Live)b len Src);lia.
+ assert(h1=hp)by(unfold heap_ptr_at in Ptr,H1;rewrite Ptr in H1;now injection H1);subst h1.
destruct(Prot hp os fs q Ptr Bl Tr (fun v I=>proj1(proj1 G v I))Nq Rq)as(L & _).
pose proof(ready_segments_above s hp q Rq b len S);lia.
- intros h ix H N R p k J A;exact(proj2(Gap p k(conj J A))h ix H N R).
Qed.
End Qz2679.

Module Qz267a.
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
Import Qz1eed Qz3 Qz1247 Qz2f4 Qz1c84 Qz16f1 Qz2bf Qz1688 Qz1bcb Qz4c1 Qz13d7 Qz31f Qz7e Qz5 Qz100d.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Local Abbreviation getter:=(function_body guestFn_get_pre_tx_storage).

Definition getter_helpers:=Eval vm_compute in grow_preparation 20(source_callees getter).
Definition getter_member:=member_name getter_helpers.
Definition other_scan_helpers:=Eval vm_compute in grow_preparation 20
(List.filter(fun f=>negb(bool_decide(f=strlit "get_pre_tx_storage")))(callees(function_body guestFn_idx_start_storage))).
Definition scan_member:=member_name other_scan_helpers.
Example scan_scope_checks:
forallb(excluded_entry world_mark getter_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)getter_member)(functions guestAst)=true /\
excludes_site(fun _=>false)getter_member getter=true /\
forallb(excluded_entry world_mark scan_member)(functions guestAst)=true /\
forallb(fun f=>bool_decide(f=strlit "get_pre_tx_storage")||scan_member f)(callees(function_body guestFn_idx_start_storage))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem scan_world_origin {F}(h y:state 64 F):
code h=guest_table ->reached(function_body guestFn_idx_start_storage)h after_storage_mark y ->
exists site x args ls rt,lreach(function_body guestFn_idx_start_storage)h site x /\
calls_here site(strlit "get_pre_tx_storage")args /\
Qz7e.entry_call x(strlit "get_pre_tx_storage")args getter ls rt /\
lreach getter(set_locals ls(dec_clock x))after_storage_mark y.
Proof.
intros C At.
destruct scan_scope_checks as(M & G & B & Outside & All).
destruct(first_called_scope _ _ _ _ At)as[L|(site & x & f & args & b & ls & rt & L & Here & En & Rest)].
{ exfalso;refine(ncall_reach _ _ _ _ (strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")] _ L (conj eq_refl eq_refl));vm_compute;reflexivity. }
pose proof(lreach_code _ _ _ _ C L)as Cx.
pose proof(calls_callees _ _ _ _ (Qz1247.lreach_sub _ _ _ _ L) Here)as In.
pose proof(proj1(forallb_forall _ _) All f In)as Cases.
apply orb_true_iff in Cases as[Get|Other].
- apply bool_decide_spec in Get;subst f.
assert(Fn:FLOOKUP guest_table(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ Cx En Fn)as ->.
exists site,x,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(reached_mark_is_lexical _ _ _ (set_locals ls(dec_clock x)) _ _ M G B Cx Rest eq_refl).
- pose proof(excluded_body _ _ Outside _ _ _ _ _ _ Cx En Other)as Check.
pose proof(excluded_reach _ _ Outside _ (set_locals ls(dec_clock x)) _ _ Cx Check Rest)as Bad.
discriminate Bad.
Qed.
End Qz267a.

Module Qz267b.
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
Import Qz267a Qz101c Qz3 Qz1 Qz1247 Qz16f1 Qz1688 Qz1458 Qz1686 Qz13d7 Qz31f Qz7e Qz50 Qz684 Qz1684 Qz5 Qz100d.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Local Abbreviation getter:=(function_body guestFn_get_pre_tx_storage).

Import extra.

Theorem scan_getter_mark {F}(s y:state 64 F)addr:
code s=guest_table ->has_word s(strlit "addr")addr ->
lreach getter s after_storage_mark y ->
exists en fin rv,state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame y=state_frame fin.
Proof.
intros C Key L.
assert(Here:calls_here after_storage_mark(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")])by exact(conj eq_refl eq_refl).
cbn[function_body guestFn_get_pre_tx_storage body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b & ls & rt & v & mid & En & Get & _ & _ & L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
assert(D:FLOOKUP guest_table(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(function_body guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.
pose proof(storage_lookup_return_frame (set_locals ls(dec_clock s)) mid v C Get)as Frame.
set(after:=set_var(strlit "v")v(set_locals(locals s)mid))in L.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(u & Test & L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval after _)as[[[w]| |]|]eqn:W;try discriminate Test.
destruct(negb _)eqn:Zero in Test.
{ rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(eval after _)as[x|]in Test;try discriminate Test;destruct(_ <=? 32)in Test;discriminate Test. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;injection Test as <-.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(before & Mark & L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity. }
apply lreach_deccall_inv in L;destruct L as[[_ ->]|(br & lr & rr & vr & zr & _ & _ & _ & _ & Last)].
2:{ exfalso;eapply ncall_reach;[|exact Last|exact Here];vm_compute;reflexivity. }
destruct(returning_local_call after before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>exists en,fin,rv end.
exact(conj Frame(conj eq_refl(conj Body Exit))).
Qed.

Example scan_getter_sites:
forallb(fun p=>negb(is_call_to(strlit "get_pre_tx_storage")p)||bool_decide(p=builder_read_bind true))(subs index_body)=true.
Proof. vm_compute;first[reflexivity|match goal with |-context[?d (?a = ?b)]=>destruct(d(a=b));[reflexivity|congruence]end]. Qed.

Theorem scan_mark_origin {F}(s y:state 64 F)addr:
code s=guest_table ->has_word s(strlit "addr")addr ->
reached index_body s after_storage_mark y ->
exists x en fin rv,lreach index_body s (builder_read_bind true)x /\
state_frame en=state_frame x /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame y=state_frame fin.
Proof.
intros C Key At.
destruct(scan_world_origin s y C At)as(site & x & args & ls & rt & L & Call & En & Inside).
pose proof(lreach_code _ _ _ _ C L)as Cx.
pose proof(proj1(forallb_forall _ _)scan_getter_sites site (Qz1247.lreach_sub _ _ _ _ L))as Site.
apply orb_true_iff in Site as[Bad|Site].
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];discriminate Bad. }
apply bool_decide_spec in Site;subst site.
destruct Call as[_ <-].
assert(A:has_word x(strlit "addr")addr).
{ unfold has_word;rewrite(lreach_lkeep (strlit "addr") index_body s (builder_read_bind true) x ltac:(vm_compute;reflexivity) L);exact Key. }
destruct En as(vs & Args & Look & Tick).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cx,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
exists x;lazymatch type of Inside with lreach _ ?st _ _=>destruct(scan_getter_mark st y addr Cx eq_refl Inside)as(en & fin & rv & Rest)end.
exists en,fin,rv;exact(conj L Rest).
Qed.
End Qz267b.

Module Qz267c.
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
Import Qzd6b Qz1cba Qz267b Qzd62 Qz3 Qz2f5 Qz1 Qzd68 Qz2658 Qz17 Qz1458 Qz2ff Qz13d7 Qz7e Qz50 Qz18aa Qz175c Qz67b Qz100d Qz9ae Qz1f2e Qzc31.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Parameters.

(* A miss marks the block read row before calling the witness reader.
   Its registered footprint protects the entire original cache. *)
Theorem initial_scan_mark {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped s ->has_word s(strlit "addr")addr ->sourceBase<=w2n ws ->
(forall x,lreach index_body s (builder_read_bind true)x ->
Tables x /\indexed_transaction_address x tx addr /\witness_storage_cache x bs ws item) ->
reached index_body s after_storage_mark y ->
witness_storage_cache y bs ws item /\Tables y.
Proof.
intros owns Tables M Key Low Pre At.
destruct(scan_mark_origin s y addr(proj1 M)Key At)as(x & en & fin & rv & L & Entry & Addr & Run & Exit).
destruct(Pre x L)as(Tx & Ix & Cache).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))as Mx.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mx).
pose proof(registered_scan_tables_frame x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Tx)as Te.
destruct(indexed_transaction_address_frame x en tx addr Entry Ix)as(aw & Cell & Index).
destruct(registered_storage_outer_read_mark en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv
Me Te Addr Cell Index Run)as(Done & Keep).
split;[|exact(registered_scan_tables_frame fin y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)].
change(witness_storage_cache(state_frame y)bs ws item);rewrite Exit;change(witness_storage_cache fin bs ws item).
assert(C:witness_storage_cache en bs ws item)by(change(witness_storage_cache(state_frame en)bs ws item);rewrite Entry;exact Cache).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_regions_frame en fin bs bs ws item C(N.le_refl _) _ D B _).
- exact(run_keeps_key _ _(proj1 decoder_keeps_ws)(function_body guestFn_record_pre_state_read,en)(proj1 Me)eq_refl _ _ Run).
- intros b len a Seg W.
destruct(cache_regions_fit en bs ws item Low C b len Seg)as(H & _ & End).
apply(Keep(n2w 88)(w2n bs+80-88)a).
+ left;left;left;do 5 right;auto.
+ unfold contained_word in *;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz267c.

Module Qz267d.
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
Import Qz13e2 Qz13e5 Qz3 Qz1 Qz16f1 Qz1688 Qz68d Qz17 Qz1458 Qz1686 Qz31f Qz50 Qz1684 Qz5 Qz100d.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

Theorem scan_key_prefix {F}(s x:state 64 F)buf(P:state 64 F->Prop):
mapped s ->FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
(forall a b,state_frame b=state_frame a ->P a ->P b) ->
(forall p a b,index_key_piece p ->mapped a ->has_word a(strlit "kb")buf ->
evaluate(p,a)=(None,b) ->P a ->locals b=locals a /\P b) ->
P s ->lreach index_body s (builder_read_bind true)x ->P x.
Proof.
intros M KB Frame Step Init L.
assert(Here:calls_here (builder_read_bind true)(strlit "get_pre_tx_storage")[Var Local(strlit "addr");Var Local(strlit "key")])by exact(conj eq_refl eq_refl).
cbn[function_body guestFn_idx_start_storage body]in L.
apply lreach_dec_inv in L;destruct L as[[E _]|(v & Read & _ & L)];[discriminate E|].
change(FLOOKUP(globals s)builder_key=Some v)in Read;rewrite KB in Read;injection Read as <-.
set(cur:=set_var(strlit "kb")(ValWord buf)s)in L.
assert(K:has_word cur(strlit "kb")buf)by(unfold cur,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:P cur)by exact(Frame s cur eq_refl Init).
assert(Mc:mapped cur)by exact M.
do 3 (apply lreach_seq_inv in L;destruct L as[[E _]|[L|(next & Run & L)]];
[discriminate E|exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity|];
lazymatch type of Run with evaluate(?p,_)=_=>destruct(Step p cur next ltac:(unfold index_key_piece;auto 6) Mc K Run R)as(Loc & R')end;
assert(K':has_word next(strlit "kb")buf)by(unfold has_word;rewrite Loc;exact K);
pose proof(mapped_preserved _ _ _ _ Run Mc)as M';
clear Mc K R Loc Run;clear cur;rename next into cur,R' into R,K' into K,M' into Mc).
apply lreach_deccall_inv in L;destruct L as[[E _]|(b & ls & rt & val & mid & En & Get & _ & _ & L)].
{ rewrite E in Here;destruct Here as[Bad _];discriminate Bad. }
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mc) En D)as ->.
pose proof(get_return_frame (set_locals ls(dec_clock cur))mid val(proj1 Mc)Get)as Eq.
apply lreach_seq_inv in L;destruct L as[[E _]|[L|(before & Test & L)]].
{ discriminate E. }
{ exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval _ _)as[[[w]| |]|]eqn:W;try discriminate Test.
destruct(negb _)eqn:Zero in Test.
{ rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(eval _ _)as[z|]in Test;try discriminate Test;destruct(_ <=? 32)in Test;discriminate Test. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;injection Test as <-.
apply lreach_deccall_inv in L;destruct L as[[_ ->]|(br & lr & rr & vr & zr & _ & _ & _ & _ & Last)].
- apply(Frame cur);[exact Eq|exact R].
- exfalso;eapply ncall_reach;[|exact Last|exact Here];vm_compute;reflexivity.
Qed.
End Qz267d.

Module Qz267e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz6b5 Qz18eb Qz18ac Qz13e7 Qzd62 Qz14f1 Qz14f3 Qz1514 Qz6b3 Qzdb Qz3 Qz1 Qzd68 Qz46 Qzd64 Qz17 Qz18e8 Qz15c4 Qzd63 Qzefa Qz18ec Qz19b6 Qz1553 Qzd6c Qz67b Qz9fd Qzd65 Qz6b0 Qz162 Qz9f7 Qzd66 Qz889 Qz1444 Qz18e9.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
(* All protected pieces use one directory and one account index, even
   when inserting the block read relocates the destination arrays. *)
Theorem registered_block_query_set_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret (owns:word 64->N->Prop)(pieces:word 64->N->Prop)(avoid:table_instance->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>(forall p k,pieces p k ->catalog_protected_region parts records zones p k) /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->avoid ix) ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>(forall p k,pieces p k ->catalog_protected_region parts records zones p k) /\
forall ix,FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready t hp ix ->avoid ix) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(registered_block_query_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BaseCover M
(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init)Bin D Operand Dst Key Value Run)as(Tz & Protected).
pose proof(proj1 Tz)as FinalRuntime.
pose proof(block_set_keeps_warm_rows s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre (post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers /\reusable_instance_ready s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(block_query_at_row s hp tx br extended key owns peers item fresh Operand Dsize (fun b len H=>or_introl H) Tx FreshPeer)as(Fit & Query).
destruct(mixed_insert_preserves_directory s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(updated_row_bindings t bs _ pre item post arrays);rewrite <-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-Slot;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** destruct Regions as(B & T & C & K & S0).
assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:catalog_protected_region parts records zones packet(w2n stop-w2n packet) ->
catalog_protected_region more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet & Heat) & SlabE);split;[split;[now apply MovePacket|]|].
2:{ destruct SlabE as(Shield & Clear);split.
- intros c k S;destruct(Shield c k S)as((p & size & Cover & L & R) & Sep).
split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep].
- intros q N R;rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto)),IndexName in N.
injection N as E.
assert(index=q)by(exact(reusable_address_unique t top top index q(fresh_instance_is_reusable t top index Ix)(fresh_instance_is_reusable t top q R)E)).
subst q;exact(Clear index IndexName IndexReady). }
apply(catalog_warm_rows_after_peer_set s t hp top directory parts records zones more records zones msg Dir Growth (proj1 Span) Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold contained_word in *;lia].
Qed.
End Qz267e.

Module Qz267f.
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
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz14be Qz6b5 Qz13e7 Qz14e8 Qz14f3 Qz1759 Qz6b3 Qzdb Qz14e7 Qz46 Qz17 Qzefa Qz19b6 Qz1553 Qzd78 Qz1758 Qzdea Qzf0b Qz67b Qz9fd Qz162 Qz9f7 Qzd66 Qz889 Qz1444.
Open Scope N_scope.

(* Record the unchanged directory regions and the named account index
   on the same witnesses through the key buffer writes. *)
Theorem registered_scratch_pieces {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(pieces:word 64->N->Prop)(avoid:table_instance->Prop):
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>(forall p k,pieces p k ->catalog_protected_region parts records zones p k) /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->avoid ix) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->owns buf 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>(forall p k,pieces p k ->catalog_protected_region parts records zones p k) /\
forall ix,FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready t hp ix ->avoid ix).
Proof.
intros M (Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & Shield & Clear) & IX) Before After Own G Dom Byte Write.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G;exact H).

assert(WordFrame:forall b n a,segment_apart b n buf 64 ->contained_word b n a ->memory t a=memory s a).
{ intros b k a Far [L U];apply Write;destruct Far;[left|right];lia. }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)buf 64 b k Own Seg);unfold segment_apart;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al (conj(N.le_refl _)Max) ltac:(now rewrite G) ltac:(now rewrite G) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs & TxR & Pivot & Buf & Key).
assert(Protected:catalog_protected_region parts records zones buf 64)by exact Buf.
assert(Dt:catalog_directory t hp dir parts records zones).
{ destruct Protected as(Cover & Rows & Zones);pose proof Dir as(_ & _ & _ & _ & _ & C).
eapply(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop (N.le_refl _) (or_introl eq_refl) ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(catalog_pieces_apart s hp dir parts records zones buf 64 C Cover Rows Zones b k Piece) W). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t hp r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct(Scratch buf 64 b k (conj eq_refl eq_refl) S);[right|left];lia. }
assert(HeatT:catalog_warm_rows t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live (N.le_refl _) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- split;[exact(conj Packet HeatT)|split;[exact Shield|]].
intros q N R;rewrite G,Name in N;injection N as E.
assert(index=q)by(exact(reusable_address_unique t hp hp index q(fresh_instance_is_reusable t hp index Ix)(fresh_instance_is_reusable t hp q R)E)).
subst q;exact(Clear index Name Ready).
Qed.
End Qz267f.
