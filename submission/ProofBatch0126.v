From Candidate Require Import ProofBatch0084 ProofBatch0103 ProofBatch0102 ProofBatch0018 ProofBatch0016 ProofBatch0066 ProofBatch0057 ProofBatch0003 ProofBatch0000 ProofBatch0023 ProofBatch0124 ProofBatch0043 ProofBatch0047 ProofBatch0013 ProofBatch0094 ProofBatch0051 ProofBatch0093 ProofBatch0009 ProofBatch0075 ProofBatch0035 ProofBatch0004 ProofBatch0015 ProofBatch0105 ProofBatch0112 ProofBatch0063 ProofBatch0042 ProofBatch0014 ProofBatch0005 ProofBatch0069 ProofBatch0055 ProofBatch0046 ProofBatch0111 ProofBatch0054 ProofBatch0067 ProofBatch0089 ProofBatch0104 ProofBatch0078 ProofBatch0065 ProofBatch0071 ProofBatch0114 ProofBatch0120 ProofBatch0125 ProofBatch0080 ProofBatch0062 ProofBatch0012 ProofBatch0079 ProofBatch0073 ProofBatch0070 ProofBatch0022 ProofBatch0001 ProofBatch0076 ProofBatch0068 ProofBatch0044 ProofBatch0006 ProofBatch0053 ProofBatch0030 ProofBatch0061 ProofBatch0049 ProofBatch0056 ProofBatch0045 ProofBatch0037 ProofBatch0027 ProofBatch0082 ProofBatch0083 ProofBatch0088 ProofBatch0024 ProofBatch0028 ProofBatch0081 ProofBatch0029 ProofBatch0090 ProofBatch0026 ProofBatch0091 ProofBatch0116 ProofBatch0086 ProofBatch0087 ProofBatch0059 ProofBatch0077 ProofBatch0036 ProofBatch0038 ProofBatch0074 ProofBatch0064 ProofBatch0033 ProofBatch0039 ProofBatch0052 ProofBatch0058 ProofBatch0034 ProofBatch0060 ProofBatch0011 ProofBatch0019 ProofBatch0007 ProofBatch0123 ProofBatch0122 ProofBatch0092 ProofBatch0121 ProofBatch0040 ProofBatch0041 ProofBatch0020 ProofBatch0072 ProofBatch0119 ProofBatch0100 ProofBatch0101 ProofBatch0097 ProofBatch0096 ProofBatch0099 ProofBatch0095 ProofBatch0098.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.

Module Qbeg.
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
Import Qiq QcA Qbpp QaCS Qah Qbf QbM QeE Qb4 QbB QQ Qab QnI QN Qam Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition packet_growth (head:S) lower (packet:word 64):Prop:=
forall x y,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<clock y ->
forall hp ws item next,heap_ptr_at x hp ->live_cache x ws item ->live_cache y ws next ->
descriptor_change x y ws (table_address item) ->
w2n packet+96<=w2n hp /\cache_separation_step hp item next.
End Qbeg.

Module QpM.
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
Import Qiq QcA Qbpp QaCS Qah Qbf QbM QeE Qb4 QbB QQ Qab QnI QN Qam Qar Qad.
Import Qbeg QeD Qh6 Qdn QbK Qef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


 
Definition history_bands (bs arr tx packet:word 64) item :=
forall b len,instance_segments item b len ->
w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b /\w2n b+len<=w2n tx) \/ w2n packet+96<=w2n b.

Lemma same_history_item (s:S) h hp ws w item next:
witness_storage_cache s h ws item ->witness_storage_cache s hp w next ->next=item.
Proof.
intros (Key & (_ & At) & _ & _ & B' & W' & S' & T') (K & (_ & Slot) & _ & _ & B & W & St & T).
rewrite K in Key;injection Key as <-.
rewrite Slot in At;injection At as Same.
pose proof(read_reusable_instance s h item
(conj B'(conj W'(conj S'(fresh_contents_reusable _ _ _ _ _ _ T')))))as X.
pose proof(read_reusable_instance s hp next
(conj B(conj W(conj St(fresh_contents_reusable _ _ _ _ _ _ T)))))as Y.
rewrite Same in Y;rewrite X in Y;exact(eq_sym Y).
Qed.

Lemma history_bands_step (bs arr tx packet hp:word 64) item next:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
w2n packet+96<=w2n hp ->cache_separation_step hp item next ->
history_bands bs arr tx packet item ->history_bands bs arr tx packet next.
Proof.
intros L A B C D Step Old c k Seg.
assert(Block:segment_apart bs (w2n arr+128-w2n bs) c k).
{ apply Step;try lia;[|exact Seg].
intros b len Part;specialize(Old b len Part);unfold segment_apart;lia. }
assert(Tx:segment_apart tx (w2n packet+96-w2n tx) c k).
{ apply Step;try lia;[|exact Seg].
intros b len Part;specialize(Old b len Part);unfold segment_apart;lia. }
unfold segment_apart in *;lia.
Qed.

Theorem history_bands_prefix (start sys head:S) lower bs arr tx packet:
mapped head ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
entry_cache start sys bs arr ->
(exists w q,live_cache sys w q /\witness_storage_cache head tx w q) ->
(forall x,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
exists ws item,live_cache x ws item) ->
packet_growth head lower packet ->
forall x,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
forall ws item,live_cache x ws item ->history_bands bs arr tx packet item.
Proof.
intros M L A B C (h & world & old & _ & _ & Witness & _ & Layout)
(w0 & q & (top & _ & _ & _ & Base & First) & Second) Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next (hp & _ & _ & _ & _ & New).
rewrite(same_history_item head tx hp w0 w q next Second New).
pose proof(same_history_item sys h top world w0 old q Witness First)as E;subst q.
intros c k Seg;destruct(Layout c k Seg)as[Low|[High _]];[now left|right;left].
exact(conj High (proj2(proj2(cache_regions_fit head tx w0 old Base Second c k(or_intror Seg))))).
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(ws & item & Cache).
intros w next New.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head a P))as Ma.
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_iteration,dec_clock a) (proj1 Ma) eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct(classic(descriptor_change a b ws (table_address item)))as[Change|Same].
+ destruct(Grow a b P On Step Again Lt hp ws item next Ptr Cache New Change)as(Fit & Carry).
exact(history_bands_step bs arr tx packet hp item next L A B C Fit Carry (IH ws item Cache)).
+ pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
End QpM.

Module QxE.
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
Import QcA QmJ Qa3 Qb8 QY QT Qah QU Qm8 Qay Qap QZ QcX Q0r QK5 Qa1 Qdi QQ Qa2 Qai Qaf QJ QaY Qac QeD QkL Qaa Qbi QaQ Qam QuW Qar QG Qlf QaP5 Q8N Qbz Qad QaX Qbe QbW Qdn.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Lemma mark_world_keep:keeps_key(strlit "ws")outside_state_init system_mark_dec=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst.

Lemma packet_preserves_property {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first (owns:word 64->N->Prop) property:
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
w2n msg+176<=w2n packet ->owns packet bytes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h,heap_ptr_at s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
represented_rows s bs property ->represented_rows t bs property.
Proof.
intros Runtime (hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & _) After Own Dom Byte WriteAll R0.
pose proof Runtime as(h & os & fs & ws & Ptr & Al & Max & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tr & Warm & Gr & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,lookup_layout_cell bs tx msg ((os++fs)++ws) a ->memory t a=memory s a).
{ intros a [BB|[TT|[Msg| (r & b & size & I & Seg & Cell)]]];apply Write;unfold contained_word in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b size Seg)as(_ & _ & End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold segment_apart in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
intros top other Bt Rt.
pose proof(bound_instance_list_unique t top hp bs _ other old Bt BlT Rt ReadyT)as ->.
exact(R0 hp old B (fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
Qed.

Theorem mark_entry_cache (start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first (owns:word 64->N->Prop):
w2n sponge_frontier<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
entry_cache start s bs arr ->
(forall hp world item,heap_ptr_at s hp ->witness_storage_cache s hp world item ->
forall b len,instance_segments item b len ->~contained_word b len (packet+n2w 40)%w) ->
entry_cache start t bs arr.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own (h & world & item & Ptr & Work & Cache & Place & Gap) Apart.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Small;apply Write;[lia|intros ->;rewrite frame_slot_offset in Small by(pose proof(w2n_lt hp);lia);lia]. }
exists top,world,item;refine(conj Top(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame s t hp top world item Cache (proj1 Span) _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(system_mark_dec,s)
(path_code _ _ (proj1 M) _ _ Site)mark_world_keep _ t Done).
+ intros b len a Reg Cell;specialize(Fit b len Reg).
destruct Reg as[(-> & ->)|Seg];[apply Early;unfold contained_word in Cell;lia|].
apply Write;[unfold contained_word in Cell;lia|intros E;subst a;exact(Apart hp world item H Cache b len Seg Cell)].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Early;lia.
- intros b len Seg;destruct(Gap b len Seg)as[EarlySeg|[Late Sep]];[now left|right;split;[exact Late|]].
refine(packet_preserves_property s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ Tables Catalog Msg Own Dom Byte _ Sep).
intros h Ptr a Small Away.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
apply Write;[exact Small|intros ->;rewrite frame_slot_offset in Away by(pose proof(w2n_lt hp);lia);lia].
Qed.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Definition incorporated_cache (start sys:state 64 HostMemory.HostMemory) bs arr :=
exists before mark packet,reached body sys system_incorporate_then_mark before /\
has_word before(strlit "out")packet /\evaluate(system_incorporate_call,before)=(None,mark) /\
entry_cache start mark bs arr /\
forall hp world item,heap_ptr_at mark hp ->witness_storage_cache mark hp world item ->
forall b len,instance_segments item b len ->~contained_word b len (packet+n2w 40)%w.

Theorem joined_entry_cache (start sys fin:state 64 HostMemory.HostMemory)rv lower bs pl rows n bo arr cell:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->joined_incorporation sys fin rv bs pl rows n bo arr cell ->
incorporated_cache start sys bs arr ->entry_cache start fin bs arr.
Proof.
intros M Base U P Root Run Cut Sponge Merge (u & v & out & Ru & Out & Ev & Cache & Apart).
destruct Merge as(before & mark & last & packet & tx & log & buf & directory & floor & msg & fence & tab & stop &
At & Packet & Inc & Mark & RetFrame & Geo & J & Early & Room & Ext & Rows & Output & Keep & Gr & Safe).
assert(u=before)by exact(incorporate_site_unique sys u before(path_code _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as <-.
unfold has_word in Out;rewrite Packet in Out;injection Out as <-.
assert(Visit:reached body sys system_mark_dec mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:has_word mark(strlit "out")packet)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Inc);exact Packet).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
change(entry_cache start(state_frame fin)bs arr);rewrite RetFrame.
exact(mark_entry_cache start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P (reached_trans _ _ _ _ _ _ Root Visit) OutM Mark ltac:(lia) Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl)) Cache Apart).
Qed.
End QxE.

Module Qzj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhR Qmb Qq9 Qm8 QZ QqH Qde Qac QbK QkL QN Qam Qar Qh5 QoA Qad QbW Qdn.
Import QcA QpM QnI QccG QkB QeD QxE Qah QbHB Qlf Q8N Qbz QU QT QJ QK5 QaIN QvG QbY Qaf QY QmJ QaX Qaa.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


 
Definition history_cut (arr:word 64):word 64:=n2w(w2n arr-48).

Lemma history_cut_end (arr:word 64):
48<=w2n arr ->w2n(history_cut arr)+176=w2n arr+128.
Proof.
intros A;unfold history_cut;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt arr);lia);lia.
Qed.

Lemma history_scan_data (s:state 64 HostMemory.HostMemory) ws item bs arr tx packet:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
live_cache s ws item ->cache_placed s ws bs ->history_bands bs arr tx packet item ->
scan_cache_data s ws bs (n2w 88) (history_cut arr) (scan_high_arrays (history_cut arr) item) item /\
(forall b len,scan_high_arrays (history_cut arr) item b len ->segment_apart b len packet 96).
Proof.
intros L A B C (h & Ptr & _ & _ & Base & W & Slot & Size & Older & Ready) Place Bands.
pose proof(history_cut_end arr ltac:(lia))as Cut.
unfold sourceBase in Base.
split.
- refine(conj _(conj Place(conj Slot(conj Size(conj Older(conj(ex_intro _ h Ready)(conj _ _))))))).
+ change(w2n(n2w 88:word 64))with 88;lia.
+ intros c k Seg.
pose proof(inner_segment_span s h item c k (fresh_instance_is_reusable s h item Ready) Seg)as Span.
specialize(Bands c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
+ exact(fun _ _ J=>J).
- intros c k (Seg & High);specialize(Bands c k Seg);unfold segment_apart;lia.
Qed.

Lemma history_builder_data {F}(s t:state 64 F)ws bs pl msg X item:
live_cache s ws item ->memaddrs t=memaddrs s ->be t=be s ->
owns_kept X s t ->(forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
scan_cache_data s ws bs pl msg X item ->scan_cache_data t ws bs pl msg X item.
Proof.
intros (hp & _ & _ & _ & _ & _ & _ & _ & _ & Ready) Dom Byte Keep Early (PW & Placed & (D & Slot) & Size & Older & (h & L & W & Wide & Live) & Loc & High).
pose proof Placed as(lo & hi & Min & Forest).
pose proof Forest as(tab & bound & kinds & live & child & At & End & _).
unfold gas_cell in Slot;rewrite Slot in At;injection At as <-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(cache_bounded_frame s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold gas_cell;rewrite Early;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _ (conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(table_contents_frame s t h h _ _ _ (table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C.
pose proof(inner_segment_span s hp item b len (fresh_instance_is_reusable s hp item Ready) J)as Span.
destruct(Loc b len J)as[(P & E)|A].
+ unfold contained_word in C;apply Early;lia.
+ exact(Keep b len a(High b len(conj J A))C).
Qed.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

 
Theorem history_incorporated_cache (start sys before mark:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log builder msg fence first packet:
code sys=guest_table ->entry_cache start sys bs arr ->
reached body sys system_incorporate_then_mark before ->
has_word before(strlit "out")packet ->evaluate(system_incorporate_call,before)=(None,mark) ->
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
w2n packet+96<=dimword 64 ->
receipt_cache_owner before bs pl rows n bo arr tx log builder msg fence first ->
(forall w q,live_cache before w q ->history_bands bs arr tx packet q) ->
(forall ws item,live_cache before ws item ->cache_placed before ws bs ->
history_bands bs arr tx packet item ->witness_cache_after_workspaces start ws ->
forall build mid,reached system_incorporate_call before builder_incorporation_call build ->
state_frame build=state_frame before ->evaluate(builder_incorporation_call,build)=(None,mid) ->
exists next,scan_cache_data mid ws bs (n2w 88) (history_cut arr)
(fun p k=>segment_apart p k packet 96) next /\
forall en z ret,reached system_incorporate_call before (function_body guestFn_merge_tx_into_block) en ->
state_frame en=state_frame mid ->
evaluate(function_body guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
state_frame mark=state_frame z ->clock mark=clock z ->
exists w hp old others region,
region (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (history_cut arr) next c k ->region c k) /\
owns_kept region en z /\state_frame w=state_frame z /\top_state w hp region bs tx arr old others) ->
incorporated_cache start sys bs arr.
Proof.
intros M (_ & world & q & _ & Work & (Name & _) & _) At Out Inc L A B C End
(ws & item & _ & Place & Cache & _) Layout Merge.
pose proof Cache as(_ & _ & _ & _ & _ & Key & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) body sys _ _ M system_keeps_cache_pointer At)),Name in Key.
injection Key as <-.
assert(Visit:reached body sys system_mark_dec mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(W:FLOOKUP(globals mark)(strlit "ws")=Some(ValWord world)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) body sys _ _ M system_keeps_cache_pointer Visit));exact Name. }
specialize(Layout world item Cache).
destruct(returning_merge_stages before mark (path_code _ _ M _ _ At) Inc)
as(build & mid & en & z & ret & Br & Run & Fb & Er & Fe & Done & Fz & Time).
destruct(Merge world item Cache Place Layout Work build mid Br Fb Run)as(next & Data & Finish).
destruct(evaluate_invariants _ _ _ _ Run)as(Db & _ & Bb & _).
assert(Dom:memaddrs mid=memaddrs before)by exact(eq_trans Db(f_equal (@memaddrs 64 HostMemory.HostMemory)Fb)).
assert(Byte:be mid=be before)by exact(eq_trans Bb(f_equal (@be 64 HostMemory.HostMemory)Fb)).
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & Gap).
pose proof(scan_data_extend mid world bs (n2w 88) (history_cut arr) _ (scan_high_arrays (history_cut arr) next)
next Data (fun p k J _=>J))as Next.
destruct(Finish en z ret Er Fe Done Fz Time)as(w & hp & old & others & region & Early & Late & Keep & Fw & Top).
assert(Frame:owns_kept region mid mark).
{ intros c k a J K;exact(eq_trans(f_equal(fun x=>memory x a)Fz)(eq_trans(Keep c k a J K)(f_equal(fun x=>memory x a)Fe))). }
destruct(evaluate_invariants _ _ _ _ Inc)as(D & _ & E & _).
assert(Min:88<=w2n(n2w 88:word 64))by(change(w2n(n2w 88:word 64))with 88;lia).
exists before,mark,packet;refine(conj At(conj Out(conj Inc _))).
exact(merge_cache_post start mid mark w bs (n2w 88) (history_cut arr) tx arr hp old others region world next packet
Min ltac:(rewrite history_cut_end by lia;lia) ltac:(lia) End Work W
Next
Gap Early Late (eq_trans D(eq_sym Dom))(eq_trans E(eq_sym Byte)) Frame (eq_trans Fw(eq_sym Fz)) Top).
Qed.
End Qzj.

Module QaTe.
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
Import asm.
Import Parameters.
Import QMi QazE QY Qar QaeZ QqH QaH Qpp QaL7 QoH QbW QbK Qh5 Qzj Qq9 Qac2 QQ QG QJ QqW Qgz Qac QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma history_restore_peers {F}(s:state 64 F)hp (owns:word 64->N->Prop) bs tx arr old others prior:
top_state s hp (fun b n=>owns b n \/storage_iterator_segments prior b n) bs tx arr old others ->
owns bs 80 ->owns tx 72 ->
(forall r,List.In r prior ->instance_ready s hp r /\apart_from owns r /\apart_from(merge_gap bs arr)r) ->
(forall r q,List.In r prior ->List.In q prior ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
exists peers,top_state s hp owns bs tx arr old peers /\
(forall r,List.In r others ->List.In r peers) /\
(forall r,List.In r prior ->table_bytes r=32 ->List.In r peers).
Proof.
intros (H & A & Max & Bs & Ts & Old & Fresh & Ready & Group & ND & Gap & Bounds & K & L & T & _) OB OT Good Pair.
destruct(merge_source_group s hp owns (old++others) prior Group ND
(fun r I _=>conj(fresh_instance_is_reusable s hp r (proj1(Good r I)))(proj1(proj2(Good r I)))) Pair)
as(xs & All & Unique & Sub & Cover).
exists(others++xs);split.
- unfold top_state;rewrite !app_assoc.
refine(conj H(conj A(conj Max(conj Bs(conj Ts(conj Old(conj _ (conj Ready(conj All(conj Unique _)))))))))).
+ intros spec I;destruct(Fresh spec I)as(q & J & Row).
exists q;split;[apply in_or_app;now left|exact Row].
+ split.
* intros r I;apply in_app_or in I as[J|J];[exact(Gap r J)|exact(proj2(proj2(Good r (proj1(Sub r J))))) ].
* exact(conj (fun b n O=>Bounds b n(or_introl O))(conj K(conj L(conj T(conj OB OT))))).
- split;[intros r I;apply in_or_app;now left|].
intros r I Width.
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl Width))))as(q & J & Eq & _).
assert(Same:q=r).
{ exact(reusable_address_unique s hp hp q r
(fresh_instance_is_reusable s hp q(proj1(Good q(proj1(Sub q J)))))
(fresh_instance_is_reusable s hp r(proj1(Good r I))) Eq). }
subst q;apply in_or_app;now right.
Qed.

Import QaJ QbpJ QaeZ Qh5 Qac2 Qzj.
Theorem history_merge_cache_frame {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next:
let region:=merge_protected bs tx (scan_high_arrays (history_cut arr) next) in
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
top_state s hp region bs tx arr old others ->
storage_iterator_directory s tx hp0 outer sources ->
(forall v,registered_storage_table sources v ->inner_member others v) ->
prior_block_inners s hp bs tx old others ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
transaction_fields_after_record s tx ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h rows peers R,
R (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (history_cut arr) next c k ->R c k) /\
owns_kept R s z /\state_frame w=state_frame z /\top_state w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Floor Fields Run.
pose proof(Fields (Build_record_table 32 20 24 8) (table_address outer)
ltac:(cbn;tauto) (proj2(proj1(proj2 Directory))))as Bound.
destruct(history_merge_words initial s z ret hp region bs tx arr old others hp0 outer sources
M At Top Directory Members Prior Floor ltac:(lia) Run)as(Keep & w & h & rows & peers & Frame & Final).
exists w,h,rows,peers,region.
split;[right;left;split;reflexivity|split;[intros c k J;right;now right|]].
exact(conj Keep(conj Frame Final)).
Qed.

Theorem history_merge_prior_frame {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next (prev:state 64 F) h0 previous prior br:
let region:=merge_protected bs tx (scan_high_arrays (history_cut arr) next) in
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
top_state s hp (fun b n=>region b n \/storage_iterator_segments prior b n) bs tx arr old others ->
storage_iterator_directory s tx hp0 outer sources ->
(forall v,registered_storage_table sources v ->inner_member others v) ->
prior_block_inners prev h0 bs tx previous prior ->
gas_cell prev bs 32=panSem.Word(table_address br) ->gas_cell s bs 32=gas_cell prev bs 32 ->
List.In br previous ->instance_ready prev h0 br ->
(forall r,List.In r old ->table_address r=table_address br ->r=br) ->
w2n h0<=w2n hp ->memaddrs s=memaddrs prev ->be s=be prev ->
owns_kept(instance_segments br)prev s ->
(forall r,List.In r prior ->instance_ready prev h0 r /\owns_kept(instance_segments r)prev s /\
apart_from region r /\apart_from(merge_gap bs arr)r) ->
(forall r q,List.In r prior ->List.In q prior ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
transaction_fields_after_record s tx ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h rows peers R,
R (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (history_cut arr) next c k ->R c k) /\
owns_kept R s z /\state_frame w=state_frame z /\top_state w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Slot Field I Ready Unique Grow Dom Byte Keep Carry Pair Floor Fields Run.
assert(Good:forall r,List.In r prior ->instance_ready s hp r /\apart_from region r /\apart_from(merge_gap bs arr)r).
{ intros r J;destruct(Carry r J)as((Base & Key & Stride & Contents) & Same & Rest).
split;[|exact Rest].
refine(conj Base(conj Key(conj Stride _))).
exact(table_contents_frame prev s h0 hp _ _ _ (table_lanes r) _ Contents Grow Key eq_refl Dom Byte Same). }
destruct(history_restore_peers s hp region bs tx arr old others prior Top
(or_introl(or_introl(conj eq_refl eq_refl)))(or_introl(or_intror(conj eq_refl eq_refl))) Good Pair)
as(peers & Final & New & Old).
refine(history_merge_cache_frame initial s z ret hp bs tx arr old peers hp0 outer sources next
M At Final Directory _ _ Floor Fields Run).
- intros v V;destruct(Members v V)as(q & J & E);exists q;exact(conj(New q J) E).
- refine(prior_inners_frame prev s h0 hp bs tx previous prior old peers br Prior Slot Field I Ready Unique Grow Dom Byte Keep _).
intros r J Width _ _;exact(conj(Old r J Width)(proj1(proj2(Carry r J)))).
Qed.
End QaTe.

Module QMX.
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
Import asm.
Import Parameters.
Import QMi QY Qar QaeZ QaD Qba Qj1 QkP QqH QaJ QIr Qarl QaH.
Open Scope N_scope.

 
Definition block_target {F}(s:state 64 F)bs v:=
exists tab nodes next (i:word 64),gas_cell s bs 32=panSem.Word tab /\
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 64 next /\
0<w2n i<w2n next /\node_link s nodes i 24 (n2w 20*n2w 8)%w /\node_link s nodes i 8 v.

Lemma choose_prior_rows (P:table_instance->Prop) (xs:list table_instance):
exists ys,forall q,List.In q ys <->List.In q xs /\P q.
Proof.
induction xs as[|r xs (ys & Y)].
- exists nil;intros q;cbn;tauto.
- destruct(classic(P r))as[Yes|No].
+ exists(r::ys);intros q;cbn;rewrite Y;split.
* intros[<-|[I Q]];auto.
* intros([E|I] & Q);auto.
+ exists ys;intros q;rewrite Y;cbn;split;[tauto|].
intros([<-|I] & Q);[contradiction|auto].
Qed.

Theorem prior_block_targets {F}(s:state 64 F)hp owns bs tx arr old others later:
top_state s hp owns bs tx arr old others ->
prior_block_inners s hp bs later old others ->
exists prior,prior_block_inners s hp bs later old prior /\
(forall q,List.In q prior ->List.In q others /\table_bytes q=32 /\
instance_ready s hp q /\block_target s bs (table_address q)) /\
(forall q,List.In q prior ->apart_from owns q /\apart_from(merge_gap bs arr)q) /\
(forall r q,List.In r prior ->List.In q prior ->table_address r<>table_address q ->apart_from(instance_segments r)q).
Proof.
intros (_ & _ & _ & _ & _ & _ & _ & _ & Group & _ & Gap & _) Prior.
destruct(choose_prior_rows (fun q=>table_bytes q=32 /\instance_ready s hp q /\
block_target s bs (table_address q)) others)as(prior & Pick).
exists prior;split.
- intros bw Slot;destruct(Prior bw Slot)as((nodes & next & Ns & Nx & Targets) & Links).
split;[|exact Links].
exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i v Index Tag Value.
destruct(Targets i v Index Tag Value)as((q & I & Addr & Width & Ready) & Low).
split;[|exact Low];exists q;split;[|auto].
apply Pick;refine(conj I(conj Width(conj Ready _))).
rewrite Addr;exists bw,nodes,next,i;auto 8.
- split;[intros q;apply Pick|split].
+ intros q I;apply Pick in I.
pose proof(in_or_app old others q(or_intror(proj1 I)))as J.
exact(conj(proj2(proj1 Group q J))(Gap q J)).
+ intros r q I J E;apply Pick in I;apply Pick in J.
exact(proj2 Group q r (in_or_app _ _ _(or_intror(proj1 J)))
(in_or_app _ _ _(or_intror(proj1 I)))(fun Eq=>E(eq_sym Eq))).
Qed.
End QMX.

Module QaT1.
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
Import asm.
Import Parameters.
Import QMi QazE QaTe QMX QIr QaJ Qam QY Qar QaeZ QqH QaH Qpp QaL7 QoH QbW QbK Qh5 Qzj Qq9 Qac2 QQ QG QJ QqW Qgz Qac QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


 
Theorem history_merge_from_return {F}(initial s z:state 64 F)ret bs tx arr hp0 outer sources next
(prev:state 64 F) h0 previous prior oldTx oldOwn:
let region:=merge_protected bs tx (scan_high_arrays (history_cut arr) next) in
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
top_state prev h0 oldOwn bs oldTx arr previous prior ->
oldOwn (n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->
prior_block_inners prev h0 bs tx previous prior ->
gas_cell s bs 32=gas_cell prev bs 32 ->
memaddrs s=memaddrs prev ->be s=be prev ->
(forall br,List.In br previous ->gas_cell prev bs 32=panSem.Word(table_address br) ->
owns_kept(instance_segments br)prev s) ->
(forall q,List.In q prior ->table_bytes q=32 ->instance_ready prev h0 q ->
block_target prev bs (table_address q) ->
owns_kept(instance_segments q)prev s /\apart_from(scan_high_arrays (history_cut arr) next)q) ->
(forall targets,(forall q,List.In q targets ->List.In q prior /\table_bytes q=32 /\
instance_ready prev h0 q /\block_target prev bs (table_address q)) ->
exists hp old others,top_state s hp (fun b n=>region b n \/storage_iterator_segments targets b n) bs tx arr old others /\
(forall v,registered_storage_table sources v ->inner_member others v)) ->
storage_iterator_directory s tx hp0 outer sources ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
transaction_fields_after_record s tx ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h rows peers R,
R (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (history_cut arr) next c k ->R c k) /\
owns_kept R s z /\state_frame w=state_frame z /\top_state w h R bs tx arr rows peers.
Proof.
intros region M At Prev Prefix Limit Registry Field Dom Byte Outer Targets Group Directory Floor Fields Run.
destruct(prior_block_targets prev h0 oldOwn bs oldTx arr previous prior tx Prev Registry)
as(xs & Pr & Sub & Avoid & Pair).
destruct(Group xs Sub)as(hp & old & others & Top & Members).
pose proof Prev as(_ & _ & _ & _ & _ & Rows & _ & R & _ & _ & _ & _ & _ & _ & _ & OB & _).
destruct(source_forall2_left _ _ _ Rows (Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br & I & (_ & Slot) & _).
change(gas_cell prev bs 32=panSem.Word(table_address br))in Slot.
pose proof(Outer br I Slot)as Keep.
pose proof Top as(_ & _ & _ & _ & _ & _ & _ & Fresh & _ & _ & _ & Bounds & _ & _ & _ & _ & OT).
destruct(Bounds tx 72 OT)as(_ & _ & End).
assert(Grow:w2n h0<=w2n hp)by lia.
refine(history_merge_prior_frame initial s z ret hp bs tx arr old others hp0 outer sources next prev h0 previous xs br
M At Top Directory Members Pr Slot Field I (R br I) _ Grow Dom Byte Keep _ Pair Floor Fields Run).
- intros r J Eq.
refine(reusable_address_unique s hp hp r br (fresh_instance_is_reusable s hp r(Fresh r J))
(fresh_instance_is_reusable s hp br _) Eq).
destruct(R br I)as(Base & Key & Stride & Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(table_contents_frame prev s h0 hp _ _ _ (table_lanes br) _ Contents Grow Key eq_refl Dom Byte Keep).
- intros q J;destruct(Sub q J)as(InQ & Width & Ready & Target).
destruct(Targets q InQ Width Ready Target)as(Same & High).
destruct(Avoid q J)as(Low & Gap).
refine(conj Ready(conj Same(conj _ Gap))).
intros b n c k [[(-> & ->)|(-> & ->)]|[(-> & ->)|Hi]] Seg.
+ exact(Low bs 80 c k OB Seg).
+ destruct Ready as(Base & Key & Stride & Contents).
destruct(table_contents_segments prev h0 _ _ _ _ Contents Base Stride c k Seg)as(_ & _ & Bound).
right;lia.
+ exact(Low _ _ c k Prefix Seg).
+ exact(High _ _ c k Hi Seg).
Qed.
End QaT1.

Module QTg.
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
Import asm.
Import Parameters.
Import Qaw Qiz Qa3 Qas QuI QY QT QHA Qbl Qyh QoH QabA Qac2 QIr QqH Qa2 QbK Qt5 Qvh QdI Qhy QaH QaQ QN QKm Qar Qaz Qp0 Qth Qpp QaeZ QoA Qad Qgz QbW.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QbMi.
Import QMi QazE QaTe QMX QIr QaJ Qam QY Qar QaeZ QqH QaH Qpp QaL7 QoH QbW QbK Qh5 Qzj Qq9 Qac2 QQ QG QJ QqW Qgz Qac QaX QN QT.
Import QaT1 Qarl.

 
Definition old_or_fresh (h:word 64) previous (oldOwn:word 64->N->Prop) b k:=
w2n h<=w2n b \/oldOwn b k \/exists r,List.In r previous /\instance_segments r b k.

Lemma old_or_fresh_apart {F}(prev:state 64 F)h oldOwn bs oldTx arr previous prior q:
top_state prev h oldOwn bs oldTx arr previous prior ->
List.In q prior ->instance_ready prev h q ->
apart_from(old_or_fresh h previous oldOwn)q.
Proof.
intros (_ & _ & _ & _ & _ & _ & _ & _ & Group & ND & _) J Ready b n c k [Late|[Own|(r & I & Seg)]] S.
- destruct Ready as(Base & Key & Stride & Contents).
destruct(table_contents_segments prev h _ _ _ _ Contents Base Stride c k S)as(_ & _ & End).
right;lia.
- exact(proj2(proj1 Group q(in_or_app _ _ _(or_intror J)))b n c k Own S).
- exact(proj2 Group q r (in_or_app _ _ _(or_intror J))(in_or_app _ _ _(or_introl I))
(fun Eq=>nodup_app_distinct previous prior r q ND I J(eq_sym Eq)) b n c k Seg S).
Qed.

Theorem history_registered_return {F}(initial start s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X next
(prev:state 64 F) h0 previous prior oldTx oldOwn:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
top_state prev h0 oldOwn bs oldTx arr previous prior ->
oldOwn (n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->
prior_block_inners prev h0 bs tx previous prior ->
gas_cell s bs 32=gas_cell prev bs 32 ->
memaddrs s=memaddrs prev ->be s=be prev ->
(forall br,List.In br previous ->gas_cell prev bs 32=panSem.Word(table_address br) ->
owns_kept(instance_segments br)prev s) ->
(forall q,List.In q prior ->table_bytes q=32 ->instance_ready prev h0 q ->
block_target prev bs (table_address q) ->
owns_kept(instance_segments q)prev s) ->
(forall q,List.In q prior ->instance_ready prev h0 q ->
apart_from(scan_high_arrays (history_cut arr) next)q) ->
(forall h old,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready s h r) ->forall r,List.In r old ->
forall b k,instance_segments r b k ->old_or_fresh h0 previous oldOwn b k) ->
storage_iterator_directory s tx hp0 outer sources ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
account_scan_workspace s bs tx buf arr msg owns X ->
history_stable_rows start s bs tx sources ->
builder_storage_peer_facts s bs bo buf(storage_iterator_segments sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
rows_at_base s bs arr ->transaction_fields_after_record s tx ->
storage_iterator_rows s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
runtime_tables_owning s bs tx msg fence first (scan_high_arrays (history_cut arr) next) ->
(forall r,List.In r sources ->table_bytes r=32 ->apart_from (scan_high_arrays (history_cut arr) next) r) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h finalRows peers R,
R (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (history_cut arr) next c k ->R c k) /\
owns_kept R s z /\state_frame w=state_frame z /\top_state w h R bs tx arr finalRows peers.
Proof.
intros owns bytes M At Prev Prefix Limit Registry Field Dom Byte Outer Targets High Blocks Directory
Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep Run.
refine(history_merge_from_return initial s z ret bs tx arr hp0 outer sources next prev h0 previous prior oldTx oldOwn
M At Prev Prefix Limit Registry Field Dom Byte Outer _ _ Directory Floor Fields Run).
- intros q I W Ready Target;split;[exact(Targets q I W Ready Target)|].
exact(High q I Ready).
- intros targets Pick.
refine(history_registered_group start s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X
(scan_high_arrays (history_cut arr) next)(storage_iterator_segments targets)
Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep _ _).
+ intros b k(q & J & W & Seg).
destruct(Pick q J)as(_ & _ & (Base & Key & Stride & Contents) & _).
destruct(table_contents_segments prev h0 _ _ _ _ Contents Base Stride b k Seg)as(A & B & C);lia.
+ intros h old O D r I b k c l(q & J & W & Seg) S.
destruct(Pick q J)as(InQ & _ & Ready & _).
destruct(old_or_fresh_apart prev h0 oldOwn bs oldTx arr previous prior q Prev InQ Ready c l b k
(Blocks h old O D r I c l S) Seg)as[A|B];[now right|now left].
Qed.
End QTg.

Module QID.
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
Import Qa3 QY QIr Qa2 QwI Qt5 QNh QN QKm Qar QamW QaJ QbW.
Import Qh5 QgM QuF QbK.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma saved_account_snapshot {F}(z sys:state 64 F)bs tx h rows:
List.Forall2(represents_block_row z bs)(block_rows++[account_index_table])rows ->
(forall r,List.In r rows ->instance_ready z h r) ->
(forall i,i<=72 ->gas_cell sys bs i=gas_cell z bs i) ->
(forall r,List.In r rows ->owns_kept(instance_segments r)z sys) ->
account_snapshot z sys bs tx.
Proof.
intros Rows Ready Slot Keep;split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slot;[exact Name|pose proof(block_row_offsets spec J);lia]|].
destruct(source_forall2_left _ _ _ Rows spec (in_or_app _ _ _(or_introl J)))
as(q & I & (_ & Field) & _).
rewrite Name in Field;injection Field as Addr.
assert(r=q).
{ symmetry;refine(unchanged_row_header_identity origin z hp h r q
(fresh_instance_is_reusable origin hp r R)
(fresh_instance_is_reusable z h q(Ready q I))(eq_sym Addr) _).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Keep q I b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(source_forall2_left _ _ _ Rows account_index_table ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Field) & _).
change(gas_cell z bs 72=panSem.Word(table_address q))in Field.
rewrite Slot,Field in Name by lia;injection Name as Addr.
assert(r=q).
{ refine(unchanged_row_header_identity z sys h hp q r
(fresh_instance_is_reusable z h q(Ready q I))
R (eq_sym Addr) _).
intros a C;exact(Keep q I _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exact(Prev h q (fresh_instance_is_reusable z h q(Ready q I)) Field b len Seg Early).
Qed.

Lemma account_snapshot_segments {F}(z t:state 64 F)bs tx h rows:
List.Forall2(represents_block_row z bs)(block_rows++[account_index_table])rows ->
(forall r,List.In r rows ->instance_ready z h r) ->
account_snapshot z t bs tx ->
forall hp old,List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready t hp r) ->forall r,List.In r old ->
forall b k,instance_segments r b k ->w2n b<w2n tx ->
exists r0,List.In r0 rows /\instance_segments r0 b k.
Proof.
intros Rows Ready (Snap & Mark) hp old Final End r I b k Seg Early.
destruct(forall2_in_right _ _ _ _ Final I)as(spec & J & (_ & Slot) & _).
destruct(source_forall2_left _ _ _ Rows spec J)as(q & Q & (_ & Name) & _).
apply in_app_or in J as[J|[<-|[]]].
- destruct(Snap spec J z h q (Ready q Q) Name (fun _ _ _ _ _=>eq_refl))as(Same & Keep).
rewrite Slot in Same;injection Same as E.
assert(r=q).
{ refine(unchanged_row_header_identity z t h hp q r(fresh_instance_is_reusable z h q(Ready q Q))
(fresh_instance_is_reusable t hp r(End r I)) E _).
intros a C;exact(Keep _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exists q;auto.
- refine(Mark (fun c len=>exists r0,List.In r0 rows /\instance_segments r0 c len)
_ hp r(fresh_instance_is_reusable t hp r(End r I))Slot b k Seg Early).
intros ht u U Bind c len Piece _.
change(gas_cell z bs 72=panSem.Word(table_address q))in Name.
rewrite Name in Bind;injection Bind as Addr.
assert(q=u)by exact(reusable_address_unique z h ht q u
(fresh_instance_is_reusable z h q(Ready q Q)) U Addr).
subst u;exists q;auto.
Qed.
End QID.

Module QoO.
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

Import QcA Qa3 QqH Qa2 QTg Qsf QID QgM QN Qar QaX.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition target_clear (sys:S) bs tx arr q :=
(forall c len,instance_segments q c len ->
w2n bs+80<=w2n c /\24<=len /\w2n c+len<=w2n tx) /\
apart_from(merge_gap bs arr)q /\
(exists w prev,live_cache sys w prev /\apart_from(instance_segments prev)q) /\
(forall u,account_snapshot sys u bs tx ->
forall hp old,List.Forall2(represents_block_row u bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready u hp r) ->
forall r,List.In r old ->apart_from(instance_segments r)q).

Theorem saved_target_clear (z sys:S) h oldOwn bs oldTx arr previous prior tx w prev q:
top_state z h oldOwn bs oldTx arr previous prior ->
oldOwn (n2w 88:word 64)(w2n bs+80-88) ->
live_cache sys w prev ->(forall b k,upper_cache bs prev b k ->oldOwn b k) ->
w2n h<=w2n tx ->account_snapshot z sys bs tx ->
List.In q prior ->instance_ready z h q ->target_clear sys bs tx arr q.
Proof.
intros Top Prefix Live More End Seed I R.
pose proof Top as(_ & _ & _ & _ & _ & Rows & _ & Ready & _ & _ & Gap & _).
pose proof(old_or_fresh_apart z h oldOwn bs oldTx arr previous prior q Top I R)as Away.
assert(Span:forall c len,instance_segments q c len ->
w2n bs+80<=w2n c /\24<=len /\w2n c+len<=w2n tx).
{ intros c len Seg;destruct R as(Base & _ & Stride & Contents).
destruct(table_contents_segments z h _ _ _ _ Contents Base Stride c len Seg)as(Beg & Size & Fit).
destruct(Away _ _ c len (or_intror(or_introl Prefix)) Seg)as[A|B];
change(w2n(n2w 88:word 64))with 88 in *;lia. }
split;[exact Span|split;[exact(Gap q(in_or_app _ _ _(or_intror I)))|split]].
- exists w,prev;split;[exact Live|].
intros b k c len Piece Seg.
destruct(N.lt_ge_cases (w2n bs)(w2n b+k))as[High|Low].
+ exact(Away b k c len (or_intror(or_introl(More b k(conj Piece High)))) Seg).
+ left;pose proof(proj1(Span c len Seg));lia.
- intros u Step hp old O D r J b k c len Piece Seg.
apply(Away b k c len);[|exact Seg].
destruct(N.lt_ge_cases (w2n b)(w2n tx))as[Early|Late];[|left;lia].
right;right;exact(account_snapshot_segments z u bs tx h previous Rows Ready
(account_snapshot_trans z sys u bs tx Seed Step) hp old O D r J b k Piece Early).
Qed.
End QoO.

Module Qdv9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qdp QdH QT QHA QU QQ Qx3 Qxy QoO QgM QN QKm Qar Qaz Qh5 Qad Qgz QbW.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section PriorInner.
Context (sys:S)(bs pl rows count bo arr tx log buf:word 64)(extra:word 64->N->Prop)(q:table_instance).
Local Abbreviation extended := (fun b len=>extra b len \/instance_segments q b len).

Lemma target_mark_layout (s:S):
target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->
transaction_fields_after_record s tx ->
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->
ordinary_mark_layout bs pl rows count bo arr tx log buf extended s.
Proof.
intros (Span & _ & _ & Block) Snap Tx (Active & Bounds & Apart).
split;[exact Active|split].
- intros hp Ptr b len [E|Seg];[exact(Bounds hp Ptr b len E)|].
pose proof Active as(h0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Range).
destruct Active as(h & old & fresh & H & _ & _ & _ & Fit & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj1(Range bs 80 (or_introl(or_introl(conj eq_refl eq_refl)))))as Low.
destruct(Span b len Seg)as(L & K & F);lia.
- intros hp old fresh Ptr Rows Fresh Group item I b len c k [E|Seg] Piece.
+ exact(Apart hp old fresh Ptr Rows Fresh Group item I b len c k E Piece).
+ apply in_app_or in I as[J|J].
* assert(Ready:forall r,List.In r old ->instance_ready s hp r)
by(intros r R;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl R))))).
destruct(Block s Snap hp old Rows Ready item J c k b len Piece Seg)as[A|A];[now right|now left].
* destruct(forall2_in_right _ _ _ _ Fresh J)as(spec & Member & (_ & Slot) & _).
pose proof(Tx spec (table_address item) Member Slot)as Low.
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror J))))as Ready.
pose proof(reusable_segment_above_address s hp item c k
(fresh_instance_is_reusable s hp item Ready) Piece)as Above.
left;pose proof(Span b len Seg);lia.
Qed.


Context (cell directory:word 64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).






End PriorInner.
End Qdv9.

Module Qa9c.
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
Import QfB QbF QdH Qk9 QT QU Qap Qak QQ Qcb Qx3 Q0m QTe QUz QJY Qn5 Qxy Qab Qai QJ Qac QoO QfS Qdv9 QgM Qeu Qfx Qaa QN Qam Qar QG Qaz Qh5 Qgz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import lemmas.

Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem target_ext_code sys q input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->transaction_fields_after_record s tx ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
owns_kept(instance_segments q)s t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Clear Snap Floor Run Time.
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
set(extra:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr).
set(wide:=fun b len=>extra b len \/instance_segments q b len).
pose proof(target_mark_layout sys bs pl rows n bo arr tx log buf extra q s Clear Snap Floor Tables)as Full.
pose proof Clear as(Span & Gap & _).
assert(Q:query_owned wide addr).
{ destruct(allocated_sender_query (high_account_regions bs pl rows n bo arr tx log buf) addr Al Fit)as(F & Covered).
split;[exact F|]. intros x X;destruct(Covered x X)as(b0 & len & R & C).
exists b0,len;exact(conj(or_introl R)C). }
destruct(ordinary_account_return input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
wide nib addr a D (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) Account)
Name ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(intros b0 len [[[_ Hi]|[-> ->]]|Seg];try pose proof(Span b0 len Seg);split;lia) Cell Buf ltac:(lia) U P
Full
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) Q eq_refl Get TimeMid)as(Layout & Catalog & Keep).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
pose proof(reached_trans _ _ _ _ _ _ Site CodeSite)as Hit.
destruct(output_storage_key_binding input ctxt s0 k out code_body code_entry D Out Hit)as(block & NameB & KeyB).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals code_entry)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in NameB;injection NameB as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out code_body code_entry _ _ D Out Hit Bs KeyB)as Ord.
assert(Own:wide (block_key_address bs) 64)by(left;left;split;[apply active_key_region|lia]).
destruct(ordinary_code_lookup bs pl rows n bo arr tx log buf wide code_entry post v
(path_mapped _ _ _ _ Mo Hit) Layout Own KeyB ltac:(lia) ltac:(lia) CodeRun)as(_ & Words).
intros c len x Seg CellX.
change(memory(state_frame t)x=memory s x);rewrite Final.
refine(eq_trans (Words c len x (or_intror Seg) CellX _) (Keep c len x (or_intror Seg) CellX)).
destruct(Gap (block_key_address bs) (receipt_region_size (block_key_address bs) arr) c len
(conj eq_refl eq_refl) Seg);unfold receipt_region_size in *;unfold contained_word in CellX;lia.
Qed.
End Qa9c.

Module QcDj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbG Qa3 Qas QdH QY QT QU QZ QbT Qbyw QQ Qa2 Qx3 Qbd QbK QwI Qajm QuF QgM QaH QN Qam Qar QaJ Qad Qbe QaR Qb0 QbW Qdq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma admission_set_snapshot (s t:state 64 F) (in_block:bool) row tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros ((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:reusable_instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact(fresh_instance_is_reusable s hp r R)|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len [B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,query_words key(record_key_size row)a ->exists b len,combined b len /\contained_word b len a)
by(intros a Q;destruct(Covered a Q)as(b & len & E & C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. pose proof Unique as ND;rewrite ListEq in Unique,Full.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Live:truncate_row s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(reusable_address_unique s hp hp item br Ready (proj1 Rb));
pose proof(proj2 Sb);change(gas_cell s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
assert(E:item=r)by(apply(reusable_address_unique s hp hp item r Ready (proj1 Tr));congruence).
now subst item. }
destruct(linked_ordered_insertion s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,combined b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall q,List.In q(old++fresh) ->q<>item ->
forall b len x,instance_segments q b len ->contained_word b len x ->memory t x=memory s x).
{ intros q I NE b len x Seg C;apply(Keep b len x);[|exact C]. right;exists q;split;[|exact Seg].
rewrite ListEq,in_app_iff in I;apply in_or_app;destruct I as[I|[Eq|I]];congruence ||auto. }
assert(Ready:forall q,List.In q(old++fresh) ->reusable_instance_ready s hp q).
{ intros q I;rewrite ListEq in I;exact(proj1(proj1 Full q I)). }
assert(End:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Slots:forall i,i<=72 ->gas_cell t bs i=gas_cell s bs i).
{ intros i Low;unfold gas_cell;apply(W bs 80);[left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
destruct in_block.
- specialize(BlockOnly eq_refl);subst row;unfold owner in Slot.
change(gas_cell s bs 72=Word tab)in Slot.
assert(SlotI:gas_cell s bs 72=Word(table_address item))by congruence.
split.
+ refine(block_snapshot_kept s t bs tx hp old fresh [] Block Tx Ready _ End _).
* now rewrite app_nil_r.
* intros b len x [(-> & ->)|[(-> & ->)|(q & I & Ne & _ & Seg)]] Cell.
-- exact(W bs 80 x (or_introl(or_introl(or_introl(conj eq_refl eq_refl))))Cell).
-- exact(W tx 72 x (or_introl(or_intror(conj eq_refl eq_refl)))Cell).
-- refine(Peer q I _ b len x Seg Cell).
intro Eq;subst q;apply Ne;change(table_address item=theWord(gas_cell s bs 72));now rewrite SlotI.
+ refine(mark_step_growth s t bs tx hp stop item (replace_arrays item a) (proj1 Live) SlotI (proj1 New) _ ltac:(lia) eq_refl Origin).
rewrite Slots by lia;exact SlotI.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(kept_account_snapshot s t bs tx hp old D B Block Slots _).
intros q I;assert(J:List.In q(old++fresh))by(apply in_or_app;auto).
split;[exact(Ready q J)|];refine(Peer q J _).
intro Eq;subst q.
unfold specs in Member.
destruct(row_binding_member _ _ _ _ _ Tx Member)as(xs & r & ys & EF & ((_ & Sl) & _)).
assert(Ir:List.In r fresh)by(rewrite EF;apply in_elt).
assert(E:item=r)by(apply(reusable_address_unique s hp hp item r (proj1 Live)(Ready r(in_or_app _ _ _(or_intror Ir))));unfold owner in Slot;congruence).
subst r;rewrite map_app,EF,map_app in ND;cbn[map]in ND.
rewrite app_assoc in ND;apply(List.NoDup_remove_2 _ _ _ ND);apply in_or_app;left;apply in_or_app;left;apply in_map;exact I.
Qed.
End OrdinaryMarks.
End QcDj.

Module QcXX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdp QfB QiF QcXL QbG QbF Qas QdH Qk9 QZ7 QY QT QU QZ Qak QQ Qa8 Qx3 QTe QUz QJY Qn5 Qab QJ Qac QcDj Qajm QgM Qaa QN Qam Qar QG Qaz QaJ Qad Qbe QaR QbW Qdq.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Local Abbreviation body:=(function_body guestFn_get_code).

Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (ordinary_mark_layout bs pl rows n bo arr tx log buf extra (F:=F)).
Local Abbreviation addr:=(block_key_address bs).
Lemma code_mark_snapshot (s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
caller_table_links s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Bound Addr Run Links.
pose proof Layout as((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Le:layout en)by(change(layout(state_frame en));rewrite Entry;exact Layout).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,extra b len /\contained_word b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }

refine(account_snapshot_frame s fin t bs tx Exit
(account_snapshot_trans s en fin bs tx (account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _)).
exact(admission_set_snapshot bs pl rows n bo arr tx log buf extra en fin false row (table_address item) addr (n2w 1) rv
Le (caller_table_links_frame s en Entry Links) ltac:(intro E;discriminate E) Member Se Me T K V Fit Query Body).
Qed.

Lemma scratch_account_snapshot (s t:state 64 F):
layout s ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n addr)52 ->
account_snapshot s t bs tx.
Proof.
intros((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _ & Gr & _) & _) Low Bound D B Around.
refine(kept_account_snapshot s t bs tx hp old D B Bl _ _).
- intros i J;unfold gas_cell;apply Around;left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r I;destruct(proj1 Gr r(in_or_app _ _ _(or_introl I)))as(Fresh & Away).
split;[exact(fresh_instance_is_reusable s hp r Fresh)|].
intros b len x Seg Cell;apply Around.
destruct(Away addr 64 b len (QfB.active_key_region _ _ _ _ _ _ _ _ _) Seg)as[L|R];unfold contained_word in Cell;lia.
Qed.

Theorem code_lookup_snapshot (s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->

caller_table_links s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Key Low Bound Run Links.
destruct(get_code_storage_key_transition s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- exact(scratch_account_snapshot s t Layout Low Bound Dom Byte (fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- pose proof(ordinary_key_scratch_layout s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
destruct(ordinary_code_mark bs pl rows n bo arr tx log buf extra u mid (path_mapped _ _ _ _ M At) Lu Own Bound K Mark)as(Lm & _).
refine(account_snapshot_trans s u t bs tx (scratch_account_snapshot s u Layout Low Bound Dom Byte Around)
(account_snapshot_trans u mid t bs tx _
(scratch_account_snapshot mid t Lm Low Bound Df Bf (fun a _=>f_equal(fun m=>m a)(f_equal fst Final))))).
apply(code_mark_snapshot u mid (path_mapped _ _ _ _ M At) Lu Own Bound K Mark).
pose proof Layout as((h & _ & _ & H & _) & _).
assert(Hu:heap_ptr_at u h)by(unfold heap_ptr_at;now rewrite Gl).
refine(scratch_caller_links s u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) (proj1 Layout) Low Bound
(ex_intro _ h(ex_intro _ h(conj H(conj Hu(N.le_refl _))))) Dom Byte _ _ (fun h0 x _ _ _=>Around x) Links);now rewrite Gl.
Qed.
End Code.
Theorem admission_get_code_snapshot input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->

caller_table_links s ->account_snapshot s t bs tx.
Proof.
intros regions D start Out Site Cell Buf Early End Layout Scan Run Links.
destruct(output_storage_key_binding input ctxt s0 k out body s D Out Site)as(block & Name & Key).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in Name;injection Name as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
refine(code_lookup_snapshot bs pl rows n bo arr tx log buf regions s t rv
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) Layout _ Key ltac:(lia) ltac:(lia) Run Links).
left;split;[apply active_key_region|lia].
Qed.
End QcXX.

Module Qdwa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaFB QdH Qas Qpw Qaw Qcm Qar Qdp QjZ Qbe QbT Qbd QaR Qa2 QaJ Qa3 Qaz QY QU Qac QaD QN QT QJ Qaf QQ QG Qad QbG Qam.

Local Opaque evaluate guest_table guestAst.

Import QayY Qb6 Qhw QaA Qb8 Qnj Qdl Qrd QbW QeL Qfk Qhj QaR QaG Qxy Qws QbJ Qcq QaX Qbj Qae QZ.


Import Qx3 QcjS Qdq.

Import Qgz QyN Qgo Qb0.
Import QiF QcDj QgM.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Lyt := (ordinary_mark_layout bs pl rows count bo arr tx log buf extra).
Lemma snapshot_record_mark (s t:state 64 F) addr ret :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr [Fit Query] Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
refine(account_snapshot_frame s fin t bs tx Exit
(account_snapshot_trans s ent fin bs tx (account_snapshot_frame s s ent bs tx En (account_snapshot_start s bs tx)) _)).
exact(admission_set_snapshot bs pl rows count bo arr tx log buf extra ent fin true account_index_table (table_address item) addr (n2w 1) v
L Le (fun _=>eq_refl) In SlotE Me T K V Fit Query Body).
Qed.
Lemma snapshot_transaction_mark (s t:state 64 F) addr :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr [Fit Query] Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
refine(account_snapshot_frame s fin t bs tx Exit
(account_snapshot_trans s ent fin bs tx (account_snapshot_frame s s ent bs tx En (account_snapshot_start s bs tx)) _)).
exact(admission_set_snapshot bs pl rows count bo arr tx log buf extra ent fin false row (table_address item) addr (n2w 1) v
L Le (ltac:(intro E;discriminate E)) In SlotE Me T K V Fit Query Body).
Qed.
End OrdinaryMarks.
End Qdwa.

Module QcDk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters SourceSemantics.
Import alignment.
Import QiF QaCp Qas QdH QT Qah QU Qap Qak QQ Qcb Qx3 QB9 Qxy QayY Qab Qai Qaf QJ Qac Qdwa QaQh QgM Qaa QN QG Qaz Qdq Qe3 Qff Qhe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Theorem admission_optional_snapshot input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links t /\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Lyt:=ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
set(scan:=fun x:state 64 HostMemory.HostMemory=>withdrawal_scan_catalog x bs pl rows n bo arr tx log buf cell directory floor).
refine(owned_catalog_optional_observer extra (fun u=>Lyt u /\scan u /\caller_table_links u /\account_snapshot s u bs tx)
_ _ _ s t addr rv Ms (conj L(conj C(conj Links(account_snapshot_start s bs tx)))) Q Addr _ Run).
- intros u v Frame (Lu & Cu & W & Snap);split.
+ change(Lyt(state_frame v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(caller_table_links_frame u v Frame W)(account_snapshot_frame s u v bs tx Frame Snap)).
- intros u v key Mu (Lu & Cu & W & Snap) Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(admission_transaction_mark bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark)
(account_snapshot_trans s u v bs tx Snap(snapshot_transaction_mark bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark))))).
- intros u v key r Mu (Lu & Cu & W & Snap) Covered K Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(admission_record_mark bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark)
(account_snapshot_trans s u v bs tx Snap(snapshot_record_mark bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark))))).
- intros u v r Here (Lu & Cu & Live & Snap) Body Time.
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib. }
destruct(admission_witness_links input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D (reached_trans _ _ _ _ _ _ At Here) Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv & Cv & W).
refine(conj Lv(conj Cv(conj(W Live)(account_snapshot_trans s u v bs tx Snap _)))).
pose proof(proj1 Lu)as(hp & old & fresh & Ptr & _ & Hi & _).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(active_account_band u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp (proj1 Lu) Ptr
ltac:(change(2701132496<=w2n bs)in SB;lia) Dom Byte _).
intros x Low End;apply(witness_word_kept u v x r (path_code _ _ (proj1 Ms) _ _ Here));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v hp nib x lower r D (reached_trans _ _ _ _ _ _ At Here)
Ptr Hi End Nu ltac:(lia) ltac:(lia) U P Body ltac:(lia)).
Qed.
End QcDk.

Module QcDl.
Import QaQh QcDk QgM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import extra.
Import panLang.
Import QB9 Qn6 Qmw Qeu Qbk QwG Qav QT Qfx QaA QbF QbQ.
Local Abbreviation account := (function_body guestFn_get_account).

Import QaCp QiF Qdq.
Theorem admission_account_snapshot input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links t /\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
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
destruct(admission_optional_snapshot input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce (caller_table_links_frame s en eq_refl Links) Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved & Snap).
pose proof(caller_table_links_frame z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Transition: Layout mid /\Catalog mid bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links mid /\account_snapshot b mid bs tx).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj Lb(conj Cb(conj LbLinks(account_snapshot_start b bs tx))))].
assert(E:reached QG.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M E) Group Cb Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)as(Gm & Cm).
split;[exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top (proj1 Span) Dom Byte (fun a _ H=>Keep a H))|split;[exact Cm|]].

split.
2:{ exact(active_account_rows b mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp Group Hp
ltac:(change(2701132496<=w2n bs)in SB;lia) Dom Byte (fun a _=>Keep a)). }
refine(older_caller_links b mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Group Gm hp top Hp Top
(proj1 Span) Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold heap_ptr_at in Hh;rewrite Hp in Hh;injection Hh as <-;exact(Keep x Hx). }
destruct Transition as(Lm & Cm & W & More);destruct(Frame mid t Result(conj Lm Cm))as(Lt & Ct).
refine(conj Lt(conj Ct(conj(caller_table_links_frame mid t Result W)_))).
exact(account_snapshot_frame s mid t bs tx Result
(account_snapshot_trans s b mid bs tx
(account_snapshot_frame s z b bs tx eq_refl
(account_snapshot_trans s en z bs tx (account_snapshot_frame s s en bs tx eq_refl(account_snapshot_start s bs tx)) Snap)) More)).
Qed.
End QcDl.

Module QaQi.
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
Import QbJ QbsQ Qcoa QiF QbF Qas QdH QT QU Qap Qak QQ Qcb Qx3 QUz QJY Qab Qai QJ Qeu Qfx Qaa QN Qam QG Qaz Qad Qdq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import lemmas.

Local Abbreviation code_body := (function_body guestFn_get_code).

 
Lemma history_recipient_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf addr:
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Group Low Bound.
destruct(high_account_layout s bs pl rows n bo arr tx log buf Group)as(_ & Size & Apart).
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & _).
assert(Lo:88<=w2n addr)by(unfold sourceBase in Low;lia).
split;[exact Group|split].
- intros hp H b len [Owned|[-> ->]];[exact(Size hp H b len Owned)|].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;lia.
- intros hp os fs H Bl Tr G q I b len c k [Owned|[-> ->]] Seg.
+ exact(Apart hp os fs H Bl Tr G q I b len c k Owned Seg).
+ destruct(proj2(proj1 G q I)(n2w 88)(w2n bs+80-88)c k
ltac:(left;do 5 right;split;reflexivity) Seg)as[L|R];change(w2n(n2w 88:word 64))with 88 in *;unfold segment_apart;lia.
Qed.

Theorem history_layout_ext_links input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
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
set(extra:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr).
destruct(admission_account_links input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) Account)
Name ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(intros b0 len [[_ Hi]|[-> ->]];split;lia) Cell Buf ltac:(lia) U P
Tables
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (caller_table_links_frame s account_entry eq_refl Seen)
(allocated_sender_query _ addr Al Fit) eq_refl Get TimeMid)as(Layout & Catalog & Links).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
apply(caller_table_links_frame post t Final).
exact(admission_get_code_links input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out (reached_trans _ _ _ _ _ _ Site CodeSite) Cell Buf Key Arr Layout (withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog) CodeRun
(caller_table_links_frame mid code_entry eq_refl Links)).
Qed.

Theorem history_ext_links input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links t.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(history_layout_ext_links input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site (history_recipient_layout s bs pl rows n bo arr tx log buf addr Tables Lo Near)
Scan Bound Name ltac:(lia) ltac:(lia) Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Seen Run Time).
Qed.
End QaQi.

Module Qa4U.
Import QcXX QcDl QaQi QgM.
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
Import QbJ QbsQ Qcoa QiF QbF Qas QdH QT QU Qap Qak QQ Qcb Qx3 QUz QJY Qab Qai QJ Qeu Qfx Qaa QN Qam QG Qaz Qad Qdq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import lemmas.

Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem history_layout_ext_snapshot input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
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
set(extra:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr).
destruct(admission_account_snapshot input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) Account)
Name ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(intros b0 len [[_ Hi]|[-> ->]];split;lia) Cell Buf ltac:(lia) U P
Tables
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (caller_table_links_frame s account_entry eq_refl Seen)
(allocated_sender_query _ addr Al Fit) eq_refl Get TimeMid)as(Layout & Catalog & Links & Snap).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
refine(account_snapshot_frame s post t bs tx Final
(account_snapshot_trans s code_entry post bs tx
(account_snapshot_frame s mid code_entry bs tx eq_refl
(account_snapshot_trans s account_entry mid bs tx
(account_snapshot_frame s s account_entry bs tx eq_refl(account_snapshot_start s bs tx)) Snap)) _)).
exact(admission_get_code_snapshot input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out (reached_trans _ _ _ _ _ _ Site CodeSite) Cell Buf Key Arr Layout (withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog) CodeRun
(caller_table_links_frame mid code_entry eq_refl Links)).
Qed.

Theorem history_ext_snapshot input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(history_layout_ext_snapshot input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site (history_recipient_layout s bs pl rows n bo arr tx log buf addr Tables Lo Near)
Scan Bound Name ltac:(lia) ltac:(lia) Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Seen Run Time).
Qed.
End Qa4U.

Module Qcoh.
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
Import Qaw Qas Q8f Qx3 QUz QJY Qcm Qam Qad QbW.
Open Scope N_scope.

 
Lemma history_owned_recipient {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns addr:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
(exists b len,owns b len /\w2n b<=w2n addr /\w2n addr+24<=w2n b+len) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Cover Group (b & len & Own & L & R).
pose proof(message_group_block_rows s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Group)as G.
destruct(high_account_layout s bs pl rows n bo arr tx log buf G)as(_ & Size & Apart).
destruct Group as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _ & Rows & _ & Bounds).
destruct(Bounds b len Own)as(Lo & _ & Hi).
split;[exact G|split].
- intros hp H c k [Owned|[-> ->]];[exact(Size hp H c k Owned)|].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;lia.
- intros hp os fs H Bl Tr Gr q I c k x y [Owned|[-> ->]] Seg.
+ exact(Apart hp os fs H Bl Tr Gr q I c k x y Owned Seg).
+ assert(E:old=os).
{ refine(bound_instance_list_unique s h hp bs _ old os B Bl _ _);intros r J.
- exact(proj1(proj1 Rows r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl J)))))).
- exact(proj1(proj1 Gr r (in_or_app _ _ _ (or_introl J)))). }
assert(Fs:fresh=fs).
{ refine(bound_instance_list_unique s h hp tx _ fresh fs T Tr _ _);intros r J.
- exact(proj1(proj1 Rows r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror J)))))).
- exact(proj1(proj1 Gr r (in_or_app _ _ _ (or_intror J)))). }
subst os fs.
destruct(proj2(proj1 Rows q (in_or_app _ _ _ (or_introl I))) b len x y Own Seg)as[A|A];unfold segment_apart;lia.
Qed.
End Qcoh.

Module QbzS.
Import HostMemory.
Import Qa9c QoO Qh5 Qar QXx.
Import QgM Qa4U.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QiF QbF Qas QT QU QNP Qahi Qbl Qap Qak QQ Qa7 Qpx Qxy Qab Qai Qe2 QajU QJ QaY Qac QaQi Qcoh Qaa QN QG QuJ Qaz Qa0y Qdq Qpw.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).

Definition target_step (sys s t:state 64 HostMemory.HostMemory) bs tx arr :=
account_snapshot s t bs tx /\
(account_snapshot sys s bs tx ->forall q,target_clear sys bs tx arr q ->owns_kept(instance_segments q)s t).

Lemma target_step_trans sys s u t bs tx arr:
target_step sys s u bs tx arr ->target_step sys u t bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros (A & L)(B & R);split;[exact(account_snapshot_trans s u t bs tx A B)|].
intros Seed q Clear b len x Seg Cell.
exact(eq_trans(R (account_snapshot_trans sys s u bs tx Seed A) q Clear b len x Seg Cell)
(L Seed q Clear b len x Seg Cell)).
Qed.

Lemma target_step_frame sys s u t bs tx arr:
state_frame t=state_frame u ->target_step sys s u bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros E (Snap & Carry);split;[exact(account_snapshot_frame s u t bs tx E Snap)|].
intros Seed q Clear b len x Seg Cell.
change(memory(state_frame t)x=memory s x);rewrite E;exact(Carry Seed q Clear b len x Seg Cell).
Qed.

Lemma target_step_earlier sys s t bs tx arr:
88<=w2n bs ->account_snapshot s t bs tx ->prior_segment_frame s t tx ->target_step sys s t bs tx arr.
Proof.
intros Low Snap Prior;split;[exact Snap|].
intros Seed q Clear b len x Seg Cell.
destruct(proj1 Clear b len Seg)as(L & Size & End).
exact(Prior b len x ltac:(lia) Size End Cell).
Qed.

Theorem history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=add_interval base key stop in
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
w2n bs<=w2n key ->caller_table_links warmed ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\
evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\clock fin=clock last /\
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post /\
caller_table_links post /\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(reached_trans _ _ _ _ _ _ At Entry) Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Active (reached_trans _ _ _ _ _ _ At Entry)))as Hit.
destruct(output_nibble_order input ctxt s0 k out ext ex D Out Hit)as(owner & nib & B & Nib & Above).
destruct Before as(Tables & Before).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
assert(Area:exists b len,owns b len /\w2n b<=w2n key /\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(history_owned_recipient ex bs pl rows n bo arr tx log buf msg fence first owns key
(fun b len Own=>or_introl(Cover b len Own)) Tables Area)as Layout.
pose proof(history_layout_ext_links input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
(caller_table_links_frame warmed ex eq_refl Links) Call Cut)as Kept.
pose proof(history_layout_ext_snapshot input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
(caller_table_links_frame warmed ex eq_refl Links) Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
Clear (account_snapshot_frame sys warmed ex bs tx eq_refl Seed)
(proj1(caller_table_links_frame warmed ex eq_refl Links bs tx Bs Ts)) Call Cut). }
exact(account_snapshot_frame warmed ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) bs tx eq_refl
(account_snapshot_trans warmed ex ef bs tx
(account_snapshot_frame warmed warmed ex bs tx eq_refl(account_snapshot_start warmed bs tx)) Snap)). }
2:{ exact(caller_table_links_frame ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Kept). }
exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Done).
Qed.
End QbzS.

Module Qdwb.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qa3 QY QZ QbK Qcm QN Qar QaJ Qad QaX Qgz Qbe QaR Qd1 Qb0 QbW Qdq.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import SourceSemantics Parameters.
Local Opaque evaluate guest_table.
Lemma history_outside_links {F}(s t:state 64 F)bs tx msg fence first owns:
message_tables_owning s bs tx msg fence first owns ->
message_tables_owning t bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros (hp & old & fresh & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BG & TG & _) Area Same Dom Byte Keep Links b u B U.
change(w2n hp<=scratchStart)in Max.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Same).
pose proof H as Ptr;unfold heap_ptr_at in Ptr.
rewrite BG in B;injection B as <-;rewrite TG in U;injection U as <-.
destruct(Links bs tx Bs Ts)as(Order & Fields & hb & q & Pb & Sb & Rb & Wb).
assert(Row:forall base spec r,
(base=tx /\List.In spec tx_rows \/base=bs /\spec=account_index_table) ->
gas_cell s base(record_offset spec)=Word(table_address r) ->truncate_row s hp r ->
truncate_row t hp r).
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
assert(Eq:item=r)by(apply(reusable_address_unique s hp hp item r (fresh_instance_is_reusable s hp item Ready)(proj1 Tr));congruence).
subst item;apply(truncate_row_segments s t hp r Tr Dom Byte).
intros x len a Seg (Lo & Hi).
destruct Ready as(Base & Width & Stride & Contents).
pose proof(table_contents_segments _ _ _ _ _ _ Contents Base Stride x len Seg)as(_ & _ & Cap).
destruct(Apart fence (w2n first-w2n fence) x len Area Seg);apply Keep;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->
gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(transaction_field_floor_frame s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite Ptr in Pr;injection Pr as <-.
exists hp,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r (or_introl(conj eq_refl I))Sr Tr)]].
- unfold heap_ptr_at in Pb;rewrite Ptr in Pb;injection Pb as <-.
exists hp,q;split;[exact Stop|split].
+ destruct Sb as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Keep;[exact Val| |]].
all:rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ exact(conj(Row bs account_index_table q (or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb) Wb).
Qed.
End Qdwb.

Module Qcoi.
Import QXx.
Import QgM Qajm QZ Qbi QbW Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qaw Qas Qbyp QY Qca QaW Qaqd QQ6 QaCG QZ Qaq QQ Qai Qe2 Qaf QajU QJ Qdwb Qcm QN QG Qdq Qpw.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context (owns:word 64->N->Prop).
Hypothesis Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:handler_frame_cells child.
Hypothesis Fr:frame_record child.
Hypothesis Link:gas_cell en child 112=Word msg.

Local Lemma dispatch_link_frame (s t:state 64 F) p res depth:
call_global_check (strlit "heap_ptr")(preserves_key (strlit "heap_ptr") depth)p=true ->
reached dispatch_body en p s ->
message_tables_owning s bs tx msg fence first owns ->
message_tables_owning t bs tx msg fence first owns ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t /\account_snapshot s t bs tx /\prior_segment_frame s t tx.
Proof.
intros Check At G New Run Keep.
pose proof G as(hp & old & fresh & warm & Ptr & A & Hi & _ & _ & _ & MsgEnd & End & _).
pose proof(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound (strlit "heap_ptr") depth) p Check s t _
(path_code _ _ (proj1 M) _ _ At) Run)as EqHeap.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
intro Links.
assert(OutsideWords:forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a).
{ intros a Old Outside.
apply Keep;[exact Old| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
}
split.
- exact(history_outside_links s t bs tx msg fence first owns G New (Cover _ _ (or_intror(conj eq_refl eq_refl))) EqHeap Domain Byte OutsideWords Links).
- split.
2:{ intros b len x L Size Fit Cell.
pose proof G as(h & os & fs & ws & _ & _ & Max & BT & TF & FM & MF & FH & _).
change(w2n h<=scratchStart)in Max;unfold contained_word in Cell;apply OutsideWords;lia. }
pose proof G as(h & os & fs & ws & _ & _ & Max & BT & TF & FM & MF & FH & _ & _ & Bl & _ & _ & Gr & _).
change(w2n h<=scratchStart)in Max.
refine(kept_account_snapshot s t bs tx h os Domain Byte Bl _ _).
+ intros i J;unfold gas_cell;apply OutsideWords;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
+ intros r I;assert(A0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Gr r A0)as(R & Away).
pose proof(fresh_instance_is_reusable s h r R)as Ready.
split;[exact Ready|].
intros b len x Seg Cell.
destruct Ready as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s h _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End0).
destruct(Away fence (w2n first-w2n fence)b len (Cover _ _ (or_intror(conj eq_refl eq_refl))) Seg);
unfold contained_word in Cell;apply OutsideWords;lia.
Qed.
Theorem history_result_links (s t:state 64 F):
reached dispatch_body en delegated_result_tail s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(delegated_result_tail,s)=(None,t) ->
caller_table_links s ->message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\caller_table_links t /\account_snapshot s t bs tx /\prior_segment_frame s t tx.
Proof.
intros At G Bound Run Links.
destruct(delegated_result_catalog_before en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link s t At G Bound Run)as(New & C).
split;[exact New|split;[exact C|]].
refine(dispatch_link_frame s t delegated_result_tail _ 0 ltac:(vm_compute;reflexivity) At G New Run _ Links).
intros a Below Outside Above;refine(delegated_result_away en child msg a (memory s a) M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i [<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.

Theorem history_final_links (start s t:state 64 F) lower rv:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start dispatch_body en ->
reached dispatch_body en after_delegation_test s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links s ->message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\caller_table_links t /\account_snapshot s t bs tx /\prior_segment_frame s t tx.
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time Links.
destruct(final_dispatch_catalog_before en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link start s t lower rv Mapped Base Un Saved AtDispatch At G Bound Run Time)as(New & C).
split;[exact New|split;[exact C|]].
refine(dispatch_link_frame s t after_delegation_test _ 6 ltac:(vm_compute;reflexivity) At G New Run _ Links).
intros a Low Outside _.
exact(final_dispatch_heap_word start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia)) Run Time).
Qed.
End DispatchCatalog.
End Qcoi.

Module QcdQ.
Import QgM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ Qaw QiF QbF Qas QY QT Qca QiI QU QQ6 Qav Qbl Qap Qaq Qak QaD QQ Qa7 Qab Qai QbA Qh0 Qe2 QWB QJ QaY Qac Qcog QbzS Qcoi Qcm Qaa QN QG Qaz QaHR Qdq Qpw.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem history_suffix_links input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_dispatch_recipient_code post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
frame_record child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
gas_cell dispatch child 112=Word msg ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return rv),ended) ->state_frame ended=state_frame resumed ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
has_word post(strlit "msg")msg ->message_warm_handle post child msg ->
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot post msg 152 first ->message_tables_owning post bs tx msg fence first base ->caller_table_links post ->
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome false rv,resumed) ->
caller_table_links ended /\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(history_copy_links post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base
CoverBase (path_mapped _ _ _ _ Md Post) Name Fr Handle Group BoundPost First TablesPost Live TailPost)
as(gate & last & Gate & Exit & Guard & Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(reached_return_time _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached dispatch_body dispatch after_delegation_test s ->
message_tables_owning s bs tx msg fence first base ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),last) ->
caller_table_links s ->target_step sys post s bs tx arr ->caller_table_links ended /\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(history_final_links dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)
as(_ & _ & Kept & Step & Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr (eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap (target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(caller_table_links_frame last ended (eq_trans Return Exit) Kept). }
destruct Cases as[((At & Eval) & WarmGate & Catalog & L & SkipSnap & SkipKeep)|
(end_arm & key & stop & warmed & fin & Warmed & WarmRun & ArmFrame & Address & Al & Low & Room & WarmTables & Before & Good & WarmSnap & WarmKeep & AfterArm & Eval)].
- exact(Observe gate (reached_trans _ _ _ _ _ _ AtGate At) WarmGate Catalog Eval L (target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(reached_trans _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(reached_return_time _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase (conj WarmTables Before) Address Al Room Low Good WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & Links & ExtSnap).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=add_interval base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(history_result_links dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own)) Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables & AfterCatalog & Held & ResultSnap & ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame
(target_step_trans sys post warmed tail bs tx arr (target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep)
(target_step_trans sys warmed done_ tail bs tx arr ExtSnap
(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm (reached_trans _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(caller_table_links_frame tail end_arm Frame Held)|exact EndSnap].
+ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame.
exact(narrow_message_tables tail bs tx msg fence first owns base Cover AfterTables).
+ exact(withdrawal_catalog_before_same_frame tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End QcdQ.

Module QcXY.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbyo Qxy Qbvc Qpw QI1 QdH Qaw Qa7 QNB Qe2 Q8f Qas Qaz QbF Qak Qap Qeu Qfx Qac Qai QaA QN QT Qaf QJ QU QQ QG Qab Qaa.
Import Qa0y QcDd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).

 
Theorem system_owned_catalog_ext_code_before_local input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
(forall a,dispatch_recipient_word dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mid:Catalog mid).
{ apply(system_owned_catalog_account_before input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia) D Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(output_active_catalog_get_code_before input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out (reached_trans _ _ _ _ _ _ Sys CodeSite) Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(dispatch_ext_code_words_local input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime (proj1 C) Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(withdrawal_catalog_before_same_frame post t bs pl rows count bo arr tx log buf cell directory floor ceiling
(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QcXY.

Module Qdwc.
Import HostMemory.
Import Qa9c QoO Qh5 Qar QXx.
Import QgM Qa4U.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QiF QbF Qas QT QU QNP Qahi Qbl Qap Qak QQ Qa7 Qpx Qxy Qab Qai Qe2 QajU QJ QaY Qac QaQi Qcoh Qaa QN QG QuJ Qaz Qa0y Qdq Qpw.
Import QbzS QcXY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).

 
Theorem history_delegated_links_local input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->lower<=clock fin ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=add_interval base key stop in
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
w2n bs<=w2n key ->caller_table_links warmed ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\
evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\clock fin=clock last /\
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post /\
caller_table_links post /\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(system_owned_catalog_ext_code_before_local input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(reached_trans _ _ _ _ _ _ At Entry) Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Active (reached_trans _ _ _ _ _ _ At Entry)))as Hit.
destruct(output_nibble_order input ctxt s0 k out ext ex D Out Hit)as(owner & nib & B & Nib & Above).
destruct Before as(Tables & Before).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
assert(Area:exists b len,owns b len /\w2n b<=w2n key /\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(history_owned_recipient ex bs pl rows n bo arr tx log buf msg fence first owns key
(fun b len Own=>or_introl(Cover b len Own)) Tables Area)as Layout.
pose proof(history_layout_ext_links input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
(caller_table_links_frame warmed ex eq_refl Links) Call Cut)as Kept.
pose proof(history_layout_ext_snapshot input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
(caller_table_links_frame warmed ex eq_refl Links) Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
Clear (account_snapshot_frame sys warmed ex bs tx eq_refl Seed)
(proj1(caller_table_links_frame warmed ex eq_refl Links bs tx Bs Ts)) Call Cut). }
exact(account_snapshot_frame warmed ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) bs tx eq_refl
(account_snapshot_trans warmed ex ef bs tx
(account_snapshot_frame warmed warmed ex bs tx eq_refl(account_snapshot_start warmed bs tx)) Snap)). }
2:{ exact(caller_table_links_frame ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Kept). }
exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Done).
Qed.
End Qdwc.

Module Qb4N.
Import QgM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ Qaw QiF QbF Qas QY QT Qca QiI QU QQ6 Qav Qbl Qap Qaq Qak QaD QQ Qa7 Qab Qai QbA Qh0 Qe2 QWB QJ QaY Qac Qcog QbzS Qcoi Qcm Qaa QN QG Qaz QaHR Qdq Qpw.
Import QcdQ Qdwc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

 
Theorem history_suffix_links_local input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_dispatch_recipient_code post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->lower<=clock ended ->
frame_record child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
gas_cell dispatch child 112=Word msg ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return rv),ended) ->state_frame ended=state_frame resumed ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
has_word post(strlit "msg")msg ->message_warm_handle post child msg ->
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot post msg 152 first ->message_tables_owning post bs tx msg fence first base ->caller_table_links post ->
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome false rv,resumed) ->
caller_table_links ended /\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(history_copy_links post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base
CoverBase (path_mapped _ _ _ _ Md Post) Name Fr Handle Group BoundPost First TablesPost Live TailPost)
as(gate & last & Gate & Exit & Guard & Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(reached_return_time _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached dispatch_body dispatch after_delegation_test s ->
message_tables_owning s bs tx msg fence first base ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),last) ->
caller_table_links s ->target_step sys post s bs tx arr ->caller_table_links ended /\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(history_final_links dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)
as(_ & _ & Kept & Step & Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr (eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap (target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(caller_table_links_frame last ended (eq_trans Return Exit) Kept). }
destruct Cases as[((At & Eval) & WarmGate & Catalog & L & SkipSnap & SkipKeep)|
(end_arm & key & stop & warmed & fin & Warmed & WarmRun & ArmFrame & Address & Al & Low & Room & WarmTables & Before & Good & WarmSnap & WarmKeep & AfterArm & Eval)].
- exact(Observe gate (reached_trans _ _ _ _ _ _ AtGate At) WarmGate Catalog Eval L (target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(reached_trans _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(reached_return_time _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(history_delegated_links_local input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase (conj WarmTables Before) Address Al Room Low Good WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & Links & ExtSnap).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=add_interval base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(history_result_links dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own)) Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables & AfterCatalog & Held & ResultSnap & ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame
(target_step_trans sys post warmed tail bs tx arr (target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep)
(target_step_trans sys warmed done_ tail bs tx arr ExtSnap
(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm (reached_trans _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(caller_table_links_frame tail end_arm Frame Held)|exact EndSnap].
+ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame.
exact(narrow_message_tables tail bs tx msg fence first owns base Cover AfterTables).
+ exact(withdrawal_catalog_before_same_frame tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End Qb4N.

Module QFX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.

Open Scope N_scope.

Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.

Import Qrw QqP QCk.
Import Qpm Qd6.
Import QUp.
 
Definition timed_transfer_sites {F}(start:state 64 F)(cut:N):=
forall x en r fin ev rec msg,
cut<=clock x ->reached QG.entry_call start process_launch_tail x ->
reached QG.entry_call start prologue en ->state_frame en=state_frame x ->
singleton_root x ev rec ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->prologue_exit r ->cut<=clock fin ->
gas_cell en ev 112=Word msg ->~quiet_transfer en msg ->
transfer_above_cursor en.

Lemma timed_transfer_sites_up {F}(start:state 64 F) low high:low<=high ->timed_transfer_sites start low ->timed_transfer_sites start high.
Proof.
intros Le Sites x en r fin ev rec msg Cut Origin Site Frame Root Fr Floor Gap Run End Time Ptr Busy.
exact(Sites x en r fin ev rec msg ltac:(lia)Origin Site Frame Root Fr Floor Gap Run End ltac:(lia)Ptr Busy).
Qed.
End QFX.

Module Qb4O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ Qyr QaDU QtL QaQ Qbm QaS Qah Qi7 Qai Qc7 Qk3 QY QeQ QJ Qaf QG Qag QQ QN QT Qab QeC Qbn Qad QaC Qae Qak QU.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qbav Qeq Qd3 QaP QaK Qcn QmH.
Import Qa5P Qv5.
Import QaZo Qa65.
Import Qaa Qa1W Qjz Qbd6 Qag4 Qa4t QYB Qca QbA QKw Qbs Qbg Qkw QdI Qep QDZ QYa Qn4 Qa9 Qan QaDU.

Theorem prepared_recipient_key input ctxt s0 k prep depth entry lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
ordinary_open_recipients start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep depth_prepare depth ->memory_globals depth=memory_globals prep ->reached depth_prepare depth deleg_body entry ->
recipient_key_below entry.
Proof.
intros D start U P Cases At Time Step Same Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At Step)as Depth;pose proof(path_mapped _ _ _ _ M Depth)as Md.
destruct(preparation_returned_open start prep (proj1 M) At)as(o & ls & rt & ev & t & arg & Ro & Enter & Run & Eq & _).
assert(T:lower<=clock t)by(now rewrite Eq in Time).
destruct(opened_root_layout input ctxt s0 k o ls rt t ev lower D U P Ro Enter Run T)as(_ & Fr & Ev & _).
assert(Active:active_child prep ev)by(rewrite Eq;exact Ev).
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P At Time Active)as(msg & Message & _).
assert(ActiveDepth:active_child depth ev)by(unfold active_child;rewrite(f_equal snd Same:globals depth=globals prep);exact Active).
assert(Link:gas_cell depth ev 112=panSem.Word msg)by(unfold gas_cell;rewrite(f_equal fst Same:memory depth=memory prep);exact Message).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth ev _ Md Fr);[lia|reflexivity|lia|reflexivity]).
destruct(delegation_requires_authorizations depth entry ev msg Md ActiveDepth Cells Link Visit)as(te & cnt & Env & Count & Pos).
pose proof(prepared_positive_recipient input ctxt s0 k prep depth lower ev msg te cnt D U P Cases At Time Same ActiveDepth Link Env Count Pos)as Words.
pose proof(depth_recipient_seed depth entry ev msg Md ActiveDepth (scalar_frame_access depth ev 112 Md Fr ltac:(lia) eq_refl) Link Visit Words)as Seed.
exact(initialized_recipient_key input ctxt s0 k entry D (reached_trans _ _ _ _ _ _ Depth Visit)Seed).
Qed.
End Qb4O.

Module QbRS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qbvu QbGX Qbvv Q4z QDZ QbVS QbG0 QYa Qn4 QbdK Qaws QbQc Qaw QfB Qas QaQ QG Qaf QJ Qa9 Qdb QT QN QU Qdv Qaz Qan.
Open Scope N_scope.

 
Definition reader_catalogs {F}(en:state 64 F):=forall gate g u,
lreach deleg_body en after_set_for gate ->reached after_set_for gate(bodyof g)u ->
(In g account_mark_names \/ g=strlit "get_code") ->
exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second /\
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u (fun _ _=>False) /\
(g=strlit "get_code" ->forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).

Lemma reader_catalog_registrations {F}(en:state 64 F):
code en=guest_table ->reader_catalogs en ->gate_reader_inputs en /\account_mark_registration en /\code_mark_registration en.
Proof.
intros C Cats.
split.
- intros gate w d Pre Order W D;split.
+ intros g u I At.
destruct(Cats gate g u Pre At(or_introl I))as(w' & d' & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & W' & D' & Layout & _).
unfold has_word in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as <-;injection D' as <-.
eapply layout_query_registration;exact Layout.
+ intros u hp a b At Ptr Pair.
rewrite <-get_code_query_body in At.
destruct(Cats gate (strlit "get_code") u Pre At(or_intror eq_refl))as(w' & d' & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & W' & D' & Layout & Regions).
unfold has_word in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as <-;injection D' as <-.
eapply layout_registered_code_rows;[exact Layout|exact(Regions eq_refl)|exact Ptr|exact Pair].
- split.
+ intros g u I At.
destruct(delegation_reader_after_gate en u _ C At(or_introl(ex_intro _ g(conj I eq_refl))))as(gate & Pre & Sub).
destruct(Cats gate g u Pre Sub(or_introl I))as(w & d & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & _ & _ & Layout & _).
destruct Layout as(h & a & b & X & _ & _ & _ & _ & _ & _ & _ & Scan & _).
exists bs,tx,msg,fence,first,owns;exact(proj1 Scan).
+ intros u At;destruct(delegation_reader_after_gate en u _ C At(or_intror eq_refl))as(gate & Pre & Sub).
rewrite <-get_code_query_body in Sub.
destruct(Cats gate (strlit "get_code") u Pre Sub(or_intror eq_refl))as(w & d & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & _ & _ & Layout & Regions).
destruct Layout as(h & a & b & X & _ & _ & _ & _ & _ & _ & _ & Scan & _).
exists bs,tx,msg,fence,first,owns,64;split;[exact(proj1 Scan)|split;[apply(Regions eq_refl);left;apply active_key_region|lia]].
Qed.

Import Qbr2 QbQe QbCq QahJ QaPR QaE QdI Qbmz QbVM QanJ Qak QQ Qaa.
Import finite_map.
End QbRS.

Module Qa4V.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q99 QahI QLw Qaa1 QaiP Qn4 Qbw Qae2 QUB Qxj Qbp Qad Qae Qlr Qdv QG Qaa Qaf QJ Qan Qa9 Q7F QdR QU Qay Qbc Qdb QxB QzM QP8 QQ QN QT Qab Qav Qak.

Import extra.
Import Qau Qagn QanI QtS QYa.
Import Qcj Qag4 QalT Qhv Qbj Qar Qam Qg5 QaX.
Import QaoV QamA Qaec QXI QaeN Qcc Qjx QeY Qmg Qag Qac QbC Qbg QbP.
Import Qbo Qanm QmH Qnh Qvn Qah Qcn QcO QZ Qb5 QPi Qvk.
Import Qar5 QanJ QafJ QxX Qb0 QGv QY Qcq.
Import Qcae QaxQ Qbm QbX QaV QbH Qe8 Qaj Qjd Qef Qbas Qlr QjT Qcr QaH QdO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ Qyr QaDU QtL QaQ Qbm QaS Qah Qi7 Qai Qc7 Qk3 QY QeQ QJ Qaf QG Qag QQ QN QT Qab QeC Qbn Qad QaC Qae Qak QU.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qbav Qeq Qd3 QaP QaK Qcn QmH.

Import QaZo.
Import Qa1W Qbd6 Qag4 Qa4t QYB Qca QbA QKw Qbs Qbg Qkw Qep Qn4 Qa9 Qan QaDU.

Import Qav QrJ QcU QaZF Qxr Qa65 Qu0 Qa5P QcI Qfe Qa5 QaZ Qv5.
Import Qb4O Qbvv Q4z QbdK Qaws QaPR QaE QdI Qbvu Qaa Qdb QHB Qaw Qas.

Import QMR QbRS Qjz QbyK QbyL QbGX QbCq QahJ QDZ QYa.
Local Opaque evaluate guest_table guestAst.
 
Definition timed_mutation {F}(lower:N):mutation_guard F:=
fun s written claim=>lower<=clock s ->initialized_journal_at s written ->claim.


 
 
Definition timed_reader_catalogs {F}(lower:N)(en:state 64 F):=forall gate g u,
lreach deleg_body en after_set_for gate ->reached after_set_for gate(bodyof g)u ->lower<=clock u ->
(In g account_mark_names \/g=strlit "get_code") ->
exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second /\
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(g=strlit "get_code" ->forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).
Definition timed_warm_registration {F}(lower:N)(en:state 64 F):=forall site u xs b ls rt,
reached deleg_body en site u ->calls_here site(strlit "warm_address")xs ->
QJ.entry_call u(strlit "warm_address")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in lower<=clock e ->
exists hp child warm,heap_ptr_at e hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\gas_cell e child 168=Word(table_address warm) /\
reusable_instance_ready e hp warm /\
(forall gate written second a d,lreach deleg_body en after_set_for gate ->lreach after_set_for gate site u ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
forall row,List.In row [auth_row written a;auth_row second d] ->apart_from(instance_segments row)warm).






 
End Qa4V.

Module QcDm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import extra.
Import list.
Import pan_commonProps.
Import words.
Import alignment.
Import lemmas.
Import Q99 QahI QLw Qaa1 QaiP Qn4 Qae2 QUB Qlr Qdv QG Q7F QdR QxB QzM QP8 Qav Qak Qau Qagn QanI Qcj Qag4 QalT Qg5 QaoV QamA Qaec QXI QaeN Qcc Qjx QeY QbC Qbg QbP Qbo Qanm QmH Qnh Qvn Qah Qcn QcO Qb5 QPi Qvk QanJ QcT QhN QYo QalU Q8V QalG QahJ Qay4 Qart Qabv Qq5 Qjw Qpz Qr9 QaGj Qh8 QbU Qie QmK Qit Qaz QbZ Qb2 QdY Qap QdH QbJ Qd7 QgA QbW QjV Qho Qbd Qdu QiB QdC QbT Qlg QiM Qd2 QrN Qh4 Quo QiX QEU QaG Qby QhU Qdf Qbi Qcw Qa3 Qb8 QjX Qds QgX Q1c Q4Z QxQ QKN Q2k Qhi Q4e QAf Qzt Qhq QoJ Qckk QaDS QtS QxX Qcq Qbj QaX Qam Qhv QU QaA Qae Qad Qxj QQ QGv Qf3 Qb0 Qbw Qa4 QNN QT Qko Qg2 QtD Qag QjT QN Qjd Qaf Qakp Qbe Qa2 QaD QaJ QaR Qai3 QpB Qm2 Qp8 Qdb QQw QbR QcB QhL QaP Qcx Qan Qgg QgU QcX Qay Qbc QgY Qmg Qa9 Qab Qaa QJ QEN QdB Qcr Qfw QaE Qas QZ QO4 Qaw QY Qbp Qbl QcQ QaQ Qavb Qbk QaL2 Qd8 QaRN QYC QaHX QU4 QaN Qsw QDH QL6 QOs QRo Q1h QaH Qef Qar QbK QaN4 QaKC QYa Qac Qaws QaL3 QaQT.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Local Abbreviation publish:=(function_body guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Local Abbreviation code_body:=(function_body guestFn_set_code).
Definition ready_transaction_target {F}(s:state 64 F)(dst:word 64):=
exists hp row,heap_ptr_at s hp /\table_address row=dst /\instance_ready s hp row.
Lemma ready_journal_target {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s h ->heap_ptr_at t top ->
w2n h<=w2n top ->owns log journal_bytes ->List.In spec tx_rows ->
gas_cell s tx(record_offset spec)=Word dst ->ready_transaction_target s dst ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t h log ->
strong_transaction_target t spec dst.
Proof.
intros(hp & os & fs & ws & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _) H T Span Own Member Field (h1 & row & H1 & Addr1 & Rdy) Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as <-.
pose proof(eq_trans(eq_sym Hp)H1)as Equal;injection Equal as <-.
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq & Apart).
assert(q=row)by(apply(reusable_address_unique s hp hp q row Rq(fresh_instance_is_reusable s hp row Rdy));congruence).
subst q.
assert(After:instance_ready t top row).
{ apply(ready_frame s t hp top row Rdy Span Dom Byte).
intros b len a Seg [Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base & Width & Wide & Live).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold segment_apart in Far;lia. }
right;intros p item Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as <-.
assert(item=row)by(apply(reusable_address_unique t top top item row Item(fresh_instance_is_reusable t top row After));congruence).
subst item;exact After.
Qed.
Theorem registered_ready_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
ready_transaction_target s dst ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->reg s ->
evaluate(publish,s)=(Some(panSem.Return rv),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg Ms Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Member Off Slot Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(returning_jset_writer publish s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value (reached_root _ _) Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Jown Nm Dom Byte Write)as Ren.
assert(Strong:strong_transaction_target en spec dst).
{ exact(ready_journal_target s en bs tx msg fence first owns h top spec dst log (proj1 R) Ptr Top (proj1 Span)
Jown Member Slot Ready Dom Byte Write). }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
destruct(registered_transaction_published_set false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base (path_mapped _ _ _ _ Ms Visit) Ren Member Strong Field (proj1 Query)(proj2 Query) T K V Exec)as(_ & RF & Cells).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(state_frame t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
Definition ready_publication_registration {F}(en:state 64 F)written second tx dst key:=
forall hp a d,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
ready_transaction_target en dst /\owned_query 32 owns key /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
creation_journal_names en log /\creation_journal_bounds bs tx log bo arr floor /\w2n log+journal_bytes<=w2n written /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b len,owns b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len.

Theorem ready_publication_preserves_pair {F}(en t:state 64 F)written second tx tab key val rv:
mapped en ->w2n written<=w2n second ->
authorization_tables en written second ->ready_publication_registration en written second tx tab key ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->has_word en(strlit "value")val ->
gas_cell en tx 48=Word tab ->evaluate(publish,en)=(Some(panSem.Return rv),t) ->authorization_tables t written second.
Proof.
intros M Order (hp & a & d & H & A & Cap & Group) Reg Tab Key Val Slot Run.
destruct(Reg hp a d H Group)as(bs & pl & rows & n & bo & arr & log & buf & ws & dir & floor & msg & fence & first
& packet & stop & owns & R & Linked & Owned & Included & Names & Bounds & Before & Cover).
destruct(registered_ready_jset en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns code_row tab key val rv
M Included Names Bounds ltac:(unfold tx_rows;cbn[List.In];tauto) ltac:(cbn;lia) Slot
Linked Owned Tab Key Val R Run)as((Final & _) & Keep).
destruct publish_frontier_checks as(Mark & Pure & No).
destruct Final as(top & os & fs & ws0 & Ptr & Al & Max & _).
assert(Init:allocated_through(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(resuming_marked_heap_floor _ _ _ _ _ (proj1 M) Mark Pure No Init Run Logic.I)as(h & P & Size).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);apply(group_data_frame en t hp top _ _ Group(proj1 Size) D B).
intros row c k cell I Seg In;destruct(Cover row I c k Seg)as(b & len & O & L & U).
apply(Keep b len cell O);destruct In as(Lo & Hi).
- unfold contained_word;lia.
- pose proof(proj1(instance_span en hp row c k (proj1(proj1 Group row I)) Seg))as Low.
destruct I as[<-|[<-|[]]];cbn [auth_row table_address]in Low;lia.
Qed.
Theorem ready_code_updates_preserve_pair {F}(en t:state 64 F)written second tx ptr n hash rv:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
has_word en(strlit "h")hash ->has_word en(strlit "code")ptr ->has_word en(strlit "code_len")n ->
(forall x tab,reached set_code_updates en publish x ->has_word x(strlit "key")hash ->gas_cell x tx 48=Word tab ->
ready_publication_registration x written second tx tab hash) ->
(forall x,reached set_code_updates en(function_body guestFn_get_account)x ->
query_layouts (function_body guestFn_get_account)x written second) ->
(forall x,reached set_code_updates en(function_body guestFn_modify_state_commit)x ->commit_registration x written second) ->
authorization_tables en written second ->evaluate(set_code_updates,en)=(Some(panSem.Return rv),t) ->
authorization_tables t written second.
Proof.
intros M Base Order Ts Hash Code Len Pub Get Commit Pair Run.
refine(placed_code_updates en (fun v=>authorization_tables v written second) tx ptr n hash M _ _ _ _ _ t rv Ts Hash Code Len Run Pair).
- intros x y E;change(authorization_tables (state_frame x) written second ->authorization_tables (state_frame y) written second);now rewrite E.
- intros x(h & a & d & H & A & Cap & _);eauto.
- intros x y h top _ Fr _ Live.
exact(authorization_tables_frame x y written second h top Live (table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr)
(table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr)
(table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi) Order).
- intros x y v tab desc Visit Tab K V Slot Live Ev.
exact(ready_publication_preserves_pair x y written second tx tab hash desc v (path_mapped _ _ _ _ M Visit)Order Live
(Pub x tab Visit K Slot) Tab K V Slot Ev).
- intros b x y v [->| ->] Visit _ Live Ev.
+ exact(returned_getter_pair x y written second v (path_mapped _ _ _ _ M Visit)
(eq_trans(path_base_address _ _ _ _ Visit)Base) Order Live (Get x Visit)Ev).
+ exact(commit_preserves_pair x y written second v (path_mapped _ _ _ _ M Visit)Order Live (Commit x Visit)Ev).
Qed.
Theorem ready_set_code_preserves_pair {F}(start en t:state 64 F)written second tx ptr n r:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start code_body en ->
w2n sponge_frontier<=w2n written ->w2n written<=w2n second ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->has_word en(strlit "code")ptr ->has_word en(strlit "code_len")n ->
(forall u x tab hash,reached code_body en set_code_updates u ->has_word u(strlit "h")hash ->reached set_code_updates u(function_body guestFn_jset)x ->has_word x(strlit "key")hash ->
gas_cell x tx 48=Word tab ->ready_publication_registration x written second tx tab hash) ->
(forall x,reached code_body en(function_body guestFn_get_account)x ->query_layouts (function_body guestFn_get_account)x written second) ->
(forall x,reached code_body en(function_body guestFn_modify_state_commit)x ->commit_registration x written second) ->
authorization_tables en written second ->evaluate(code_body,en)=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros M Base Visit Low Order Ts Code Len Pub Get Commit Pair Run Good.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pair as(hp & a & d & H & A & Cap & G).
destruct(placed_code_hash en t hp n _ _ _ rv Me H Cap Len(reached_set_code_workspace start en M Base Visit)Run)
as(u & fin & At & Hash & Narg & Names & Ptr & Room & Keys & Dom & Byte & Mem & Rest & Back).
assert(Live:authorization_tables u written second).
{ refine(authorization_tables_frame en u written second hp _ Pair H Ptr (aligned_heap_next _ _) ltac:(lia) Dom Byte _ Order).
intros c L U;apply Mem;lia. }
change(authorization_tables(state_frame t) written second);rewrite Back.
refine(ready_code_updates_preserve_pair u fin written second tx ptr n hp rv (path_mapped _ _ _ _ Me At)
(eq_trans(path_base_address _ _ _ _ (reached_trans _ _ _ _ _ _ Visit At))Base) Order _ Hash _ Narg _ _ _ Live Rest).
+ rewrite Keys;[exact Ts|cbn;tauto].
+ unfold has_word;rewrite Names by discriminate;exact Code.
+ intros x tab V K Slot;exact(Pub u x tab hp At Hash V K Slot).
+ intros x V;exact(Get _ (reached_trans _ _ _ _ _ _ At V)).
+ intros x V;exact(Commit _ (reached_trans _ _ _ _ _ _ At V)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err (code_body,en)t Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach _ _ (proj1 code_avoids_evm) code_body en _ _ (proj1 Me)(proj2 code_avoids_evm) At)as Bad;discriminate Bad.
Qed.
End QcDm.

Module QaSb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import extra.
Import words.
Import Q99 QahI QLw Qaa1 QaiP Qbw Qae2 QUB Qxj Qbp Qdv Q7F QdR Qay Qbc QxB QzM QP8 Qau Qagn QanI QtS Qcj QalT Qhv Qbj Qar Qam Qg5 QaX QaoV QamA Qaec QXI QaeN Qcc Qjx QeY Qmg Qac QbC QbP Qbo Qanm Qnh Qvn QcO Qb5 QPi Qvk Qar5 QanJ QafJ QxX Qb0 QGv Qcq Qcae QaxQ QbX QaV QbH Qe8 Qaj Qjd Qef Qbas Qlr QjT Qcr QaH QdO QZ Qyr QtL QaQ Qbm QaS Qah Qi7 Qai Qc7 Qk3 QY QeQ QJ Qaf QG Qag QQ QN QT Qab QeC Qbn Qad QaC Qae Qak QU Qbav Qeq Qd3 QaP QaK Qcn QmH QaZo Qa1W Qbd6 Qag4 Qa4t QYB Qca QbA QKw Qbs Qbg Qkw Qep Qn4 Qa9 Qan QaDU Qav QrJ QcU QaZF Qxr Qa65 Qu0 Qa5P QcI Qfe Qa5 QaZ Qv5 Qb4O Qbvv Q4z QbdK Qaws QaPR QaE QdI Qbvu Qaa Qdb QHB Qaw Qas QMR QbRS Qjz QbCq QahJ QDZ QYa QbyK QbGX QbyL QaKC QaL3 QDH Qa4V QcDm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Definition ready_publication_with {F}(guard:mutation_guard F)(query:query_evidence F) root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "set_code")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
(forall v x tab hash,reached b e set_code_updates v ->has_word v(strlit "h")hash ->
reached set_code_updates v(function_body guestFn_jset)x ->has_word x(strlit "key")hash ->
gas_cell x tx 48=Word tab ->guard x written(ready_publication_registration x written second tx tab hash)) /\
(forall x,reached b e(function_body guestFn_get_account)x ->query(function_body guestFn_get_account)x written second) /\
(forall x,reached b e(function_body guestFn_modify_state_commit)x ->guard x written(commit_registration x written second)).

Definition ready_writer_inputs_with {F}(guard:mutation_guard F)(lookup:lookup_evidence F)(query:query_evidence F)(en:state 64 F):=forall gate written second,
lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
forall site f xs,authorization_writer f=true ->fee_entry f=false ->calls_here site f xs ->
f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code") then lookup after_set_for gate site xs written second
else if bool_decide(f=strlit "htab_set") then True
else if bool_decide(f=strlit "recover_authority") then True
else if account_query f then account_query_with query after_set_for gate site f xs written second
else if bool_decide(f=strlit "increment_nonce") then nonce_with guard query after_set_for gate site xs written second
else ready_publication_with guard query after_set_for gate site xs written second.

Definition ready_gate_mutations {F}:=ready_writer_inputs_with (@mutation_from_journal F)
(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition ready_timed_gate_mutations {F}(lower:N):=ready_writer_inputs_with (@timed_mutation F lower)
(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition ready_timed_delegation_sites {F}(lower:N)(entry:state 64 F):=timed_reader_catalogs lower entry /\ready_timed_gate_mutations lower entry /\
(forall u,reached deleg_body entry(journal_root false)u ->lower<=clock u ->exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall u,reached deleg_body entry(function_body guestFn_destroy_storage)u ->lower<=clock u ->empty_transaction_storage u) /\timed_warm_registration lower entry.
Definition ready_timed_writer_sites {F}(start:state 64 F)lower:=forall prep depth entry,
reached QG.entry_call start preparation prep ->reached preparation prep depth_prepare depth ->
memory_globals depth=memory_globals prep ->reached depth_prepare depth deleg_body entry ->ready_timed_delegation_sites lower entry.
Lemma ready_writer_inputs_map {F}(g h:mutation_guard F)(en:state 64 F):(forall s w c,g s w c ->h s w c) ->
ready_writer_inputs_with g (fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True) en ->ready_writer_inputs_with h (fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True) en.
Proof.
intros Map Old gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
destruct(bool_decide(f=strlit "get_code"));[exact Old|].
destruct(bool_decide(f=strlit "htab_set"));[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"));[exact Old|].
destruct(account_query f);[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce")).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q & C);split;[exact Q|].
intros x X;exact(Map x written _(C x X)).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx & Ts & J & Q & C).
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
+ intros v x tab hash V H X K T;exact(Map x written _(J v x tab hash V H X K T)).
+ intros x X;exact(Map x written _(C x X)).
Qed.
 
Theorem ready_timed_at_zero {F}(entry:state 64 F):ready_timed_delegation_sites 0 entry ->
reader_catalogs entry /\ready_gate_mutations entry /\
(forall u,reached deleg_body entry(journal_root false)u ->exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall u,reached deleg_body entry(function_body guestFn_destroy_storage)u ->empty_transaction_storage u) /\warm_registration entry.
Proof.
intros(R & G & J & Dt & Wm);split;[|split;[|split;[|split]]].
- intros gate g u A B C;exact(R gate g u A B(N.le_0_l _)C).
- refine(ready_writer_inputs_map _ _ entry _ G);intros s w c Old;exact(Old(N.le_0_l _)).
- intros u At;exact(J u At(N.le_0_l _)).
- intros u At;exact(Dt u At(N.le_0_l _)).
- intros site u xs b ls rt At Here Enter;exact(Wm site u xs b ls rt At Here Enter(N.le_0_l _)).
Qed.
End QaSb.

Module QcXZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q99 QahI QLw Qaa1 QaiP Qn4 Qbw Qae2 QUB Qxj Qbp Qad Qae Qlr Qdv QG Qaa Qaf QJ Qan Qa9 Q7F QdR QU Qay Qbc Qdb QxB QzM QP8 QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau Qagn QanI QtS QYa.
Import Qcj Qag4 QalT Qhv Qbj Qar Qam Qg5 QaX.

Import QaoV QamA Qaec QXI QaeN Qcc Qjx QeY Qmg Qag Qac QbC Qbg QbP.
Import Qbo Qanm QmH Qnh Qvn Qah Qcn QcO QZ Qb5 QPi Qvk.
Import QanJ QxX Qb0 QGv QY Qcq.
Import QcT QhN QYo QalU Q8V QalG QahJ.
Import Qay4 Qart Qabv Qq5 QpB Qjw Qpz Qa4 Qr9 Qcx QaN.
Import Qaws.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import QNN QbGV Q8D QbyJ QbGW.

Import QbLn QbLo Q8j Qaed QbLp QbyI QpH QbS QrF Qax.

Import QPo QFh Qcag.

Import QbVQ Qm2 Qp8.
Definition prefix_accounts:=map strlit["account_exists";"get_pre_state_account"].
Example prefix_accounts_checked:forallb(fun f=>account_query f &&invariant_check pure_statement(query_check 5)(bodyof f))prefix_accounts=true.
Proof. vm_compute;reflexivity. Qed.

Theorem prefix_account_frames {F}(start parent gate x z:state 64 F) written second tab q f xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->w2n written<=w2n second ->
(tab=written \/tab=second) ->List.In f prefix_accounts ->lreach after_set_for gate q x ->calls_here q f xs ->
QJ.entry_call x f xs b ls rt ->authorization_tables x written second ->
evaluate(b,set_locals ls(dec_clock x))=(o,z) ->finish_or_error o ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->loop_query_registration gate written second ->
authorization_tables z written second /\authorization_array_end z tab=authorization_array_end x tab.
Proof.
intros M Base Root Pre W Order Which Member At Here Ent Pair E Good Cs Arena Inputs.
pose proof(proj1(forallb_forall _ _)prefix_accounts_checked f Member)as Checks;apply andb_true_iff in Checks as(Q & Checked).
pose proof(lreach_reached _ _ _ _ At)as P.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)P))as ToX.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ ToX)Ent)as Id.
pose proof(call_lift _ _ _ _ _ _ _ _ _ P Here Ent _ _ (reached_root _ _))as V.
pose proof(query_gate_layout start parent gate _ written second f b M Base Root Cs Arena Pre W V Q Id(Inputs q f xs x b ls rt At Q Here Ent))as Layout.
rewrite <-Id in Checked.
exact(query_body_array_end _ (set_locals ls(dec_clock x)) z written second tab 5 o (path_mapped _ _ _ _ M ToX)
(eq_trans(path_base_address _ _ _ _ ToX)Base) Order Which Checked Layout
(pair_same_data x _ written second Order eq_refl eq_refl eq_refl Pair) E Good).
Qed.

Theorem prefix_code_frames {F}(gate x z:state 64 F) written second q xs b ls rt o:
mapped gate ->lreach after_set_for gate q x ->w2n written<=w2n second ->
reached_code_catalog after_set_for gate q xs written second ->authorization_tables x written second ->
QJ.entry_call x(strlit "get_code")xs b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,z) ->finish_or_error o ->
authorization_tables z written second /\authorization_array_end z second=authorization_array_end x second.
Proof.
intros M Path Order Catalog Pair Ent E Good.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mx)Ent)as Id;rewrite get_code_query_body in Id;subst b.
set(call:=set_locals ls(dec_clock x))in *.
destruct o as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pair as(hp & a & d & H & A & Cap & G).
assert(Ge:instance_group call hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame x call hp hp _ _ G ltac:(lia) eq_refl eq_refl);reflexivity. }
destruct(code_fixed_peers call z hp written second a d rv Mx Order H A Cap Ge(Catalog x _ ls rt Path Ent hp a d H G)E)
as(top & Pt & Al & Size & New);split;[exists top,a,d;auto|].
exact(fixed_row_end x z hp top _ (proj1(proj1 G _ (or_intror(or_introl eq_refl))))(proj1(proj1 New _ (or_intror(or_introl eq_refl))))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct Ent as(vs & _ & L & _);rewrite(proj1 Mx)in L;exfalso.
exact(no_dispatch_nonfee_error (strlit "get_code") ltac:(vm_compute;reflexivity) _ _ _ _ L call z err(proj1 Mx)E).
Qed.
End QcXZ.

Module QcDn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q99 QahI QLw Qaa1 QaiP Qn4 Qbw Qae2 QUB Qxj Qbp Qad Qae Qlr Qdv QG Qaa Qaf QJ Qan Qa9 Q7F QdR QU Qay Qbc Qdb QxB QzM QP8 QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau Qagn QanI QtS QYa.
Import Qcj Qag4 QalT Qhv Qbj Qar Qam Qg5 QaX.

Import QaoV QamA Qaec QXI QaeN Qcc Qjx QeY Qmg Qag Qac QbC Qbg QbP.
Import Qbo Qanm QmH Qnh Qvn Qah Qcn QcO QZ Qb5 QPi Qvk.
Import QanJ QxX Qb0 QGv QY Qcq.
Import QcT QhN QYo QalU Q8V QalG QahJ.
Import Qay4 Qart Qabv Qq5 QpB Qjw Qpz Qa4 Qr9 Qcx QaN.
Import Qaws.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import QNN QbGV Q8D QbyJ QbGW.

Import QbLn QbLo Q8j Qaed QbLp QbyI QpH QbS QrF Qax.

Import QPo QFh Qcag.

Import QbVQ QabL QjT Qbas Q16 Qkj QamA.

Import QcXZ.
Example valid_insert_sites:allcalls(strlit "htab_set")valid_authority_body=
[delegation_insert_args(strlit "written");delegation_insert_args(strlit "set_for")].
Proof. vm_compute;reflexivity. Qed.

Theorem prior_written_keeps_second {F}(start parent gate chosen x t:state 64 F) ev written second key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
lreach after_set_for gate valid_authority_body chosen ->w2n written+88<=w2n second ->
authorization_tables chosen written second ->authorization_array_end chosen written<=w2n key ->has_word chosen(strlit "authority")key ->
lreach valid_authority_body chosen q x ->inserts_into(strlit "set_for")q=false ->calls_here q(strlit "htab_set")xs ->
QJ.entry_call x(strlit "htab_set")xs b ls rt ->authorization_tables x written second ->
evaluate(b,set_locals ls(dec_clock x))=(o,t) ->finish_or_error o ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->loop_query_registration gate written second ->
authorization_tables t written second /\authorization_array_end t second=authorization_array_end x second.
Proof.
intros M Base Root Ev EvLo EvHi Pre W S Body Order Pair Bound Kc Path Off Here Ent Rows E Good Cs Arena Inputs.
pose proof(allcalls_reach _ _ _ _ _ _ Path Here)as In;rewrite valid_insert_sites in In.
assert(Args:xs=delegation_insert_args(strlit "written")).
{ destruct In as[<-|[<-|[]]];[reflexivity|]. destruct q;try contradiction;destruct Here as[-> ->];discriminate Off. }
subst xs.
assert(Mark:inserts_into(strlit "written")q=true)by(destruct q;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(join_lexical_paths _ _ _ _ _ _ Body Path)as Full.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Pre))as Gate.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Gate(lreach_reached _ _ _ _ Full)))as C.
destruct(checked_scalar_call_argument x _ _ b ls rt _ _ _ 0%nat _ _ C Ent hs_lookup eq_refl eq_refl)as(tab & _ & Read & Tab).
change(has_word x(strlit "written")tab)in Read.
unfold has_word in Read;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 pair_local_scope))Full),W in Read;injection Read as <-.
destruct selection_shapes as(_ & _ & _ & _ & _ & _ & _ & Stable).
assert(Kx:has_word x(strlit "authority")key)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Stable Path);exact Kc).
pose proof(proj2(written_prefix_array_end start parent gate chosen x ev written second q key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)
Pair Bound Path Mark Cs Arena (fun site args v bd loc sh At Call Enter=>Inputs site(strlit "account_exists")args v bd loc sh
(join_lexical_paths _ _ _ _ _ _ Body At)ltac:(vm_compute;reflexivity) Call Enter)))as End.
destruct(direct_setter_peer_end start gate q _ written second M Base Gate Order W S Here x b ls rt o t Full Rows Ent E Good)
as(New & Keep).
- intros dst k T K;unfold has_word in T,Tab,K,Kx;rewrite Tab in T;rewrite Kx in K;injection T as <-;injection K as <-;exact End.
- split;[exact New|apply(Keep second(or_intror eq_refl));intro Bad;unfold has_word in Tab,Bad;rewrite Tab in Bad;injection Bad as Eq;rewrite Eq in Order;lia].
Qed.
End QcDn.

Module QcX0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q99 QahI QLw Qaa1 QaiP Qn4 Qbw Qae2 QUB Qxj Qbp Qad Qae Qlr Qdv QG Qaa Qaf QJ Qan Qa9 Q7F QdR QU Qay Qbc Qdb QxB QzM QP8 QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau Qagn QanI QtS QYa.
Import Qcj Qag4 QalT Qhv Qbj Qar Qam Qg5 QaX.

Import QaoV QamA Qaec QXI QaeN Qcc Qjx QeY Qmg Qag Qac QbC Qbg QbP.
Import Qbo Qanm QmH Qnh Qvn Qah Qcn QcO QZ Qb5 QPi Qvk.
Import QanJ QxX Qb0 QGv QY Qcq.
Import QcT QhN QYo QalU Q8V QalG QahJ.
Import Qay4 Qart Qabv Qq5 QpB Qjw Qpz Qa4 Qr9 Qcx QaN.
Import Qaws.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import QNN QbGV Q8D QbyJ QbGW.

Import QbLn QbLo Q8j Qaed QbLp QbyI QpH QbS QrF Qax.
Example account_exists_end_quote:invariant_check pure_statement(query_check 5)(function_body guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.


Import QcDn QbVQ QcXZ.
Lemma second_prefix_nonreader f:before_second_writer f=true ->fee_entry f=false ->arithmetic_reader 8 f=false ->
List.In f prefix_accounts \/f=strlit "get_code" \/f=strlit "htab_set".
Proof.
intros Write Fee No;unfold before_second_writer in Write;apply orb_true_iff in Write as[Left|Right].
- unfold before_written_writer in Left;apply existsb_exists in Left as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];first[solve[left;cbn;tauto]|solve[vm_compute in Fee,No;congruence]].
- apply existsb_exists in Right as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[solve[left;cbn;tauto]|solve[right;auto]|solve[vm_compute in No;congruence]].
Qed.
Theorem second_prefix_array_end {F}(start parent gate chosen u:state 64 F) ev written second site (key:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
lreach after_set_for gate valid_authority_body chosen ->w2n written+88<=w2n second ->
authorization_tables chosen written second ->authorization_array_end chosen written<=w2n key ->
authorization_array_end chosen second<=w2n key ->has_word chosen(strlit "authority")key ->
lreach valid_authority_body chosen site u ->inserts_into(strlit "set_for")site=true ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->loop_query_registration gate written second ->
(forall q xs,calls_here q(strlit "get_code")xs ->reached_code_catalog after_set_for gate q xs written second) ->
authorization_tables u written second /\authorization_array_end u second<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W S Suffix Order Pair BoundW Bound Kc Site Hit Cs Arena Inputs Codes.
pose proof(reached_trans _ _ _ _ _ _ Root (lreach_reached _ _ _ _ Prefix))as Gate.
pose proof(reached_trans _ _ _ _ _ _ Gate (lreach_reached _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x second<=w2n key).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte (Rows & End);split;[exact(pair_same_data x y written second ltac:(lia) Data Dom Byte Rows)|].
assert(Keep:authorization_array_end y second=authorization_array_end x second).
{ apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(mapped_setter_prefix valid_authority_body chosen P (inserts_into(strlit "set_for")) pure_statement before_second_writer
Mc (fun x y _=>Same x y) _ _ (proj2 authority_setter_prefixes) site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 Mc)Path) E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path (Rows & End) Ent E Good.
pose proof(join_lexical_paths _ _ _ _ _ _ Suffix Path)as Full.
assert(Step:authorization_tables z written second /\authorization_array_end z second=authorization_array_end x second).
{ destruct(fee_entry f)eqn:Fee.
- exact(fee_preserves_array_end parent gate ev written second second q f xs (path_mapped _ _ _ _ M Root)Ev EvLo EvHi
Prefix ltac:(lia)(or_intror eq_refl)Fee x b ls rt o z Full Rows Ent E).
- destruct(arithmetic_reader 8 f)eqn:Read.
+ destruct Ent as(vs & _ & Look & _);pose proof(lreach_code _ _ _ _ (proj1 Mc)Path)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
pose proof(arithmetic_reader_sound 8 f Read _ _ _ _ Look (set_locals ls(dec_clock x)) z o C E)as Data.
split;[exact(pair_same_data x z written second ltac:(lia) Data D B Rows)|].
apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Data:memory z=memory x).
+ destruct(second_prefix_nonreader f Ok Fee Read)as[Account|[->| ->]].
* exact(prefix_account_frames start parent gate x z written second second q f xs b ls rt o M Base Root Prefix W ltac:(lia)
(or_intror eq_refl) Account Full Here Ent Rows E Good Cs Arena Inputs).
* exact(prefix_code_frames gate x z written second q xs b ls rt o (path_mapped _ _ _ _ M Gate) Full ltac:(lia)
(Codes q xs Here) Rows Ent E Good).
* exact(prior_written_keeps_second start parent gate chosen x z ev written second key q xs b ls rt o M Base Root Ev EvLo EvHi
Prefix W S Suffix Order Pair BoundW Kc Path Off Here Ent Rows E Good Cs Arena Inputs). }
split;[exact(proj1 Step)|rewrite(proj2 Step);exact End].
Qed.
End QcX0.

Module QcDo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q99 QahI QLw Qaa1 QaiP Qn4 Qbw Qae2 QUB Qxj Qbp Qad Qae Qlr Qdv QG Qaa Qaf QJ Qan Qa9 Q7F QdR QU Qay Qbc Qdb QxB QzM QP8 QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau Qagn QanI QtS QYa.
Import Qcj Qag4 QalT Qhv Qbj Qar Qam Qg5 QaX.

Import QaoV QamA Qaec QXI QaeN Qcc Qjx QeY Qmg Qag Qac QbC Qbg QbP.
Import Qbo Qanm QmH Qnh Qvn Qah Qcn QcO QZ Qb5 QPi Qvk.
Import QanJ QxX Qb0 QGv QY Qcq.
Import QcT QhN QYo QalU Q8V QalG QahJ.
Import Qay4 Qart Qabv Qq5 QpB Qjw Qpz Qa4 Qr9 Qcx QaN.
Import Qaws.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import QNN QbGV Q8D QbyJ QbGW.

Import QbLn QbLo Q8j Qaed QbLp QbyI QpH QbS QrF Qax.

Import QFh Q16.
Definition authorization_iteration:=match authorizations_loop with While _ body=>body|_=>Skip end.
Example before_selection_quote:
before_setter selection_boundary pure_statement(arithmetic_reader 8)authorization_iteration=true /\
selection_boundary selection_site=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem selection_seed_from_iteration {F}(en before:state 64 F) written second:
mapped en ->w2n written<=w2n second ->authorization_tables en written second ->
lreach authorization_iteration en selection_site before ->authorization_tables before written second.
Proof.
intros M Order Init Path.
refine(mapped_setter_prefix authorization_iteration en (fun v=>authorization_tables v written second)
selection_boundary pure_statement(arithmetic_reader 8) M (fun x y _=>pair_same_data x y written second Order)
_ _ (proj1 before_selection_quote) selection_site before Init Path (proj2 before_selection_quote)).
- intros q Leaf x o z P Pair E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(pair_same_data x z written second Order(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o
(lreach_code _ _ _ _ (proj1 M)P)E) D B Pair).
- intros q f xs Off Read Here x b ls rt o z P Pair (vs & Args & Look & Tick) E Flow.
pose proof(lreach_code _ _ _ _ (proj1 M)P)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(pair_same_data x z written second Order(arithmetic_reader_sound 8 f Read _ _ _ _ Look
(set_locals ls(dec_clock x)) z o C E)D B Pair).
Qed.

Example iteration_setter_scope:
inside_mark initial_authority calls_setter authorization_iteration=true /\
List.filter initial_authority(subs authorization_iteration)=[Dec(strlit "authority")One(panLang.Const(n2w 0))authority_locals].
Proof. vm_compute;split;reflexivity. Qed.

Theorem iteration_setter_origin {F}(en u:state 64 F) q args key written second:
mapped en ->w2n written<=w2n second ->authorization_tables en written second ->
lreach authorization_iteration en q u ->calls_here q(strlit "htab_set")args ->has_word u(strlit "authority")key ->
exists before chosen,lreach authorization_iteration en selection_site before /\authorization_tables before written second /\
has_word before(strlit "authority")(n2w 0) /\evaluate(selection_test,before)=(None,chosen) /\
has_word chosen(strlit "authority")key /\key<>n2w 0 /\lreach valid_authority_body chosen q u.
Proof.
intros M Order Init Path Here K.
destruct(selection_before_scoped_setter authorization_iteration en u q args key (proj1 iteration_setter_scope)(proj2 iteration_setter_scope)
Path Here K)as(before & chosen & Visit & Rest).
exists before,chosen;exact(conj Visit(conj(selection_seed_from_iteration en before written second M Order Init Visit)Rest)).
Qed.
End QcDo.

Module QcX1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q99 QahI QLw Qaa1 QaiP Qn4 Qbw Qae2 QUB Qxj Qbp Qad Qae Qlr Qdv QG Qaa Qaf QJ Qan Qa9 Q7F QdR QU Qay Qbc Qdb QxB QzM QP8 QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau Qagn QanI QtS QYa.
Import Qcj Qag4 QalT Qhv Qbj Qar Qam Qg5 QaX.

Import QaoV QamA Qaec QXI QaeN Qcc Qjx QeY Qmg Qag Qac QbC Qbg QbP.
Import Qbo Qanm QmH Qnh Qvn Qah Qcn QcO QZ Qb5 QPi Qvk.
Import QanJ QxX Qb0 QGv QY Qcq.
Import QcT QhN QYo QalU Q8V QalG QahJ.
Import Qay4 Qart Qabv Qq5 QpB Qjw Qpz Qa4 Qr9 Qcx QaN.
Import Qaws.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import QNN QbGV Q8D QbyJ QbGW.

Import QbLn QbLo Q8j Qaed QbLp QbyI QpH QbS QrF Qax.

Import QPo QFh Qcag.

Import QbVQ QabL QjT Qbas Q16 Qkj QamA.

Import QcX0.
Import QcDo QcDn.
Theorem iteration_direct_order {F}(start parent gate iter u:state 64 F)ev written second site xs b ls rt tab key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach deleg_body parent after_set_for gate ->warm_registration parent ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
w2n written+88<=w2n second ->calls_here site(strlit "htab_set")xs ->
lreach after_set_for gate authorization_iteration iter ->authorization_tables iter written second ->
lreach authorization_iteration iter site u ->(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->loop_query_registration gate written second ->
(forall q args,calls_here q(strlit "get_code")args ->reached_code_catalog after_set_for gate q args written second) ->
QJ.entry_call u(strlit "htab_set")xs b ls rt ->has_word(set_locals ls(dec_clock u))(strlit "t")tab ->
has_word u(strlit "authority")key ->authorization_array_end u tab<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Pre Warm W S Zero Order Here Iter Init Visit Cs Arena Queries Codes Ent Tab K.
pose proof(join_lexical_paths _ _ _ _ _ _ Iter Visit)as Path.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Gate(lreach_reached _ _ _ _ Iter)))as Mi.
destruct(iteration_setter_origin iter u site xs key written second Mi ltac:(lia) Init Visit Here K)
as(before & chosen & P & Seed & K0 & Test & Kc & NZ & Suffix).
destruct(valid_authority_paths _ gate before chosen key(join_lexical_paths _ _ _ _ _ _ Iter P)Test Kc NZ)as(Cond & Body).
assert(Bounds:forall local,local=written \/local=second ->
authorization_tables chosen written second /\authorization_array_end chosen local<=w2n key).
{ intros local Which;exact(registered_selected_key_bound start parent gate before chosen written second local key M Base Root Pre Warm W S Zero
Cond ltac:(lia) Which Seed K0 Test Kc NZ Cs Arena
(fun q args x bd loc sh V Call Enter=>Queries q(strlit "validate_authorization_checks")args x bd loc sh
(join_lexical_paths _ _ _ _ _ _ Cond V)ltac:(vm_compute;reflexivity) Call Enter)). }
destruct(Bounds written(or_introl eq_refl))as(Pair & Bw).
pose proof(allcalls_reach _ _ _ _ _ _ Suffix Here)as Args;rewrite valid_insert_sites in Args.
destruct Args as[<-|[<-|[]]].
- assert(Dest:inserts_into(strlit "written")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)(lreach_reached _ _ _ _ Path)))as From.
destruct(checked_scalar_call_argument u _ _ b ls rt _ _ _ 0%nat _ _ (path_code _ _ (proj1 M) _ _ From)Ent hs_lookup eq_refl eq_refl)
as(dst & _ & Read & Arg).
unfold has_word in Arg,Tab;rewrite Tab in Arg;injection Arg as <-.
change(has_word u(strlit "written")tab)in Read.
unfold has_word in Read;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 pair_local_scope))Path),W in Read;injection Read as <-.
exact(proj2(written_prefix_array_end start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)
Pair Bw Suffix Dest Cs Arena (fun q args x b ls rt Path Call Ent=>Queries q (strlit "account_exists") args x b ls rt
(join_lexical_paths _ _ _ _ _ _ Body Path) ltac:(vm_compute;reflexivity) Call Ent))).
- assert(Dest:inserts_into(strlit "set_for")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)(lreach_reached _ _ _ _ Path)))as From.
destruct(checked_scalar_call_argument u _ _ b ls rt _ _ _ 0%nat _ _ (path_code _ _ (proj1 M) _ _ From)Ent hs_lookup eq_refl eq_refl)
as(dst & _ & Read & Arg).
unfold has_word in Arg,Tab;rewrite Tab in Arg;injection Arg as <-.
change(has_word u(strlit "set_for")tab)in Read.
unfold has_word in Read;rewrite(lreach_lkeep _ _ _ _ _ (proj2(proj2 pair_local_scope))Path),S in Read;injection Read as <-.
exact(proj2(second_prefix_array_end start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W S Body Order Pair
Bw(proj2(Bounds second(or_intror eq_refl)))Kc Suffix Dest Cs Arena Queries Codes)).
Qed.
End QcX1.

Module Qdwd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q99 QahI QLw Qaa1 QaiP Qn4 Qbw Qae2 QUB Qxj Qbp Qad Qae Qlr Qdv QG Qaa Qaf QJ Qan Qa9 Q7F QdR QU Qay Qbc Qdb QxB QzM QP8 QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau Qagn QanI QtS QYa.
Import Qcj Qag4 QalT Qhv Qbj Qar Qam Qg5 QaX.

Import QaoV QamA Qaec QXI QaeN Qcc Qjx QeY Qmg Qag Qac QbC Qbg QbP.
Import Qbo Qanm QmH Qnh Qvn Qah Qcn QcO QZ Qb5 QPi Qvk.
Import QanJ QxX Qb0 QGv QY Qcq.
Import QcT QhN QYo QalU Q8V QalG QahJ.
Import Qay4 Qart Qabv Qq5 QpB Qjw Qpz Qa4 Qr9 Qcx QaN.
Import Qaws.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import QNN QbGV Q8D QbyJ QbGW.

Import QbLn QbLo Q8j Qaed QbLp QbyI QpH QbS QrF Qax.

Import QFh Q16.
Import QbX QcDo.
Definition iteration_binding(p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "auth")|_=>false end.
Definition iteration_leaf(p:prog 64):=iteration_binding p ||pure_statement p.
Example iteration_traversal_checks:
invariant_check iteration_leaf(fun _=>false)after_set_for=true /\
forallb(fun p=>negb(iteration_leaf p) || forallb(fun q=>negb(auth_while q))(subs p))(subs after_set_for)=true /\
List.filter iteration_binding(subs after_set_for)=[authorization_iteration] /\
List.filter(immediate_mark iteration_binding)(subs after_set_for)=[authorizations_loop] /\
inside_mark iteration_binding pair_setter after_set_for=true /\
invariant_check pair_leaf pair_callee authorization_iteration=true /\
forallb(fun p=>negb(pair_leaf p) || forallb(fun q=>negb(pair_setter q))(subs p))(subs authorization_iteration)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma lexical_parent_mark {F} mark p(s:state 64 F) q u:
lchild p s q u ->mark q=true ->immediate_mark mark p=true.
Proof.
intros Edge M;destruct Edge;cbn[immediate_mark];try exact M;
try (apply orb_true_iff;auto;fail);destruct(negb _)in M;apply orb_true_iff;auto.
Qed.

Lemma binding_parent {F} root(start t:state 64 F) q mark parent:
mark root=false ->List.filter(immediate_mark mark)(subs root)=[parent] ->
lreach root start q t ->mark q=true ->exists s,lreach root start parent s /\lchild parent s q t.
Proof.
intros Off Only At M;inversion At as[|p s x v P Edge];subst;[congruence|].
assert(In:List.In p(List.filter(immediate_mark mark)(subs root)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ P)|exact(lexical_parent_mark _ _ _ _ _ Edge M)]).
rewrite Only in In;destruct In as[<-|[]];eauto.
Qed.

Theorem iteration_entry_pair {F}(gate iter:state 64 F)written second:
mapped gate ->w2n written<=w2n second ->authorization_tables gate written second ->
(forall x,lreach after_set_for gate authorization_iteration x ->
forall r t,authorization_tables x written second ->evaluate(authorization_iteration,x)=(r,t) ->
launch_flow r ->authorization_tables t written second) ->
lreach after_set_for gate authorization_iteration iter ->authorization_tables iter written second.
Proof.
intros M Order Init Complete Path.
destruct iteration_traversal_checks as(Check & Scope & Only & Parent & _).
assert(On:iteration_binding authorization_iteration=true)by(vm_compute;reflexivity).
destruct(binding_parent after_set_for gate iter _ iteration_binding _ ltac:(vm_compute;reflexivity) Parent Path On)as(h & Visit & Edge).
pose(P:=fun x:state 64 F=>authorization_tables x written second).
assert(Head:P h).
{ refine(observed_marked_heap after_set_for gate P (fun x y=>pair_same_data x y written second Order)
iteration_leaf auth_while (fun _=>false) authorizations_loop h M Check Scope _ _ Init Visit ltac:(vm_compute;reflexivity)).
- intros p Leaf x r t R Live E Flow;apply orb_true_iff in Leaf as[Bind|Pure].
+ assert(In:List.In p(List.filter iteration_binding(subs after_set_for)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ R)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]];exact(Complete x R r t Live E Flow).
+ destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(pair_same_data x t written second Order(arithmetic_read_only_sound no_reads no_reads_sound p Pure x t r
(lreach_code _ _ _ _ (proj1 M)R)E)D B Live).
- intros p f args Bad;discriminate. }
assert(FromWhile:forall p(x:state 64 F)q y,lchild p x q y ->auth_while p=true ->auth_while q=false ->y=dec_clock x).
{ intros p x q y E;destruct E;cbn[auth_while];intros;congruence. }
pose proof(FromWhile _ _ _ _ Edge eq_refl eq_refl)as Step.
subst iter;exact(pair_same_data h _ written second Order eq_refl eq_refl eq_refl Head).
Qed.
End Qdwd.

Module Qbwm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import extra.
Import words.
Import Qann QaL2 QaDT QaAn Qcl QcK QaRN QaKC QaQT QaL3 QDH Qazy Qg4 Qd8 QaE QaL Qub Qba QOO Qls QFp QcP Qao Qdp Qqa Qa8 QaB Qat Qb2j Qnj QSR QaQ Qjd QaR Qbe Qs2 QbF Qko Qaj QaD QaJ QbJ Qbk Qa2 QL6 Qbl Qik QHL Qdi QaaB QaGl Qckj Qbb Qbr Qaz Qbv Qcxr Qcxs QbdK QpZ QbQc Qbvv QdI Qas Qaw QaH Q99 QahI QLw Qaa1 QaiP Qn4 Qbw Qae2 QUB Qxj Qbp Qad Qae Qlr Qdv QG Qaa Qaf QJ Qan Q7F QdR QU Qay Qbc Qdb QxB QzM QP8 QQ QN QT Qab Qav Qak Qau Qagn QanI QtS QYa Qcj Qag4 QalT Qhv Qbj Qar Qam Qg5 QaX QaoV Qaec QXI QaeN Qcc Qjx QeY Qmg Qag Qac QbC Qbg QbP Qbo Qanm QmH Qnh Qvn Qah Qcn QcO QZ Qb5 QPi Qvk QanJ QxX Qb0 QGv QY Qcq QcT QhN QYo QalU Q8V QalG QahJ Qay4 Qart Qabv Qq5 QpB Qjw Qpz Qa4 Qr9 Qcx QaN QNN QbGV Q8D QbyJ QbGW QbLn QbLo Q8j Qaed QbLp QbyI QpH QbS QrF Qax QPo QFh Qcag QbVQ QabL QjT Qbas Q16 Qkj QamA QcX0 QcDo QcDn QcX1 Qdwd QatS Qaws QbyK QbyL QbGX Qa4V QcDm QaSb QaY Qa9 QdO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Local Opaque arithmetic_reader arithmetic_read_only invariant_check.
Definition ready_authorization_writer_inputs {F}:=ready_writer_inputs_with (@direct_mutation F)(@reached_code_catalog F)(@registered_query_body F).
Definition ready_physical_writer_inputs {F}:=ready_writer_inputs_with (@mutation_from_journal F) (@lookup_row_inputs F)(@query_row_inputs F).
Lemma ready_gate_query_registration {F}(en gate:state 64 F) written second:
ready_authorization_writer_inputs en ->lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->loop_query_registration gate written second.
Proof.
intros Inputs Pre Order W S site f xs u b ls rt Path Q Here Ent.
unfold account_query in Q;apply existsb_exists in Q as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
destruct K as[<-|[<-|[<-|[<-|[]]]]].
4:{ pose proof(allcalls_reach _ _ _ _ _ _ Path Here)as Bad;rewrite no_loop_get_account in Bad;contradiction. }
all:lazymatch type of Here with calls_here _ ?f _=>
pose proof(Inputs gate written second Pre Order W S site f xs ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity) Here ltac:(discriminate))as Source;
change(reached_account_query_layouts after_set_for gate site f xs written second)in Source;
exact(Source u b ls rt Path Ent)end.
Qed.
Theorem ready_warm_pair_writers {F}(start en:state 64 F) ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body en ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->(forall key,List.In key root_constants ->global_word start key) ->(forall v,reached deleg_body en decode_call v ->guest_arenas v) ->warm_registration en ->ready_authorization_writer_inputs en ->
forall gate written second,lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
forall site f xs,authorization_writer f=true ->fee_entry f=false ->calls_here site f xs ->
f<>strlit "htab_set" ->preserves_lexical_invocation after_set_for gate (fun t=>authorization_tables t written second)site f xs.
Proof.
intros ActiveEv EvLo EvHi Ms Base Root Zero Constants Arena Rows Sources gate written second Prefix Order W S site f xs Writer Fee Here OtherSetter.
specialize(Sources gate written second Prefix Order W S site f xs Writer Fee Here).
destruct(classic(f=strlit "warm_address"))as[->|Other].
2: { specialize(Sources Other);destruct(bool_decide(f=strlit "get_code"))eqn:Code.
2: { destruct(bool_decide(f=strlit "htab_set"))eqn:Setter.
2: { destruct(bool_decide(f=strlit "recover_authority"))eqn:Recovery.
2:{ destruct(account_query f)eqn:Q.
2:{ destruct(bool_decide(f=strlit "increment_nonce"))eqn:N.
2:{ pose proof(remaining_writer_name f Writer Fee Q Other Code Setter Recovery N)as ->.
intros u b ls rt r t Path Pair Ent Run Good.
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _))as ToB.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Prefix) ToB))as Full.
destruct(Sources u b ls rt Path Ent)as(tx & Ts & Pub & Get & Commit).
destruct(delegation_set_code_entry en u site xs b ls rt (path_code _ _ (proj1 Ms) _ _ Root)
(reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Prefix)(lreach_reached _ _ _ _ Path)) Here Ent)
as(-> & ptr & n & Ptr & Len & _).
refine(ready_set_code_preserves_pair start _ t written second tx ptr n r Ms Base Full
(written_above_sponge start en gate written Ms Base Root Prefix W)ltac:(lia) Ts Ptr Len Pub _ Commit
(pair_same_data u _ written second ltac:(lia) eq_refl eq_refl eq_refl Pair) Run Good).
intros x V;exact(query_gate_layout start en gate x written second (strlit "get_account") _ Ms Base Root Constants Arena Prefix W
(reached_trans _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (Get _ V)). }
apply bool_decide_spec in N;subst f;intros u b ls rt r t Path Pair Ent Run Good.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix))as At.
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _))as ToB.
pose proof(reached_trans _ _ _ _ _ _ At ToB)as Full.
destruct(Sources u b ls rt Path Ent)as(Get & Commit).
pose proof(entry_body _ _ _ _ _ _ (lreach_code _ _ _ _ (path_code _ _ (proj1 Ms) _ _ At) Path) Ent)as Id.
change(b=function_body guestFn_increment_nonce)in Id;subst b.
refine(nonce_preserves_pair _ t written second r (path_mapped _ _ _ _ Ms Full)(eq_trans(path_base_address _ _ _ _ Full)Base)
ltac:(lia) (pair_same_data u _ written second ltac:(lia) eq_refl eq_refl eq_refl Pair) _ Commit Run Good).
intros x V;exact(query_gate_layout start en gate x written second (strlit "get_account") _ Ms Base Root Constants Arena Prefix W
(reached_trans _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (Get _ V)). }
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix))as At.
intros u b ls rt r t Path Pair Ent Run Good.
refine(checked_query_pair _ gate written second 5 (path_mapped _ _ _ _ Ms At)
(eq_trans(path_base_address _ _ _ _ At)Base)ltac:(lia)
f site xs u b ls rt r t (checked_account_query f Q)(lreach_reached _ _ _ _ Path)
Here Ent _ Pair Run Good).
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _))as ToB.
exact(query_gate_layout start en gate _ written second f b Ms Base Root Constants Arena Prefix W ToB Q
(entry_body _ _ _ _ _ _ (lreach_code _ _ _ _ (path_code _ _ (proj1 Ms) _ _ At) Path) Ent)
(Sources u b ls rt Path Ent)). }
apply bool_decide_spec in Recovery;subst f.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix))as At.
exact(recovery_pair_invocation _ gate site xs written second (path_mapped _ _ _ _ Ms At)
(eq_trans(path_base_address _ _ _ _ At)Base)ltac:(lia) (recovery_cells_at_gate start en gate site xs written second Ms Base Root Prefix W Zero Here)). }
apply bool_decide_spec in Setter;contradiction. }
apply bool_decide_spec in Code;subst f.
exact(code_pair_invocation after_set_for gate site xs written second
(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix)))ltac:(lia) Sources). }
intros u b ls rt r t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ Ms Root)as M.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path)))as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Enter)as Id.
unfold bodyof in Id;rewrite warm_address_lookup in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
destruct Pair as(hp & a & d & H & A & Cap & Group).
destruct(Rows site u xs _ ls rt (lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path)) Here Enter)
as(h & child & warm & Heap & Limit & Ev & Slot & Ready & AwayRows).
assert(Eq:h=hp)by(change(heap_ptr_at u h)in Heap;unfold heap_ptr_at in H,Heap;rewrite H in Heap;now injection Heap).
subst h.
pose proof(AwayRows gate written second a d Prefix Path W S Group)as Peers.
assert(Ge:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame u e hp hp _ _ Group ltac:(lia) eq_refl eq_refl);reflexivity. }
exact(warm_peer_frame e t child warm hp written second a d r Mu Ev Slot Ready H A Cap Ge Peers Run Good).
Qed.
Local Opaque bodyof.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem ready_physical_writer_inputs_sound input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->ready_physical_writer_inputs en ->ready_authorization_writer_inputs en.
Proof.
intros D start Root Raw gate written second Prefix Order W S site f xs Writer Fee Here Other.
specialize(Raw gate written second Prefix Order W S site f xs Writer Fee Here Other).
assert(Query:forall b e,reached after_set_for gate b e ->query_row_inputs b e written second ->registered_query_body b e written second).
{ intros b e Visit (Setters & Codes);split;[exact Setters|].
intros v hp a d Code H Pair;exact(initialized_code_rows input ctxt s0 k en gate written second _ v a d D Root Prefix W
(reached_trans _ _ _ _ _ _ Visit Code)(Codes _ _ _ _ Code H Pair)). }
assert(Into:forall u b ls rt,lreach after_set_for gate site u ->QJ.entry_call u f xs b ls rt ->
reached after_set_for gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _)). }
assert(Journal:forall p x,reached after_set_for gate p x ->initialized_journal_at x written).
{ intros p x At log J;exact(initialized_mutation_journal start en gate x written p log
(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D))
(Qav.declaration_base _ _ _ D) Root Prefix W At J). }
cbv beta iota zeta delta [ready_physical_writer_inputs ready_authorization_writer_inputs ready_writer_inputs_with] in Raw |- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
exact(initialized_code_rows input ctxt s0 k en gate written second _ _ a d D Root Prefix W (Into _ _ _ _ Path Ent)
(Raw u b ls rt Path Ent hp a d H Pair)).
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+ intros u b ls rt Path Ent;exact(Query _ _ (Into _ _ _ _ Path Ent)(Raw _ _ _ _ Path Ent)).
+ destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
* apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Raw _ _ _ _ Path Ent)as(Get & Commit);split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _ (reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
* pose proof(remaining_writer_name f Writer Fee Account Other Code)as Last.
specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Raw _ _ _ _ Path Ent)as(tx & Ts & Pub & Get & Commit).
exists tx;split;[exact Ts|split].
{ intros v x tab hash V Hash X Key Slot;apply(Pub v x tab hash V Hash X Key Slot);eapply Journal.
exact(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)(reached_trans _ _ _ _ _ _ V X)). }
split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _ (reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
Qed.
Theorem ready_gate_reader_writers input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->gate_reader_inputs en ->ready_gate_mutations en ->ready_physical_writer_inputs en.
Proof.
intros D start Root Reads Mut gate written second Pre Order W S site f xs Writer Fee Here Other.
destruct(Reads gate written second Pre Order W S)as(Accounts & Codes).
specialize(Mut gate written second Pre Order W S site f xs Writer Fee Here Other).
assert(Into:forall u b ls rt,lreach after_set_for gate site u ->QJ.entry_call u f xs b ls rt ->
reached after_set_for gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _)). }
assert(Query:forall name e,account_query name=true ->reached after_set_for gate(bodyof name)e ->
query_row_inputs(bodyof name)e written second).
{ intros name e Ok At;apply(reader_inputs_supply_query input ctxt s0 k en gate written second name e D Root Pre W ltac:(lia) At Ok);split.
- intros g u I Path;exact(Accounts g u I (reached_trans _ _ _ _ _ _ At Path)).
- intros u hp a d Path;exact(Codes u hp a d (reached_trans _ _ _ _ _ _ At Path)). }
assert(C:code gate=guest_table)by exact(path_code QG.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Root (lreach_reached _ _ _ _ Pre))).
cbv beta iota zeta delta [ready_gate_mutations ready_physical_writer_inputs ready_writer_inputs_with] in Mut |- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
pose proof(entry_body _ _ _ _ _ _ (lreach_code _ _ _ _ C Path)Ent)as Id;change(b=getcode)in Id;subst b.
apply(Codes _ hp a d (Into _ _ _ _ Path Ent) H).
apply(group_data_frame u _ hp hp _ _ Pair (N.le_refl _) eq_refl eq_refl);reflexivity.
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+ intros u b ls rt Path Ent;pose proof(entry_body _ _ _ _ _ _ (lreach_code _ _ _ _ C Path)Ent)as ->.
exact(Query f _ Account (Into _ _ _ _ Path Ent)).
+ destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
* apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Mut _ _ _ _ Path Ent)as(_ & Commit);split;[|exact Commit].
intros x At;exact(Query(strlit "get_account")x eq_refl(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)At)).
* pose proof(remaining_writer_name f Writer Fee Account Other Code)as Last;specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Mut _ _ _ _ Path Ent)as(tx & Ts & Pub & _ & Commit).
exists tx;split;[exact Ts|split;[exact Pub|split;[|exact Commit]]].
intros x At;exact(Query(strlit "get_account")x eq_refl(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)At)).
Qed.
Theorem ready_loop_setter_facts {F}(start en:state 64 F) ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body en ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body en decode_call v ->guest_arenas v) ->
warm_registration en ->ready_authorization_writer_inputs en ->
forall gate written second site s xs,
lreach deleg_body en after_set_for gate ->lreach after_set_for gate site s ->
pair_setter site=true ->calls_here site(strlit "htab_set")xs ->
w2n written+88<=w2n second ->has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
authorization_tables gate written second ->authorization_tables s written second /\
forall b ls rt tab key,QJ.entry_call s(strlit "htab_set")xs b ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "t")tab ->has_word s(strlit "authority")key ->
authorization_array_end s tab<=w2n key.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose(P:=fun x:state 64 F=>authorization_tables x written second).
assert(Codes:forall q args,calls_here q(strlit "get_code")args ->reached_code_catalog after_set_for gate q args written second).
{ intros q args Call;exact(Inputs gate written second Prefix Order W S q (strlit "get_code") args
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Call ltac:(discriminate)). }
pose proof(ready_gate_query_registration en gate written second Inputs Prefix Order W S)as Queries.
assert(Rules:forall iter,lreach after_set_for gate authorization_iteration iter ->P iter ->
(forall p,pair_leaf p=true ->ProofBatch0063.Qmg.preserves_lexical_phrase authorization_iteration iter P p) /\
(forall p f args,pair_callee f=true ->calls_here p f args ->preserves_lexical_invocation authorization_iteration iter P p f args)).
{ intros iter Iter Initial.
refine(pair_phrase_rules start iter authorization_iteration written second M
(reached_trans _ _ _ _ _ _ Gate(lreach_reached _ _ _ _ Iter))ltac:(lia) _).
intros q f args Write Call u b ls rt r t LocalPath Pair Ent Run Good.
pose proof(join_lexical_paths _ _ _ _ _ _ Iter LocalPath)as Full.
destruct(classic(f=strlit "htab_set"))as[->|Other].
- exact(proj1(direct_setter_peer_end start gate q args written second M Base Gate Order W S Call
u b ls rt r t Full Pair Ent Run Good (fun tab key=>iteration_direct_order start en gate iter u ev written second q args b ls rt tab key
M Base Root Ev Low Room Prefix Warm W S Zero Order Call Iter Initial LocalPath Cs Arena Queries Codes Ent))).
- destruct(fee_entry f)eqn:Fee.
+ exact(proj1(fee_preserves_array_end en gate ev written second written q f args(path_mapped _ _ _ _ M Root)Ev Low Room Prefix
ltac:(lia)(or_introl eq_refl) Fee u b ls rt r t Full Pair Ent Run)).
+ exact(ready_warm_pair_writers start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second Prefix Order W S
q f args Write Fee Call Other u b ls rt r t Full Pair Ent Run Good). }
destruct iteration_traversal_checks as(_ & _ & Only & _ & Inside & Check & Scope).
assert(Each:forall iter,lreach after_set_for gate authorization_iteration iter ->P iter).
{ intros iter Visit;apply(iteration_entry_pair gate iter written second Mg ltac:(lia) Init);[|exact Visit].
intros x At r t Initial Run Flow;destruct(Rules x At Initial)as(Leaves & Calls).
exact(mapped_lexical_check authorization_iteration x P pair_leaf pair_callee
(path_mapped _ _ _ _ Mg(lreach_reached _ _ _ _ At))
(fun x y _=>pair_same_data x y written second ltac:(lia)) Leaves Calls Check r t Initial Run Flow). }
destruct(lexical_enclosing_site iteration_binding pair_setter after_set_for gate s site Inside Path Mark)
as(body & iter & Bind & Visit & LocalPath).
assert(In:List.In body(List.filter iteration_binding(subs after_set_for)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]].
pose proof(Each iter Visit)as Initial;destruct(Rules iter Visit Initial)as(Leaves & Calls).
split.
2:{ intros b ls rt tab key Ent T K;exact(iteration_direct_order start en gate iter s ev written second site xs b ls rt tab key
M Base Root Ev Low Room Prefix Warm W S Zero Order Here Visit Initial LocalPath Cs Arena Queries Codes Ent T K). }
exact(observed_marked_heap authorization_iteration iter P (fun x y=>pair_same_data x y written second ltac:(lia))
pair_leaf pair_setter pair_callee site s (path_mapped _ _ _ _ Mg(lreach_reached _ _ _ _ Visit))
Check Scope Leaves Calls Initial LocalPath Mark).
Qed.
Theorem ready_loop_pair_carry {F}(start en:state 64 F) ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body en ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body en decode_call v ->guest_arenas v) ->
warm_registration en ->ready_authorization_writer_inputs en ->local_pair_carry en.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
exact(proj1(ready_loop_setter_facts start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs
gate written second site s xs Prefix Path Mark Here Order W S Init)).
Qed.
Lemma ready_writer_clock {F} root (start:state 64 F) lower:
lower<=clock(snd(evaluate(root,start))) ->
forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(reached_return_time _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn [snd] in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
Lemma ready_writers_above_exit {F}(en:state 64 F) lower:
lower<=clock(snd(evaluate(deleg_body,en))) ->
ready_timed_delegation_sites lower en ->ready_timed_delegation_sites 0 en.
Proof.
intros End (R & Old & J0 & Dt & Wm).
pose proof(ready_writer_clock _ _ _ End)as Time.
split;[|split;[|split;[|split]]].
- intros gate g u A B _ C.
exact(R gate g u A B (Time _ _ (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ A) B)) C).
- unfold ready_timed_gate_mutations in *.
intros gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
pose proof(lreach_reached _ _ _ _ Gate)as G.
destruct(bool_decide(f=strlit "get_code"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "htab_set"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:?;[exact Old|].
destruct(account_query f)eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nc.
+ intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q & C);split;[exact Q|].
pose proof(reached_trans _ _ _ _ _ _ G(lreach_reached _ _ _ _ At))as Site.
assert(Fun:f=strlit "increment_nonce")by (apply bool_decide_spec in Nc;exact Nc).
rewrite Fun in Here.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
intros x X _;exact(C x X(Time _ _ (reached_trans _ _ _ _ _ _ Run X))).
+ intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx & Ts & J & Q & C).
pose proof(reached_trans _ _ _ _ _ _ G(lreach_reached _ _ _ _ At))as Site.
assert(Fun:f=strlit "set_code")by (eapply remaining_writer_name;eassumption).
rewrite Fun in Here.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
* intros v x tab hash V H X K T _;exact(J v x tab hash V H X K T
(Time _ _ (reached_trans _ _ _ _ _ _ Run(reached_trans _ _ _ _ _ _ V X)))).
* intros x X _;exact(C x X(Time _ _ (reached_trans _ _ _ _ _ _ Run X))).
- intros u At _;exact(J0 u At(Time _ _ At)).
- intros u At _;exact(Dt u At(Time _ _ At)).
- intros site u xs b ls rt At Here Enter e _.
exact(Wm site u xs b ls rt At Here Enter(Time _ _ (entry_reached _ _ _ _ _ _ _ _ _ At Here Enter))).
Qed.
End Qbwm.

Module QaE9.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QeY Qbt QcR Qg7 QJ Qaf Qan QbC Qag QN Qa9 QfG Qa4 Qyn.


Open Scope N_scope.
Import Qmg QQ Qab Qaa Qbg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ1 Qbt QeY Qag Qab QQ QG Qaf QJ Qan Qaa.
Open Scope N_scope.

Import QG9 Qjx Qbp Qcc QN QT QaY QbC Qa4 QdO Qbg Qao.

Import Qvk Q4d Qa9 QeY Qac Qag.
Local Opaque evaluate guest_table guestAst.
 
Section Site.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(callee:funname->bool).
Hypothesis M:mapped en.
Hypothesis Same:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a s o t,phrase a=true ->lreach root en a s ->evaluate(a,s)=(o,t) ->launch_flow o ->cut<=clock t ->P s ->P t.
Hypothesis Calls:forall a f xs u b ls rt o t,callee f=true ->lreach root en a u ->calls_here a f xs ->QJ.entry_call u f xs b ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->finish_or_error o ->cut<=clock t ->P call ->P t.

Lemma lexical_done p s o t:invariant_check phrase callee p=true ->lreach root en p s ->evaluate(p,s)=(o,t) ->launch_flow o ->cut<=clock t ->P s ->P t.
Proof.
intros Ok At Run Flow Cut Ps.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Ms.
refine(mapped_lexical_check p s P phrase callee Ms Same _ _ Ok o t Ps Run Flow).
- intros a Hit u r z Lex Pu E Fl;pose proof(reached_return_time _ _ _ _(lreach_reached _ _ _ _ Lex))as Time.
rewrite Run,E in Time;cbn[snd]in Time;exact(Atom a u r z Hit(join_lexical_paths _ _ _ _ _ _ At Lex)E Fl ltac:(lia)Pu).
- intros a f xs Ok1 Here u b ls rt r z Lex Pu Enter E Fl.
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lex)Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Calls a f xs u b ls rt r z Ok1(join_lexical_paths _ _ _ _ _ _ At Lex)Here Enter E Fl ltac:(lia)
(Same u(set_locals ls(dec_clock u))(path_mapped _ _ _ _ Ms(lreach_reached _ _ _ _ Lex))eq_refl eq_refl eq_refl Pu)).
Qed.
Lemma child_clock p (s:state 64 F) q u:child_run p s q u ->clock u<=clock s.
Proof.
destruct 1;cbn[set_var set_locals dec_clock set_clock clock];try lia;
repeat match goal with E:evaluate _=_|-_=>apply evaluate_clock in E;cbn[set_var set_locals dec_clock set_clock clock]in E end;lia.
Qed.
Definition in_phrase q u:=exists a v,phrase a=true /\lreach root en a v /\cut<=clock v /\P v /\reached a v q u.
Definition in_callee q u:=exists a v f xs b ls rt,callee f=true /\lreach root en a v /\calls_here a f xs /\
QJ.entry_call v f xs b ls rt /\let call:=set_locals ls(dec_clock v)in cut<=clock call /\P call /\reached b call q u.
Theorem lexical_site q u:invariant_check phrase callee root=true ->P en ->reached root en q u ->cut<=clock u ->
(lreach root en q u /\invariant_check phrase callee q=true /\P u) \/in_phrase q u \/in_callee q u.
Proof.
intros Check Init At;induction At as[|p s q u At IH Edge];intro Cut;[left;split;[apply lr0|auto]|].
pose proof(child_clock _ _ _ _ Edge)as Le.
destruct(IH ltac:(lia))as[(Lex & Ok & Ps)|[(a & v & Hit & Lex & Cv & Pv & In)|(a & v & f & xs & b & ls & rt & Hit & Lex & Here & Enter & Cv & Pv & In)]].
2:{ right;left;exists a,v;split;[exact Hit|split;[exact Lex|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]. }
2:{ right;right;exists a,v,f,xs,b,ls,rt;split;[exact Hit|split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]]]. }
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(phrase p)eqn:Hit.
{ right;left;exists p,s;split;[exact Hit|split;[exact Lex|split;[lia|split;[exact Ps|exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge)]]]]. }
destruct(child_cases _ _ _ _ Edge)as[Step|(f & xs & ls & rt & Here & Enter & ->)].
2:{ right;right;exists p,s,f,xs,q,ls,rt;split.
- destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[invariant_check]in Ok;rewrite Hit in Ok.
+ lazymatch type of Ok with(match ?k with _=>_ end)=true=>destruct k as[[dst[h|]]|]end;try discriminate;apply andb_true_iff in Ok;exact(proj2 Ok).
+ apply andb_true_iff in Ok;exact(proj1 Ok).
- split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cut|split;[exact(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)|apply reached_root]]]]]. }
left;split;[exact(lrs _ _ _ _ _ _ Lex Step)|].
pose proof Step as Step0;destruct Step;cbn[invariant_check]in Ok;rewrite Hit in Ok;repeat rewrite andb_true_iff in Ok.
- exact(conj Ok(Same s(set_var x val s)Ms eq_refl eq_refl eq_refl Ps)).
- exact(conj(proj1 Ok)Ps).
- exact(conj(proj2 Ok)(lexical_done _ _ _ _(proj1 Ok)(lrs _ _ _ _ _ _ Lex(l_seql _ _ _))H I Cut Ps)).
- destruct Ok as[A B];destruct(negb _);auto.
- exact(conj(proj2 Ok)(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- destruct Ok as[Ord Body];split;[cbn[invariant_check];now rewrite Hit,Ord,Body|].
destruct H3 as[->|Next];[|subst r;pose proof(byte_flow_sound p Ord _ _ _ H2)as Exit;contradiction].
exact(lexical_done _ _ _ _ Body(lrs _ _ _ _ _ _ Lex(l_wbody _ _ _ _ H H0 H1))H2 I Cut(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- discriminate.
- destruct Ok as[K B];split;[exact B|].
pose proof(entry_reached _ _ _ _ f args _ _ _ At(conj eq_refl eq_refl)H)as Inside.
refine(Same u(set_var key val(set_locals(locals s)u))(mapped_preserved _ _ _ _ H0(path_mapped _ _ _ _ M Inside))eq_refl eq_refl eq_refl _).
exact(Calls _ f args s body ls rt _ u K Lex(conj eq_refl eq_refl)H H0 I Cut(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)).
Qed.
End Site.
End QaE9.

Module QbkE.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QeY Qbt QcR Qg7 QJ Qaf Qan QbC Qag QN Qa9 QfG Qa4 Qyn.


Open Scope N_scope.
Import Qmg QQ Qab Qaa Qbg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ1 Qbt QeY Qag Qab QQ QG Qaf QJ Qan Qaa.
Open Scope N_scope.

Import QG9 Qjx Qbp Qcc QN QT QaY QbC Qa4 QdO Qbg Qao.

Import Qvk Q4d Qa9 QeY Qac Qag.
Local Opaque evaluate guest_table guestAst.
Import QaE9.
Local Opaque evaluate guest_table guestAst.
Import Q1f.
Local Opaque evaluate guest_table guestAst.
 
Lemma inside_seq {F} p q (s:state 64 F) r u:reached(Seq p q)s r u ->
r=Seq p q \/reached p s r u \/exists m,evaluate(p,s)=(None,m) /\reached q m r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;[right;left;exact In|right;right;eexists;split;eassumption].
Qed.
Lemma inside_if {F} g p q (s:state 64 F) r u:reached(If g p q)s r u ->
r=If g p q \/exists w,eval s g=Some(ValWord w) /\((w<>n2w 0 /\reached p s r u) \/(w=n2w 0 /\reached q s r u)).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in In;[apply bool_decide_spec in Z;right;auto|].
left;split;[intro E;subst w;vm_compute in Z;discriminate Z|exact In].
Qed.
Lemma inside_dec {F} x sh e p (s:state 64 F) r u:reached(Dec x sh e p)s r u ->
r=Dec x sh e p \/exists val,eval s e=Some val /\sh=shape_of val /\reached p(set_var x val s)r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|auto].
Qed.
Lemma inside_bind {F} key sh f args tail (s:state 64 F) r u:reached(DecCall key sh f args tail)s r u ->
r=DecCall key sh f args tail \/exists b ls rt,QJ.entry_call s f args b ls rt /\
(reached b(set_locals ls(dec_clock s))r u \/exists val z,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\shape_of val=rt /\reached tail(set_var key val(set_locals(locals s)z))r u).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;do 3 eexists;(split;[eassumption|]);[left;exact In|right;do 2 eexists;repeat split;try eassumption].
Qed.
Lemma inside_call {F} dst f args (s:state 64 F) r u:reached(Call(Some(dst,None))f args)s r u ->
r=Call(Some(dst,None))f args \/exists b ls rt,QJ.entry_call s f args b ls rt /\reached b(set_locals ls(dec_clock s))r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;do 3 eexists;split;eassumption.
Qed.
Lemma inside_assign {F} k x e (s:state 64 F) r u:reached(Assign k x e)s r u ->r=Assign k x e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & _)];[reflexivity|inversion Edge]. Qed.
Lemma inside_skip {F} (s:state 64 F) r u:reached Skip s r u ->r=Skip.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & _)];[reflexivity|inversion Edge]. Qed.
Lemma inside_return {F} e (s:state 64 F) r u:reached(panLang.Return e)s r u ->r=panLang.Return e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & _)];[reflexivity|inversion Edge]. Qed.
End QbkE.

Module Qdwe.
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
Import SourceSemantics Parameters.
Import Qaj QaD Qcf QQB QaT Qat QZ Qag Qbp Qgt QCn Qba QU QY QbrZ Qa60 QbLk Qae2 Qagn Qn4 Qkj SiteEm Qa9 Qdb QJ Qan Qaf QG QQ QT QN Qab Qlr Qdv QbkE QMR QbQe QjT QdO Qay QaPR.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Definition destroy_write(q:prog 64):bool:=destruction_mark_setter q ||
(bool_decide(List.length(ep_subs q)=List.length(ep_subs(journal_root true))) &&bool_decide(ep_callees q=ep_callees(journal_root true))).
Definition destroy_lookup:=match destroy with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition destroy_after:=match destroy_lookup with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition destroy_guard:=match destroy_after with Seq p _=>p|_=>panLang.Skip end.
Definition destroy_rest:=match destroy_after with Seq _ p=>p|_=>panLang.Skip end.
Definition lookup_members:=Eval vm_compute in Nat.iter 14(fun l=>List.nodup mlstring_eq_dec(l++List.flat_map(fun f=>ep_callees(ep_bodyof f))l))[strlit "htab_get"].
Definition in_lookup(f:funname):bool:=existsb(fun g=>bool_decide(f=g))lookup_members.
Lemma lookup_excludes:forallb(excluded_entry destroy_write in_lookup)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example destroy_shape:destroy=Dec(strlit "outer")One(panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]))destroy_lookup.
Proof. reflexivity. Qed.
Example lookup_shape:destroy_lookup=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]destroy_after.
Proof. reflexivity. Qed.
Example after_shape:destroy_after=Seq destroy_guard destroy_rest.
Proof. reflexivity. Qed.
Example guard_shape:destroy_guard=If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Proof. reflexivity. Qed.
Example destroy_plain:forallb(fun q=>negb(destroy_write q))[destroy;destroy_lookup;destroy_after;destroy_guard;panLang.Return(panLang.Const(n2w 0));panLang.Skip]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma guard_returns {F}(s m:state 64 F):FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]) ->evaluate(destroy_guard,s)=(None,m) ->False.
Proof.
intros Miss Run;rewrite guard_shape in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run;rewrite Miss in Run.

change((Some(panSem.Return(ValWord(n2w 0:word 64))),empty_locals s)=(@None(panSem.result 64),m))in Run;discriminate Run.
Qed.
Theorem empty_destroy_quiet {F}(s:state 64 F)q u:mapped s ->empty_transaction_storage s ->reached destroy s q u ->destroy_write q=true ->False.
Proof.
intros M(ts & tab & Ts & (Dom & Stored) & Empty)At Want.
pose proof destroy_plain as Plain;cbn[forallb]in Plain;repeat rewrite andb_true_iff in Plain;destruct Plain as(P1 & P2 & P3 & P4 & P5 & P6 & _).
rewrite destroy_shape in At;destruct(inside_dec _ _ _ _ _ _ _ At)as[Eq|(v & LoadedValue & _ & In)].
{ rewrite<-destroy_shape in Eq;rewrite Eq in Want;rewrite Want in P1;discriminate P1. }
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Ts in LoadedValue.
change(mem_load One (ts+(n2w 32+n2w 0))%w (memaddrs s)(memory s)(structs s)=Some v)in LoadedValue.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue];unfold gas_cell in Stored;rewrite Stored in LoadedValue;injection LoadedValue as <-.
set(entry:=set_var(strlit "outer")(ValWord tab)s)in *.
rewrite lookup_shape in In;destruct(inside_bind _ _ _ _ _ _ _ _ In)as[Eq|(pc & ls & rt & Enter & In1)].
{ rewrite<-lookup_shape in Eq;rewrite Eq in Want;rewrite Want in P2;discriminate P2. }
assert(C:panSem.code entry=guest_table)by exact(proj1 M).
destruct In1 as[In1|(old & z & Get & _ & _ & In1)].
{ pose proof(excluded_reach destroy_write in_lookup lookup_excludes pc(set_locals ls(dec_clock entry))q u C
(excluded_body destroy_write in_lookup lookup_excludes entry(strlit "htab_get")_ pc ls rt C Enter ltac:(vm_compute;reflexivity))In1)as Y;rewrite Want in Y;discriminate Y. }
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument entry(strlit "htab_get")_ pc ls rt _ _ _ 0%nat(strlit "t")(Var Local(strlit "outer"))C Enter Fn eq_refl eq_refl)as(w0 & -> & V0 & K0).
destruct(checked_scalar_call_argument entry(strlit "htab_get")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))C Enter Fn eq_refl eq_refl)as(w1 & _ & _ & K1).
assert(T:eval entry(Var Local(strlit "outer"))=Some(ValWord tab))by(apply bind_same).
rewrite T in V0;injection V0 as <-.
pose proof(empty_get_returns_value(set_locals ls(dec_clock entry))z tab(ValWord w1)old C K1 K0 Empty Get)as ->.
set(cont:=set_var(strlit "m")(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])(set_locals(locals entry)z))in *.
assert(Miss:FLOOKUP(locals cont)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite after_shape in In1;destruct(inside_seq _ _ _ _ _ In1)as[Eq|[In2|(m & Run & _)]].
- rewrite<-after_shape in Eq;rewrite Eq in Want;rewrite Want in P3;discriminate P3.
- rewrite guard_shape in In2;destruct(inside_if _ _ _ _ _ _ In2)as[Eq|(w & _ & [(_ & In3)|(_ & In3)])].
+ rewrite<-guard_shape in Eq;rewrite Eq in Want;rewrite Want in P4;discriminate P4.
+ rewrite(inside_return _ _ _ _ In3)in Want;rewrite Want in P5;discriminate P5.
+ rewrite(inside_skip _ _ _ In3)in Want;rewrite Want in P6;discriminate P6.
- exact(guard_returns _ _ Miss Run).
Qed.
Example delete_is_a_write:destroy_write(journal_root true)=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem empty_destroy_no_delete {F}(s u:state 64 F):mapped s ->empty_transaction_storage s ->reached destroy s(journal_root true)u ->False.
Proof. intros M E At;exact(empty_destroy_quiet s _ u M E At delete_is_a_write). Qed.
Theorem empty_destroy_no_mark {F}(s u:state 64 F)site:mapped s ->empty_transaction_storage s ->reached destroy s site u ->destruction_mark_setter site=true ->False.
Proof. intros M E At K;refine(empty_destroy_quiet s site u M E At _);unfold destroy_write;rewrite K;reflexivity. Qed.
End Qdwe.

Module Qbwn.
Import QaSb Qbwm.
Import QMR Qdwe.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbyL QahJ QbyK QanJ Qanm Qa4t QamA Qag4 QbQe Qaj QbCq QbGY Q6k Qbo1 QalT QbfC Qbmz Qae2 Qagn Qn4 QaPR QJ Qan Qaf QG QaQ QaE QQ QT QN Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QbG0.
Import Qbr2.
Definition empty_authorization_source_rows {F}(en:state 64 F):=
(forall u,reached deleg_body en (journal_root false)u ->
exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall writer,reached deleg_body en(function_body guestFn_destroy_storage)writer ->empty_transaction_storage writer) /\
warm_registration en /\ready_physical_writer_inputs en /\
(external_setter_rows en (fun _=>True) \/
code_mark_registration en /\external_setter_rows en (fun x=>x<>gas_load(strlit "ts")40)).

Import SourceSemantics Parameters.
Import QhN Qav Qak QpH QrF Qax.
Theorem empty_authorization_source_rows_sound input ctxt s0 k en ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
(forall v,reached deleg_body en decode_call v ->guest_arenas v) ->authorization_recipient_seed en ->empty_authorization_source_rows en ->authorization_table_inputs en.
Proof.
intros D start Root Active Low Room Arena Seed (Journal & Destroy & Warm & Nonfee & Insert);assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D));pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(initialized_recipient_key input ctxt s0 k en D Root Seed)as Keys.
pose proof(ready_loop_pair_carry start en ev Active Low Room M (declaration_base _ _ _ D) Root
(declared_workspace_zero _ _ D)(QpH.installed_root_constants _ _ _ _ D) Arena Warm (ready_physical_writer_inputs_sound input ctxt s0 k en D Root Nonfee))as Carry;split.
- intros del u At;destruct del.
+ destruct(delegated_destroy_origin en u (proj1 Me)At)as(writer & Prior & Path).
exfalso;exact(empty_destroy_no_delete writer u (path_mapped _ _ _ _ Me Prior)(Destroy writer Prior) Path).
+ destruct(Journal u At)as(bs & tx & msg & fence & first & owns & log & Rows & Own & G).
exact(delegated_jset_layout en u bs tx msg fence first owns log(proj1 Me)At Rows Own G).
- intros site s xs b ls rt Visit H Fw S R Enter.
destruct(classic(exists k v,xs=[gas_load(strlit "ev")168;k;v]))as[(k1 & v & ->)|Cold].
{ exact(registered_warm_setter start en s site k1 v b ls rt M Root Warm Visit H Enter). }
destruct(classic(exists key value,xs=[gas_load(strlit "ts")40;key;value]))as[CodeMark|NoCode].
{ destruct CodeMark as(key & value & ->);destruct Insert as[Legacy|(Rows & _)].
- apply(remaining_setter_rows en s site _ b ls rt Me Visit H Fw S R Enter).
intros x key' value' [= <- <- <-];apply(Legacy site s _ key value b ls rt Visit H Fw S R Enter).
+ destruct site;try contradiction;destruct H as[-> ->];reflexivity.
+ discriminate.
+ discriminate.
+ exact Logic.I.
- exact(registered_code_mark input ctxt s0 k en site s key value b ls rt D Root Rows Visit H Enter). }
apply(remaining_setter_rows en s site xs b ls rt Me Visit H Fw S R Enter).
intros x key value ->;destruct(classic (x=gas_load(strlit "ts")24))as[->|Other].
+ assert(Mark:destruction_mark_setter site=true)by(destruct site;try contradiction;destruct H as[-> ->];reflexivity).
destruct(delegated_destroy_site destruction_mark_setter en s site (proj1 destruction_mark_scope)(proj2 destruction_mark_scope) (proj1 Me) Visit Mark)as(w & Hit & Path).
exfalso;exact(empty_destroy_no_mark w s site (path_mapped _ _ _ _ Me Hit)(Destroy w Hit) (Qa9.lreach_reached _ _ _ _ Path) Mark).
+ destruct(pair_setter site)eqn:Pair.
2:{ assert(ColdRow:x<>gas_load(strlit "ev")168)by(intros ->;apply Cold;eauto).
destruct Insert as[Legacy|(_ & Rows)].
- exact(Legacy site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow Logic.I).
- apply(Rows site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow);intros ->;apply NoCode;eauto. }
pose proof(pair_setter_name site x key value H Pair)as LocalArg.
destruct LocalArg as(name & -> & N);exact(local_authorization_rows input ctxt s0 k en site s name key value _ D Root Keys Carry Visit H S R N).
Qed.

Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbyL QahJ QbyK QanJ Qanm Qa4t QamA Qag4 QbQe Qaj QbCq QbGY Q6k Qbo1 QalT QbfC Qbmz Qae2 Qagn Qn4 QaPR QJ Qaf QG QaQ QaE QQ QT QN Qaa Qab.
Import QbG0.
Import QbdK Qbr2 QbVM QpZ Qad Qan Qa9 Qdb QjT Qdv.
Import QbVS.
Theorem empty_delegation_reader_rows {F}(en:state 64 F):
code en=guest_table ->
(forall u,reached deleg_body en (journal_root false)u ->
exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) ->
(forall writer,reached deleg_body en(function_body guestFn_destroy_storage)writer ->empty_transaction_storage writer) ->
warm_registration en ->ready_physical_writer_inputs en ->code_mark_registration en ->account_mark_registration en ->empty_authorization_source_rows en.
Proof.
intros C Journal Destroy Warm Physical Code Account.
exact(conj Journal(conj Destroy(conj Warm(conj Physical(or_intror(conj Code(account_entries_supply_rows en C Account))))))).
Qed.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qbvu QbGX Qbvv Q4z QDZ QbVS QbG0 QYa Qn4 QbdK Qaws QbQc Qaw QfB Qas QaQ QG Qaf QJ Qa9 Qdb QT QN QU Qdv Qaz Qan.
Import Qbr2 QbQe QbCq QahJ QaPR QaE QdI Qbmz QbVM QanJ Qak QQ Qaa.
Import finite_map.
Import QbRS.
Theorem empty_delegation_catalog_rows input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->reader_catalogs en ->ready_gate_mutations en ->
(forall u,reached deleg_body en (journal_root false)u ->
exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) ->
(forall writer,reached deleg_body en(function_body guestFn_destroy_storage)writer ->empty_transaction_storage writer) ->
warm_registration en ->empty_authorization_source_rows en.
Proof.
intros D start Root Cats Mut Journal Destroy Warm.
pose proof(path_code QG.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Root)as C.
destruct(reader_catalog_registrations en C Cats)as(Reads & Accounts & Codes).
exact(empty_delegation_reader_rows en C Journal Destroy Warm
(ready_gate_reader_writers input ctxt s0 k en D Root Reads Mut) Codes Accounts).
Qed.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QaNn QmH Qah Qcn QaK Qag Qaq Qbr2 Qbo1 Qa60 Q3y Qae2 Qagn Qn4 QaPR Qaa QJ Qan Qaf QG QdO Qazy QbdH QQ QN QT Qarn Qab Qav Qak Qxx Qao Qd3 QY QCH Q5R QxB.
Import QaHK Qax QrF Q0p QbH QQR QPM QaDU Qd6 Qca QPj QF4 QGk QYB.
Import QaS QeQ Qai Qc7 Qa1W QaZo Qxr.
Import Qjz.
Definition empty_depth_authorizations {F}(en:state 64 F):=forall ev msg te count,
active_child en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->gas_cell en msg 8=panSem.Word te ->
gas_cell en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,
reached depth_prepare en deleg_body entry ->depth_recipient_words en msg /\empty_authorization_source_rows entry.

Theorem empty_local_delegation_frame input ctxt s0 k en entry ev msg addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
empty_depth_authorizations en ->reached QG.entry_call start depth_prepare en ->
reached depth_prepare en deleg_body entry ->guest_arenas en ->active_child en ev ->scratchStart<=w2n ev ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->scratch_order(w2n addr)(globals en) ->
(forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w) ->table_writes_separate deleg_body entry addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order Away.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(delegation_requires_authorizations en entry ev msg Me Ev Cells Message Deleg)as(te & count & Te & Count & Pos).
destruct(Raw ev msg te count Ev Low (proj1 Cells) Message Ext Te Count Pos entry Deleg)as(Recipient & Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(depth_recipient_seed en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(authorization_table_inputs_sound input ctxt s0 k entry D At
(empty_authorization_source_rows_sound input ctxt s0 k entry ev D At Active Low (proj1 Cells)
(fun v V=>depth_observed_arenas start en v decode_call M (declaration_base _ _ _ D)Depth Arena
(reached_trans _ _ _ _ _ _ Deleg V)eq_refl) Seed Inputs))as Tables.
apply(delegation_nonhash_footprint input ctxt s0 k entry ev addr D At Active High Away).
intros q u f xs b ls rt Visit Here Class Diff Enter;destruct(delegation_cases f Class)as[->|[->|Other]].
- exact(heap_table_constructor_writes start u q xs b ls rt addr M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ At Visit) Here Enter High).
- exact(delegation_nibble_writes input ctxt s0 k entry q u xs b ls rt addr D At Visit Here Enter High).
- exact(authorization_writer_sound input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order
(layout_writer_sites entry (path_code _ _ (proj1 M) _ _ At) Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.
End Qbwn.

Module QcDp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q99 QahI QLw Qaa1 QaiP Qn4 Qbw Qae2 QUB Qxj Qbp Qad Qae Qlr Qdv QG Qaa Qaf QJ Qan Qa9 Q7F QdR QU Qay Qbc Qdb QxB QzM QP8 QQ QN QT Qab Qav Qak.

Import extra.
Import Qau Qagn QanI QtS QYa.
Import Qcj Qag4 QalT Qhv Qbj Qar Qam Qg5 QaX.
Import QaoV QamA Qaec QXI QaeN Qcc Qjx QeY Qmg Qag Qac QbC Qbg QbP.
Import Qbo Qanm QmH Qnh Qvn Qah Qcn QcO QZ Qb5 QPi Qvk.
Import Qar5 QanJ QafJ QxX Qb0 QGv QY Qcq.
Import Qcae QaxQ Qbm QbX QaV QbH Qe8 Qaj Qjd Qef Qbas Qlr QjT Qcr QaH QdO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ Qyr QaDU QtL QaQ Qbm QaS Qah Qi7 Qai Qc7 Qk3 QY QeQ QJ Qaf QG Qag QQ QN QT Qab QeC Qbn Qad QaC Qae Qak QU.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qbav Qeq Qd3 QaP QaK Qcn QmH.

Import QaZo.
Import Qa1W Qbd6 Qag4 Qa4t QYB Qca QbA QKw Qbs Qbg Qkw Qep Qn4 Qa9 Qan QaDU.

Import Qav QrJ QcU QaZF Qxr Qa65 Qu0 Qa5P QcI Qfe Qa5 QaZ Qv5.
Import Qb4O Qbvv Q4z QbdK Qaws QaPR QaE QdI Qbvu Qaa Qdb QHB Qaw Qas.

Import QbRS Qjz QbyK QbyL QbGX QbCq QahJ QDZ QYa.
Local Opaque evaluate guest_table guestAst.

Import Qa4V QaY Qa9 QdO.
Import panProps.
Import Lia.

 
Lemma writer_clock {F} root (start:state 64 F) lower:
lower<=clock(snd(evaluate(root,start))) ->
forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(reached_return_time _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn [snd] in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
End QcDp.

Module QaTf.
Import QaSb Qbwm.
Import Qbwn.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QaDU QaNn QmH Qah Qcn QaK Qag Qaq Qca Qbr2 Qbo1 Qa60 Q3y Qae2 Qagn Qn4 QaPR Qaa QJ Qan Qaf QG QPj QdO Qazy QbdH QQ QN QT Qarn Qab Qav Qak Qxx Qao Qd3 QY QCH Q5R QxB.
Open Scope N_scope.
Local Opaque evaluate.

Import QaHK Qax QrF Q0p QbH QQR QPM QaDU Qd6 Qca QPj QF4 QGk QYB.
Import QaS QeQ Qai Qc7 Qa1W QaZo Qxr.
Import Qjz QcDp Qa4V QaY QbRS.
Open Scope N_scope.
Definition exited_authorizations {F}(start:state 64 F)lower:=forall prep en,
reached QG.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
lower+1<=clock(snd(evaluate(preparation,prep))) ->empty_depth_authorizations en.

Theorem catalog_exited_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
invocation_warming_catalogs start(lower+1) ->creation_authorization_environment start(lower+1) ->
ready_timed_writer_sites start(lower+1) ->exited_authorizations start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same ClockEnd ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(reached_return_time _ _ _ _ ToEntry)as Bound.
destruct(ready_timed_at_zero entry(ready_writers_above_exit entry (lower+1) (N.le_trans _ _ _ ClockEnd Bound)
(Writers prep en entry At Step Same Visit)))as(Cat & Gate & J & Dt & W).
exact(empty_delegation_catalog_rows input ctxt s0 k entry D (reached_trans _ _ _ _ _ _ At ToEntry) Cat Gate J Dt W). }
exact(prepared_positive_recipient input ctxt s0 k prep en lower ev msg te count D U P
(catalog_open_recipients start (lower+1) M (declaration_base _ _ _ D) U P Catalog Create)
At Time Same Active Msg Te Cnt Pos).
Qed.
End QaTf.

Module QtZ.
Import Lia.
Import Base.
Import string.
Import mlstring.
Import panSem panProps.
Import QG QJ Qaf Qe2 Qan Qag QbKa QSz Qcr Qea QhK Qa4 QaY QdO QQ Qai.
Local Open Scope N_scope.
Local Opaque evaluate.

 
Definition setter_tables_from {F}(start:state 64 F)(c:N):Prop:=
forall en r fin,reached QG.entry_call start dispatch_body en ->
evaluate(dispatch_body,en)=(r,fin) ->finish_or_error r ->c<=clock fin+1 ->
forall site s xs b ls rt,reached dispatch_body en site s ->calls_here site(strlit "htab_set")xs ->
QJ.entry_call s(strlit "htab_set")xs b ls rt ->c<=clock s ->
forall field h tab key,field_table_entry(set_locals ls(dec_clock s))field h tab key ->
bounded_setter_table(set_locals ls(dec_clock s))tab \/reusable_setter_table(set_locals ls(dec_clock s))tab.

 
Definition setter_tables_at_cuts {F}(start:state 64 F):Prop:=
forall lower,unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->setter_tables_from start(lower+1).

Lemma setter_tables_up {F}(start:state 64 F) c d:
c<=d ->setter_tables_from start c ->setter_tables_from start d.
Proof.
intros Le H en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter Time.
exact(H en r fin At Run Flow ltac:(lia) site s xs b ls rt Hit Here Enter ltac:(lia)).
Qed.

Lemma setter_tables_next {F}(start:state 64 F) c:setter_tables_from start c ->setter_tables_from start(c+1).
Proof. exact(setter_tables_up start c (c+1) ltac:(lia)). Qed.

Lemma setter_tables_untimed {F}(start:state 64 F) c:
reached_dispatch_setter_tables start ->setter_tables_from start c.
Proof.
intros H en r fin At _ _ _ site s xs b ls rt Hit Here Enter _.
exact(H en site s xs b ls rt At Hit Here Enter).
Qed.
 
Coercion setter_tables_untimed:reached_dispatch_setter_tables >-> setter_tables_from.

Lemma finished_inside {F} root(en fin s z:state 64 F) r q p:
evaluate(root,en)=(r,fin) ->reached root en p s ->evaluate(p,s)=(q,z) ->clock fin<=clock z.
Proof. intros Run Hit Inner;pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run,Inner in T;exact T. Qed.

Lemma last_inside {F} root(en s z:state 64 F) q p:
reached root en p s ->evaluate(p,s)=(q,z) ->clock(snd(evaluate(root,en)))<=clock z.
Proof. intros Hit Inner;pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Inner in T;exact T. Qed.

Lemma exit_inside {F} root(en fin s:state 64 F) r p:
evaluate(root,en)=(r,fin) ->reached root en p s ->clock fin<=clock(snd(evaluate(p,s))).
Proof. intros Run Hit;pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run in T;exact T. Qed.

 
Lemma call_above_exit {F} root(en fin s:state 64 F) r site f xs b ls rt:
evaluate(root,en)=(r,fin) ->reached root en site s ->calls_here site f xs ->
QJ.entry_call s f xs b ls rt ->clock fin+1<=clock s.
Proof.
intros Run Hit Here Enter.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[q z]eqn:E.
pose proof(finished_inside _ _ _ _ _ _ _ _ Run (entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter) E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Z;change(clock z<=clock s-1)in Z.
destruct Enter as(vs & _ & _ & Tick);lia.
Qed.

Lemma timed_setter_frames {F}(start en fin:state 64 F) r c addr:
setter_tables_from start c ->reached QG.entry_call start dispatch_body en ->
evaluate(dispatch_body,en)=(r,fin) ->finish_or_error r ->c<=clock fin+1 ->
reusable_dispatch_setters en addr.
Proof.
intros Sites At Run Flow Exit site s xs b ls rt Hit Here Enter field h tab key Fields;left.
pose proof(call_above_exit _ _ _ _ _ _ _ _ _ _ _ Run Hit Here Enter)as T.
exact(Sites en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter ltac:(lia) field h tab key Fields).
Qed.
End QtZ.

Module QcX2.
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
Import Qqz QvA Qb5 QeQ QrM.
Import Qab QZ QdO Q3y QQR.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QPj QaFs Q4T Qanf QagD.
Import QG6 Q3S Qj8 QN5 QaHK Qd6 Qax.
Import QabQ Q9F Qjw Qp8 Qm2.
Import QhD Q3y QQR Qxx QhK QSz.
Import Qjz.
Definition root_actions_at {F}(start en:state 64 F):=forall ev rec msg,
reached QG.entry_call start depth_prepare en ->singleton_root en ev rec ->
w2n rec+104<=w2n ev ->handler_frame_cells ev ->scratchStart<=w2n rec ->
w2n msg+176<=scratchStart ->gas_cell en ev 112=panSem.Word msg ->guest_arenas en ->depth_tag_actions en ev rec.
End QcX2.

Module QOg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QkC QFI QgR Qqi Qbf QbM Qct Qb4 QbB QaS QdL Qai QaO QEA Qjz QjI QhK QJ QrA QdE QN QAJ QG QaF.
Import Qm0.
Import QaCV QTK QaQ QeS.
Import Qap.
Import Quc Qum QF7 QH2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.


Lemma packet_prefix_lift {F}(P:state 64 F->Prop) head x:
live_history P head x ->live_history (fun u=>P u /\live_history P head u) head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run (conj La H) _).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.

Definition payment_packet {F}(start:state 64 F) bs tx msg fence first x:=
packet_full_head start x /\receipt_packet_stack x msg /\packet_owner x bs tx msg fence first /\receipt_order x.

 
End QOg.

Module QqY.
Import Qj4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkC QkG Q19 Qas QhB Qqi Qi0 Qij QiN QaU Qfs Qbf QbM Qc5 Qaj Qdm QaK Qak QeE QaE Qb4 QbB QQ QaS QcW QdL Qab Qte Quc Qai QaO QeI QwH QGx QEA Qjz QjI QhK QrG QJ Qac Qag QUE Q3N QKX QTK QF7 Qum QH2 Qqu Qaga QeS Qaa QN QAJ QG QaF QbD.
Import Qm0.
Import QOg.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Protected.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Definition storage_chains (x:state 64 F) :=
forall ev rec tail,current_chain x ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first x ((ev,rec)::tail).
Definition protected_driver (x:state 64 F) :=
packet_full_head start x /\receipt_packet_stack x msg /\packet_owner x bs tx msg fence first /\receipt_order x /\
storage_chains x.
End Protected.

 
Lemma stationary_chains (start x a u y:S) root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first:
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
nested_frames root stack ((ev,rec)::tail) ->spill_chain x ev rec ((ev,rec)::tail) ->
launch_chain start x root rec stack ->xinv ev rec tail l u ->observed_equal a u ev rec ->
storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Entry End Time Nest Spill Launch Xu Obs Su.
pose proof(xinv_data u y root stack ev rec tail l Nest (f_equal(@memory_globals _)End)(f_equal(@memaddrs 64 _)End)Xu)as Xy.
assert(O:observed_equal x y ev rec).
{ intros addr A;rewrite(f_equal(@memory 64 _)End:memory y=memory u),<- (f_equal(@memory 64 _)Entry:memory a=memory x);exact(Obs addr A). }
pose proof(proj1(proj1 Xy))as(Ey & Cy & _).
destruct(preserve_driver_chains start x y root stack ev rec tail Nest Spill Launch Time O)as(Sp & _).
intros e r rest (E' & R' & C').
unfold active_child in Ey;rewrite Ey in E';injection E' as <-;rewrite Cy in R';injection R' as <-.
pose proof(chain_determined y ev rec _ Sp _ C')as Eq;injection Eq as <-.
exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first u y _ End Su).
Qed.

Theorem protected_priced input ctxt s0 k (x a u y:S) bs pl rows n bo arr tx log buf msg fence first (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Price Fetch Call Before After (Full & Old & Owned & Order & Store).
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
pose proof(storage_priced input ctxt s0 k a u root stack ev rec tail op l bs pl rows n bo arr tx log buf msg fence first
D Site Price Fetch Ma Nest Xa Call Before After Ra Ca (receipt_order_frame x a Entry Order)
(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Entry (Store ev rec tail Cx)))as Su.
destruct(packet_owner_frame x a bs tx msg fence first Entry Owned)as(owns & Rt & _).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & _).
pose proof(receipt_order_frame x a Entry Order)as Ord.
pose proof(fun Q=>packet_priced input ctxt s0 k a u root stack ev rec tail op hp l Q D Site Price Fetch Ma Nest Xa Hp Hi Ca Call)as Step.
destruct(Step (above_message msg)(conj(packet_stack_frame x a msg Entry Old) Ord))as(Xu & Obs & _).
exact(stationary_chains start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Time Nest Spill Launch Xu Obs Su).
Qed.

Section Prefix.
Context (start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=protected_driver start bs pl rows n bo arr tx log buf msg fence first.
Definition payment_packets (Live:S->Prop):=
forall x,live_history Live head x ->enters_loop frame_guard x=true ->
lower+1<=clock x ->payment_packet start bs tx msg fence first x.
Definition storage_transitions (Live:S->Prop):=
forall x y j,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->
(cleanup_step(dec_clock x)y j ->storage_chains bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->storage_chains bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

Theorem protected_chains input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(lower<=clock head ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)) ->
payment_packets start head lower bs tx msg fence first Live ->
storage_transitions start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
forall z,live_history Live head z ->enters_loop frame_guard z=true ->lower<=clock z ->
storage_chains bs pl rows n bo arr tx log buf msg fence first z.
Proof.
intros D start At Before After Seed Packets Steps z History On Time.
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(proj2(proj2(proj2(proj2(Seed Time))))).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(QdL.frame_loop_enter x Enabled)as(w & Guard & NZ & Cl).
destruct(Packets x Previous Enabled ltac:(lia))as(Full & Stack & Owner & Order).
assert(Old:protected_driver start bs pl rows n bo arr tx log buf msg fence first x)
by exact(conj Full(conj Stack(conj Owner(conj Order(IH Enabled ltac:(lia)))))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(source_work_total statement_steps frame_iteration (dec_clock x))as(j & W).
destruct(Steps x y j Past Enabled Run On Time W Lx Previous (Ly On) Old)as(Clean & Other).
destruct(classic(cleanup_step(dec_clock x)y j))as[Finish|NC];[exact(Clean Finish)|].
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(pc & u & op & cost & Pc & Fetch & Call & _ & End & _)];[contradiction|].
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(classic(priced_stack_at a op))as[Price|Rest].
+ exact(protected_priced input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op D Site eq_refl End ltac:(lia) Price Fetch Call Before After Old).
+ exact(Other pc u op NC Pc Site Fetch Call End Rest).
Qed.

Theorem protected_sites input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(lower<=clock head ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)) ->
payment_packets start head lower bs tx msg fence first Live ->
storage_transitions start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
receipt_packet_cases start head lower bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live.
Proof.
intros D start At Before After Seed Packets Steps.
apply(storage_head_sites start head lower bs pl rows n bo arr tx log buf msg fence first Live);[lia|].
intros z _ On Time _ History.
exact(protected_chains input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D At Before After Seed Packets Steps z History On Time).
Qed.

Theorem placed_storage_initial input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
unpaired_releases_from QG.entry_call start(cut+1) ->saved_pair_words QG.entry_call start(cut+1) ->
cut<=clock head+1 ->root_structure head ->root_operand_placement head ->beacon_packet_fields head ->
(root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head) ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head) ((ev,rec)::tail)) ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head).
Proof.
intros D start At U P Low Root RootPlace Seed Head.
pose proof(singleton_banked start(initial_frames head)Root
(allocated_root_seed input ctxt s0 k cut head D U P At ltac:(lia)Root RootPlace))as Bank.
specialize(Head Root Seed).
split;[|split;[exact(receipt_packet_start head msg Root Seed)|]].
2:{ split;[|exact(conj(receipt_order_start head Root Seed)Head)].
destruct Bank as(ev & rec & tail & root & stack & Exec & _ & Spill & _).
pose proof(proj1 Exec)as(E & Cur & _).
destruct(Head ev rec tail (conj E(conj Cur Spill)))as((ws & item & _ & _ & _ & Tables) & _).
exact(packet_owner_start head bs tx msg fence first _ Root Seed Tables). }
refine(root_full_head start (initial_frames head) Root Bank _).
intros ev rec Ev Cur.
destruct Bank as(e & r & tail & root & stack & Exec & _).
pose proof(proj1 Exec)as(A & C & _).
unfold active_child in Ev,A;rewrite Ev in A;injection A as <-;rewrite Cur in C;injection C as <-.
destruct(Seed ev rec Ev Cur)as(l & Packet & Place & Slot & _).
exists l;split;[exact Exec|split;[split;[exact Packet|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Place|exact Slot]]].
Qed.
End QqY.

Module QVN.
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
Import Qiq Qkz QcA Qik Qas QY Qah QL1 QbM Qdm QaV Qbb Qwu Qbr Qaf QJ Qde Qum QqY Qaga Qsq Q0L QN Qam QG Qaz Qab8.
Open Scope N_scope.
Local Opaque evaluate.

Local Example loop_after_setup:
before_cut tail_marker invokes_dispatch before_driver_init frame_loop=false.
Proof. vm_compute;reflexivity. Qed.

Lemma loop_cache_workspace input ctxt s0 k sys ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_loop sys ->
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->
witness_cache_after_workspaces start ws /\exists kb,
FLOOKUP(globals sys)evm_key_name=Some(ValWord kb) /\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe loop_after_setup Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ C _ _ Visit)as Cs.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ sys Cs (proj2 ws_pointer_after_init) From))in Ws.
split.
2:{ destruct(key_before_world_at_tail input ctxt s0 k st D Visit)as(key & world & Named & Other & Room).
exists key;split;[|rewrite Other in Ws;injection Ws as <-;exact Room].
rewrite(proj2(reached_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) initialized_attempt_tail st _ sys Cs eq_refl From));exact Named. }
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Visit)
as(hp & other & bs & item & _ & _ & _ & _ & _ & Work & (Name & _) & _).
rewrite Ws in Name;injection Name as <-;exact Work.
Qed.

Local Opaque guestAst guest_table.

Theorem pop_storage_seed input ctxt s0 k x child rec frames bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start frame_loop x ->
current_chain x child rec frames ->w2n bs<=w2n log ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
exists ws kb,witness_cache_after_workspaces start ws /\
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions x ((child,rec)::frames)).
Proof.
intros D start builder Site C Before (Full & Floor & Own & Order & Store).
pose proof(Store child rec frames C)as Entry.
destruct(proj1 Entry)as(ws & item & Loc & Placed & Cache & Group).
pose proof Group as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof Cache as(top & _ & _ & _ & _ & Name & (_ & Tab) & _ & Room & Ready).
destruct(loop_cache_workspace input ctxt s0 k x ws D Site Name)as(Work & kb & Key & PW).
pose proof(block_key_above_record bs ltac:(lia))as KeyLo.
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child0 & Slot & End & _).
unfold gas_cell in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,cache_regions ws item b len ->
w2n ws<=w2n b /\(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b)).
{ intros b len [(-> & ->)|Seg];[lia|].
pose proof(ready_segments_above x top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
exists ws,kb;split;[exact Work|split;[exact Key|]].
refine(store_bundle_entry x bs pl rows n bo arr tx log buf msg fence first _ ws item kb Entry _
(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own))child rec frames C) Before _).
- destruct Own as(owns & Rt & All).
exists owns;split;[exact Rt|].
intros p r J b len A;exact(conj(All child rec frames C p r J b len A)(Floor child rec frames C p r J b len A)).
- refine(cache_owned_return x ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+ intros b len R;specialize(Band b len R);unfold segment_apart;lia.
+ intros b len R;specialize(Band b len R);unfold segment_apart;lia.
Qed.
End QVN.

Module QPg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QnY QzV Qs8 BBCopy QSV QLk QIL QgR Qav Qdo Qak QQ3 QQ Qai QUh Qol QW6 QN Qun QG Q7o Q1N QKf QqT QtN QXw Q3B Q2D QVM Q7O Q73 Q8p.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Lemma payment_dispatch8 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->
published_launches start lower ->memory_outside_range start lower ->bb_disp_res8 start lower.
Proof.
intros D start U P Warm LightSites Launch Memory head x y j At Past On Step Next Cut Bx W pc u op a
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena.
destruct(classic(payment_light_writer a(w2n op)))as[Light|Heavy].
{ apply(disp_observed_lift _ _ _ _ _ Bx Step Ey P2).
intros ev rec Ex Pb Fr Gap.
exact(payment_light_watch input ctxt s0 k lower D U P Warm LightSites head x y j At Past On Step Next Cut Bx W
pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Light ev rec Ex Pb Fr Gap Arena). }
assert(Other:~List.In(w2n op)[84;93;59;63;49;71]).
{ intro I;apply Heavy;unfold payment_light_writer.
repeat destruct I as[E|I];try contradiction;symmetry in E;tauto. }
pose proof(account_cases (dec_clock x)y j pc op AS NC Pc Fetch N1 N2 NK Other)as Cases.
unfold unhandled_bytes in Cases;rewrite !List.in_app_iff in Cases.
assert(NCp:~(List.In(w2n op)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x))).
{ intros([E|I] & C);[apply Heavy;unfold payment_light_writer;assert(Ca:copy_ready a)by exact C;symmetry in E;tauto|exact(Skip(conj I C))]. }
destruct Cases as[I|[I|[I|I]]].
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+ apply in_or_app;left;exact I.
+ intro C;exact(NCp(conj I C)).
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+ apply in_or_app;right;exact I.
+ intro C;apply Heavy;assert(Ca:copy_ready a)by exact C;unfold payment_light_writer;tauto.
- exfalso;apply Heavy;unfold payment_light_writer;destruct I as[E|[E|[]]];symmetry in E;tauto.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(classic(banked_buffer_head start y))as[Done|Missing];[exact Done|].
refine(published_buffer_bank _ x a y lower M (Qav.declaration_base _ _ _ D) U P Cut Site eq_refl _ _ Bx _).
+ rewrite Body,Ey;exact(N.le_refl _).
+ pose proof(evaluate_clock _ _ _ _ Step)as T0;change(clock(dec_clock x))with(clock x-1)in T0;lia.
+ intros ev rec tail root stack Chain Current Nest Buf.
destruct(Launch head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I
ev rec tail root stack Chain (executing_stack_data x a ev rec eq_refl Current) Nest Buf)as[Keep|(Pub & _)].
* exfalso;apply Missing;apply(disp_observed_lift _ _ _ _ _ Bx Step Ey P2).
intros e r Ex _ _ _.
pose proof Current as((V0 & R0 & _) & _);pose proof Ex as((V & R & _) & _).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym R)R0)as Q;injection Q as ->;exact Keep.
* rewrite Ey;exact Pub.
Qed.

Import QPV.
Lemma payment_dispatch4 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->
selected_transfer_targets start lower ->all_creation103 start lower ->memory_outside_range start lower ->
bb_disp_res4 start lower /\payment_rejected start lower.
Proof.
intros D start U P Warm Sites Paid Cr Memory.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2 Sites))))))as Core.
pose proof(payment_launches input ctxt s0 k lower D U P Warm Core Paid Cr)as Launch.
pose proof(payment_dispatch8 input ctxt s0 k lower D U P Warm Sites Launch Memory)as DR.
pose proof(selected_from_head_fields input ctxt s0 k lower D M U P Warm(nonlaunch_creation _ _ Cr))as Fields.
pose proof(selections_of_index _ _ M(selections_of_warm input ctxt s0 k lower D M U P
(selected_before_warm _ _ M Fields)))as W4.
pose proof(lookup_call_part _ _(lookup_account_part _ _ _ Core))as B1.
pose proof(selected_transfer_legacy _ _ Paid)as G2.
split.
{ exact(priced_read_dispatch input ctxt s0 k lower D U P (priced_handles _ _ (core_handles _ _ B1)) Warm
(selected_cc input ctxt s0 k lower D U P B1 Warm G2
(selected_call input ctxt s0 k lower D U P B1 Warm G2
(creation_residuals13 input ctxt s0 k lower D U P Warm W4 DR)))). }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena I Missing.
assert(Cases:(w2n op=244 \/w2n op=250) \/w2n op=242 \/w2n op=241 \/(w2n op=240 \/w2n op=245)).
{ unfold launch_bytes in I;cbn[List.In]in I;intuition congruence. }
destruct Cases as[E|[E|[E|E]]].
- refine(priced_read_dispatch_watch input ctxt s0 k lower D U P (priced_handles _ _ (core_handles _ _ B1)) Warm
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(selected_cc_watch input ctxt s0 k lower D U P B1 Warm G2
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(selected_call_watch input ctxt s0 k lower D U P B1 Warm G2
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(creation_residuals13_watch input ctxt s0 k lower D U P Warm W4
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
Qed.
End QPg.

Module QBL.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ QbM.
Import Qbf.
Import Parameters.
Import SourceSemantics.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics Parameters.
Import QtN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition range_debits (start:state 64 HostMemory.HostMemory) lower:=
forall head x y,reached QG.entry_call start driver head ->
Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->past_meter head (clock y) ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
funded_pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.




Definition range_blocks (start:state 64 HostMemory.HostMemory) lower:=
forall head x,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->
enters_loop frame_guard x=true ->lower<clock x ->local_block x.

 



Lemma past_meter_later (head:state 64 HostMemory.HostMemory) low high:
low<=high ->past_meter head low ->past_meter head high.
Proof. intros Le P x Past On Time;exact(P x Past On ltac:(lia)). Qed.

Theorem range_meter input ctxt s0 k lower cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=cut ->range_debits start lower ->range_blocks start lower ->
forall head,reached QG.entry_call start driver head ->
metered_head(QdL.initial_frames head) ->
(forall x,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->banked_buffer_head start x) ->
past_meter head cut.
Proof.
intros D start U P Low Debits Blocks head Root Seed Banks.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Go:forall n c,clock head<=c+n ->cut<=c ->meter_steps head c).
{ induction n as[|n IH]using N.peano_ind;intros c Span Le.
- intros x y Past On Run Next Time.
pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head y
(Qb4.prefix_next head x y Past On Run)));lia.
- pose proof(meter_past head (c+1) Seed (IH (c+1) ltac:(lia) ltac:(lia)))as Prev.
refine(local_meter_sound start head lower c M (declaration_base _ _ _ D) Root U P ltac:(lia)
(fun x Past On Time=>Banks x Past On ltac:(lia)) _).
refine(writer_meter_sound input ctxt s0 k head c D M Root
(fun x Past On Time=>Blocks head x Root Past On ltac:(lia)) _).
intros x y Past On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
exact(Debits head x y Root Past On Run Next ltac:(lia)
(past_meter_later head (c+1) (clock y) ltac:(lia) Prev) Bank Arena base credit Meter Cap j Work Pending). }
exact(meter_past head cut Seed (Go (clock head) cut ltac:(lia) (N.le_refl _))).
Qed.

 
End QBL.

Module Q90.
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
Import Qiq Qkz QcA Qik Qas QY Qah QL1 QbM Qdm QaV Qbb Qwu Qbr Qaf QJ Qde Qum QqY Qaga Qsq Q0L QN Qam QG Qaz Qab8.
Import QcN QCQ QaS Qb4 QbB QdL Qdc Qae QVN QQ Qaa QdZ QiS QFI.
Import SourceSemantics Parameters.
Open Scope N_scope.
Local Opaque evaluate.

Local Example loop_after_block_setup:
before_cut tail_marker invokes_dispatch before_driver_init frame_loop=false.
Proof. vm_compute;reflexivity. Qed.

 
Theorem initialized_loop_block input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_loop s ->local_block s.
Proof.
intros D start Root.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe loop_after_block_setup Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct(initialized_empty_sponge_table input ctxt s0 k st D Visit)as(hp & _ & Hi & bs & tab & B & _ & _ & Gap & End & _).
exists bs;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Cs (proj2 block_pointer_after_init) From));exact B.
- change(w2n heap_limit)with scratchStart in Hi;lia.
Qed.
End Q90.

Module Q91.
Import QY.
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
Import QG Qmz Qwb Qai Qah Qcn Qco QdL QJ Qaf QT QN Qak QbS Qav Qaq QeX QaS QaK Qaa Qac QbM Qbf.
Import QnN Qpk QeS QbB Qb4 QE6.
Import Qqi QGS QqV Qnx Qcu Qdy Qax Qwy Qj8 Qd6 QeE Qu0 QgC QEs QgH QgN QdN Qao QZ Qaj QQ QbL QbA QKw Qab Qbm QaC QaI.
Import QRW QhK Qct Qajf QgK Qabu QGm QdQ QcZ Qan QkX Qb33 Qfb ProtectedGlobal QaW QaZ QaF QaO Qd3.
Import lemmas.
Import QvA Qb5 QrM.
Import Qfg Qpo QsZ QY QN QT Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import Qaq QaC.
Import QBb QfC Q2g ProtectedGlobal Qah QqP QaY5 QU Qab Qae Qad Qul Qaw Qaj QQ.
Import Parameters.
Import QbE Qa0f QaWm QaU Qa2F Qbl2.
Import QFA Qd3 QaF QaO Qca Qlu Qjy Qa4 QpP Qag QfC Qau QEs Qev QcY QcZ.
Import QsT QrK QeY QbC Qbp Qcc QaP Qan Qbt QmR.
Import QRW QhK Qct QsG QXq Qmz QfH.
Import QajF QLe QkY QgK.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition empty_length {F}(s:state 64 F) ev:=gas_cell s ev 32=panSem.Word(n2w 0).
Lemma empty_length_data {F}(s t:state 64 F) ev:memory_globals t=memory_globals s ->empty_length s ev ->empty_length t ev.
Proof. intros E L;unfold empty_length,gas_cell in *;rewrite(f_equal fst E:memory t=memory s);exact L. Qed.
Lemma empty_length_cell {F}(s t:state 64 F) ev:(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) ->
empty_length s ev ->empty_length t ev.
Proof. intros K L;unfold empty_length;rewrite K by(unfold buffer_offset;auto);exact L. Qed.



Lemma quiet_empty_length {F}(s t:state 64 F)child rec ret:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record child ->w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->empty_length s child ->empty_length t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(quiet_start_table_words s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_ & Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold empty_length,gas_cell in *;rewrite Fields by auto;exact P.
Qed.

 
End Q91.

Module QbMG.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ QN QJ Qb9C QtR Qe2 QKS QGR QaEX Qof QZ Qcn Qjk QaI QaC QbC Qbt QaK Qaj QbA Qaq ProtectedGlobal Qah QY QU Qab Qazg QbL QbH Qac.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatch_body.
Lemma preparation_funding_cell {F}(en:state 64 F) ev rec a:
separated_records ev rec [] ->scratchStart<=w2n rec ->
List.In a(root_funding_words ev rec) ->
scratchStart<=w2n a /\forall i,List.In i [48;56;80] ->a<>(ev+n2w i)%w.
Proof.
intros ((Floor & Roof & Align) & Gap & Tail) Low InA.
change(w2n ev+280<=2965299200)in Roof.
destruct InA as[<-|[<-|[<-|[]]]];split.
all:try(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
all:intros i [<-|[<-|[<-|[]]]] E;apply(f_equal w2n)in E;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem dispatch_direct_funding {F}(en:state 64 F) ev rec msg cap:
mapped en ->separated_records ev rec [] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart ->
forall q,direct_dispatch_store q=true ->preserves_phrase dispatch_body en(fun s=>root_credit s ev rec cap)q.
Proof.
intros M Geo Low Ev Link Ext q Mark;pose proof(proj1 M)as C.
destruct q;cbn [direct_dispatch_store]in Mark;try discriminate Mark.
intros s r t At Live Run Flow;pose proof(normal_store_flow _ _ _ _ _ Run Flow)as ->.
destruct(store_effect _ _ s t Run)as(dst & v & m & Dest & V & _).
pose proof(proj2(store_keeps_bindings s t _ _ Run))as Gl.
apply(root_credit_words s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct(preparation_funding_cell en ev rec a Geo Low InA)as(Floor & Apart).
unfold dispatch_direct in Mark;apply orb_true_iff in Mark as[Msg|Frm].
- destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body
FEMPTY dispatch_message_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad) At Msg v V)as(w & ->).
apply(proj2(proj2(stored_word s t _ _ dst w Dest V Run))).
exact(proj1(dispatch_message_store_separate en s ev msg a _ _ dst (ValWord w) C Ev
(scalar_frame_access en ev 112 M (proj1 Geo) ltac:(lia) eq_refl) Link Ext Floor At Msg Dest V)).
- destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body
FEMPTY dispatch_frame_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad) At Frm v V)as(w & ->).
apply(proj2(proj2(stored_word s t _ _ dst w Dest V Run))).
destruct(dispatch_frame_offset _ _ Frm)as(i & Inside & Da);rewrite Da in Dest.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ C dispatch_keeps_ev At))as Same.
change(eval s (gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest.
rewrite(gas_address_eval s _ ev i (eq_trans Same Ev))in Dest;injection Dest as <-.
apply Apart;cbn in Inside|-*;tauto.
Qed.
End QbMG.

Module Qdwf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qah Qd6 QN5 Qd3 Qj8 QgC Qaf Q3S Qan QJ QN QG.

Open Scope N_scope.
Local Definition current_record:=strlit "cur_cont".
Local Definition depth_record_calls:=enabled(checked_keys current_record).

Local Example depth_record_frame_checked:
forallb(entry_ok current_record depth_record_calls)(functions guestAst)=true /\
keeps_key current_record depth_record_calls depth_prepare=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem depth_jumpdest_record_order {F}(start entry caller:state 64 F)site args:
code start=guest_table ->
reached QG.entry_call start depth_prepare entry ->
reached depth_prepare entry site caller ->calls_here site(strlit "compute_jumpdests")args ->
ordered_record_globals(globals caller).
Proof.
intros Code At LocalVisit Here.
pose proof(path_code _ _ Code _ _ At)as EntryCode.
destruct(reached_depth_record_order start entry Code At)as(_ & rec & Current & Cap).
destruct depth_record_frame_checked as(Table & Body).
pose proof(proj2(reached_keeps_key current_record depth_record_calls Table depth_prepare entry _ _
EntryCode Body LocalVisit))as Same.
assert(Observe:depth_observer site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
unfold current_record in Same.
exists rec;split;[now rewrite Same|].
exact(depth_reached_order entry caller(w2n rec)site EntryCode Cap LocalVisit Observe).
Qed.
End Qdwf.

Module QcdR.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Qdwf Q9F Q4T QabQ Qjw Qp8 Qm2 QZ Qaq QcD Qdm QaEX Qof QQ QbA QJ QN Qac Qab QG Qd3 Qe2 Qaa Qan Qbt Qj8 Qd6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem depth_bitmap_preserves_credit {F}(start depth en:state 64 F) ev rec cap:
mapped start ->reached QG.entry_call start depth_prepare depth ->
reached depth_prepare depth dispatch_body en ->separated_records ev rec [] ->
forall site args,calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args.
Proof.
intros M Depth Inside Geo site args Here s b ls rt r t At Live Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Inside At)as Visit.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Depth Visit))as Ms.
destruct(depth_jumpdest_record_order start depth s site args (proj1 M) Depth Visit Here)as(actual & Cur & fp & sp & Fp & Sp & Range).
rewrite(proj1(proj2(proj1 Live)))in Cur;injection Cur as <-.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Ms)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look (set_locals ls(dec_clock s)) t ex (proj1 Ms) Run). }
destruct(bitmap_call_length s t args b ls rt v Ms Enter Run)as(len & -> & Len & Fit).
destruct(compute_jumpdest_footprint (set_locals ls(dec_clock s)) t len fp sp v (proj1 Ms) Len Fit Fp Sp (proj1 Range) Run)
as(bm & _ & _ & End & Globals & Keep).
apply(root_credit_words s t ev rec cap Live).
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- intros a Cases;apply Keep;right.
destruct Geo as((_ & Roof & _) & Gap & _);change(w2n ev+280<=2965299200)in Roof.
destruct Range as[Order Limit];destruct Cases as[<-|[<-|[<-|[]]]];
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcdR.

Module Qb4P.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qdy Qfb Qdk Qai Qax Qd3 QG QJ QN QQ Qay.
Open Scope N_scope.
Definition depth_entry_observer(p:prog 64):=match p with
|Seq panLang.Skip (Dec m One _ (Dec t One _ _))=>bool_decide(m=strlit "msg") &&bool_decide(t=strlit "te")
|_=>false end.
Theorem timed_depth_entry_arenas {F}(start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start depth_prepare en ->lower<=clock en ->guest_arenas en.
Proof.
intros M B U P At Cut.
refine(paired_source_arena depth_entry_observer start en depth_prepare lower _ _ _ _ _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros [];reflexivity.
- intros [] tail;reflexivity.
Qed.
End Qb4P.

Module Qdwg.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QbMG Qb9C QtR Qe2 QkX Q8e Q1y Qof QaEX Q3l Qab QbA Qcn QJ Qac Qaa QT QN QcjD Qbt QQ QG QbC QY QbH Qaf Qan Qay.
Open Scope N_scope.
Definition preparation_funding_call f:=leaves_active f && (fee_name f ||dispatch_reader f ||dispatch_mutates f).




Local Opaque evaluate guest_table dispatch_body.
End Qdwg.

Module QbXq.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QbMG Qb9C QtR Qe2 QkX Q8e Q1y Qof QaEX Q3l Qab QbA Qcn QJ Qac Qaa QT QN QcjD Qbt QQ QG QbC QY QbH Qan Qaf Qay.
Open Scope N_scope.
Import Qdwg Qnh QBO Qo8 Qjx Quk QeY Qbp Qcc Qck Qan Qaf.
Definition funding_dispatch_leaf (p:prog 64):=pure_statement p||direct_dispatch_store p.
Definition funding_dispatch_site (p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>dispatch_call_site p f|_=>true end.
Example funding_dispatch_plan:invariant_check funding_dispatch_leaf preparation_funding_call dispatch_body=true /\
List.forallb funding_dispatch_site(invariant_sites funding_dispatch_leaf dispatch_body)=true.
Proof. vm_compute;split;reflexivity. Qed.


Local Opaque evaluate guest_table dispatch_body.


Definition preparation_account_invocations {F}(en:state 64 F) ev rec cap:=forall site f args,
List.In site(invariant_sites funding_dispatch_leaf dispatch_body) ->calls_here site f args ->dispatch_remaining_writer f=true ->
f<>strlit "compute_jumpdests" ->leaves_active f=true ->preserves_invocation dispatch_body en(fun s=>root_credit s ev rec cap)site f args.
Theorem preparation_credit_from_invocations {F}(start en:state 64 F) ev rec msg cap:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start dispatch_body en ->
separated_records ev rec [] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart ->preparation_account_invocations en ev rec cap ->
(forall site args,List.In site(invariant_sites funding_dispatch_leaf dispatch_body) ->calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args) ->
preserves_phrase dispatch_body en(fun s=>root_credit s ev rec cap)dispatch_body.
Proof.
intros M Base Root Geo Low Ev Link Ext Writes Bitmap.
pose proof(path_mapped _ _ _ _ M Root)as Me.
apply(checked_sites_sound dispatch_body en _ (fun x y=>root_credit_frame x y ev rec cap)
funding_dispatch_leaf preparation_funding_call dispatch_body (proj1 funding_dispatch_plan)).
- intros site I Q;apply orb_true_iff in Q as[Pure|Store].
+ exact(pure_funding_phrase dispatch_body en site ev rec cap (proj1 Me) Pure).
+ exact(dispatch_direct_funding en ev rec msg cap Me Geo Low Ev Link Ext site Store).
- intros site f args I Allow Here;apply Bool.andb_true_iff in Allow as(Active & Cases).
destruct(fee_name f)eqn:Fee.
+ unfold fee_name in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f.
* exact(root_fee_invocation dispatch_body en site args ev rec cap Me Geo).
* exact(root_state_fee_invocation dispatch_body en site args ev rec cap Me Geo).
+ destruct(decide(f=strlit "compute_jumpdests"))as[->|NonBitmap];[exact(Bitmap site args I Here)|].
destruct(dispatch_remaining_writer f)eqn:Remaining;[exact(Writes site f args I Here Remaining NonBitmap Active)|].
apply(protected_root_credit dispatch_body en site f args ev rec cap (proj1 Me) Active).
intros s b ls rt At Enter a InA;destruct(dispatch_reader f)eqn:Read.
* pose proof(path_code _ _ (proj1 Me) _ _ At)as C.
pose proof(excluded_body any_store dispatch_reader dispatch_readers_closed s f args b ls rt C Enter Read)as No.
split;intros e v st dst;[intros value R|intro R];
pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed _ (set_locals ls(dec_clock s)) _ st C No R)as Bad;discriminate Bad.
* destruct(decide(f=strlit "memcpy"))as[->|Different].
-- assert(Check:funding_dispatch_site site=true)by(exact(proj1(forallb_forall _ _) (proj2 funding_dispatch_plan) site I)).
assert(Copy:dispatch_copy_mark site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];exact Check. }
apply dispatch_copy_exact in Copy;subst site;destruct Here as(_ & Eq);change(dispatch_copy_args=args)in Eq;subst args.
exact(dispatch_copy_separates_scratch start s b ls rt a M Base (reached_trans _ _ _ _ _ _ Root At) Enter
(proj1(preparation_funding_cell en ev rec a Geo Low InA))).
-- destruct(dispatch_writer_classes f Cases)as[Fee'|Data].
++ change(fee_name f=true)in Fee';congruence.
++ pose proof(dispatch_remaining_class f Data Different);congruence.
Qed.
End QbXq.

Module Qb4Q.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qax QbMG Qb4P QbXq QSz Qal5 QhD Q3S QN5 QaHK Qj8 Qd6 QBO QIz Qd3 Qe2 QbA QaEX Qof Qdk Qfb Qab QZ Qac QQ QG QN QJ Qbt Qan Qaa Qaf Qak Qav Qcn Qah.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatch_body.
Lemma preparation_remaining_account f:dispatch_remaining_writer f=true ->f<>strlit "compute_jumpdests" ->List.In f account_queries.
Proof.
unfold dispatch_remaining_writer;rewrite existsb_exists;intros(g & In & E) Other;apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto.
Qed.
Theorem arena_account_funding_from_tables input ctxt s0 k depth en ev rec cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
guest_arenas depth ->reached QG.entry_call start depth_prepare depth ->
reached depth_prepare depth dispatch_body en ->FLOOKUP(globals depth)(strlit "cur_cont")=Some(ValWord rec) ->
separated_records ev rec [] ->scratchStart<=w2n rec ->
(forall a,List.In a(root_funding_words ev rec) ->reusable_dispatch_setters en a) ->preparation_account_invocations en ev rec cap.
Proof.
intros D start Arena Depth Body Ptr Geo Low Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(Qav.declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 M) _ _ Depth)as C.
pose proof(reached_trans _ _ _ _ _ _ Depth Body)as Root.
destruct(reached_depth_record_order start depth (proj1 M) Depth)as(_ & actual & Current & Init).
rewrite Ptr in Current;injection Current as <-.
intros site f args I Here Class NotBitmap Active s b ls rt r t At Live Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root At))as Cs.
assert(G:forall key,List.forallb(entry_ok key leaves_active)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Keys;exact(run_keeps_key _ _ Keys (b,set_locals ls(dec_clock s)) Cs
(allowed_callee _ _ Keys _ _ _ _ _ _ Cs Enter Active) r t Run). }
apply(root_credit_words s t ev rec cap Live (G _ (proj1 active_writer_table)) (G _ (proj2 active_writer_table))).
intros a InA;assert(Above:w2n rec<=w2n a).
{ destruct Geo as((_ & Roof & _) & Gap & _);change(w2n ev+280<=2965299200)in Roof;
destruct InA as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Order:dispatch_order en a).
{ intros p u Seen Mark;pose proof(reached_trans _ _ _ _ _ _ Body Seen)as Hit.
destruct(depth_reached_order depth u (w2n rec)p C Init Hit Mark)as(fp & sp & Fp & Sp & Bound).
split;[exists fp,sp;repeat split;try assumption;lia|exact(depth_observed_arenas start depth u p M Base Depth Arena Hit Mark)]. }
exact(reusable_dispatch_setter_frame input ctxt s0 k en a (memory s a) D Root ltac:(lia) Order (Tables a InA)
site f args (preparation_remaining_account f Class NotBitmap) Here s b ls rt r t At eq_refl Enter Run Flow).
Qed.
End Qb4Q.

Module QcdS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb4Q QbXq QSz Qcr Qad QG QT QN QJ Qan Qd3 Qe2 Qof QQ Qdk QEs Qak Qav Qm3 QaEX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition preparation_setter_layout {F}(en:state 64 F) (ev rec:word 64):Prop:=
forall a,List.In a(root_funding_words ev rec) ->reusable_dispatch_setters en a.
End QcdS.

Module QcdT.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbMG QGR Q1y QbA QaEX Qof Qbt Qag QQ QT QeY QkX Q3l Qjx Qd3 QN QJ Qac Qab QZ Qaj QaC QaI QcD Qc0 QYk Qaf Qao QY QU Qbp Qcc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem funded_depth_body {F}(en:state 64 F) ev rec msg cap:
mapped en ->separated_records ev rec [] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
(forall site f args,depth_helper f=true ->Qan.calls_here site f args ->
preserves_invocation depth_prepare en(fun s=>root_credit s ev rec cap)site f args) ->
preserves_phrase depth_prepare en(fun s=>root_credit s ev rec cap)depth_prepare.
Proof.
intros M Geo Low Ev Link Ext Helpers.
refine(invariant_check_sound depth_prepare en _ (fun s t=>root_credit_frame s t ev rec cap)
direct_prepare preparation_callee _ _ depth_prepare direct_prepare_plan).
- intros p H;apply orb_true_iff in H as[Pure|Store];[exact(pure_funding_phrase _ _ _ _ _ _ (proj1 M) Pure)|].
destruct(prepare_store_exact _ Store)as[->|[->| ->]].
+ intros s r t At Live Run Flow;pose proof(normal_store_flow _ _ _ _ _ Run Flow)as ->.
pose proof(proj2(store_keeps_bindings s t _ _ Run))as Gl.
apply(root_credit_words s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct Geo as((_ & Roof & _) & Gap & _);change(w2n ev+280<=2965299200)in Roof.
refine(store_above s t _ _ _ (w2n ev+200) (path_mapped _ _ _ _ M At)
(gas_address_eval s _ ev 200 (proj1(proj1 Live))) _ Run a _).
* rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* destruct InA as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ exact(clear_root_spill_funding depth_prepare en ev rec cap Geo).
+ intros s r t At Live Run Flow;pose proof(normal_store_flow _ _ _ _ _ Run Flow)as ->.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(reservoir_message_read en s ev msg (proj1 M) Ev (scalar_frame_access en ev 112 M (proj1 Geo) ltac:(lia) eq_refl) Link At)as LocalMsg.
destruct(gas_cell s ev 72)as[w]eqn:Read.
pose proof(frame_slot_read s ev 72 w (proj1(proj1 Live)) (scalar_frame_access s ev 72 Ms (proj1 Geo) ltac:(lia) eq_refl) Read)as Value.
destruct(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w 48)LocalMsg) Value Run)as(_ & _ & Keep).
pose proof(proj2(store_keeps_bindings s t _ _ Run))as Gl;apply(root_credit_words s t ev rec cap Live);try(now rewrite Gl).
intros a InA;apply Keep;intro Eq;pose proof(proj1(preparation_funding_cell en ev rec a Geo Low InA))as Floor.
subst a;rewrite frame_slot_offset in Floor by(unfold scratchStart in Ext;change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args H Here;apply orb_true_iff in H as[Help|Read];[exact(Helpers site f args Help Here)|].
apply bool_decide_spec in Read;subst f;intros s b ls rt r z At Fund (vs & _ & Lookup & _) Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as Cs.
assert(Fn:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
exact(root_credit_frame s z ev rec cap (arithmetic_read_only_sound _ (@no_reads_sound F)
(function_body guestFn_frame_state_gas_used) eq_refl (set_locals ls(dec_clock s)) z r Cs Run) Fund).
Qed.
End QcdT.

Module Qcoj.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QkX Q8e Q1y Qof QaEX QbA Qcn QJ Qac Qaa Qaf QN QT Qbt QQ Qan Q3l Qjx QeY QBN Qao.
Open Scope N_scope.
Section Calls.
Variable spatial:funname->bool.
Variable writer_depth:nat.
Fixpoint funding_call_check(n:nat)(f:funname):bool:=
if fee_name f then true else if leaves_active f && bounded_writers spatial writer_depth f then true else
match n with O=>false|S k=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>invariant_check pure_statement(funding_call_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64)(cap:N).
Hypothesis M:mapped start.
Hypothesis Geo:separated_records ev rec [].
Hypothesis Writers:forall site s f args b ls rt,reached root start site s ->calls_here site f args ->spatial f=true ->
QJ.entry_call s f args b ls rt ->funding_writes b(set_locals ls(dec_clock s)) ev rec.
Local Opaque evaluate guest_table guestAst.


End Calls.
End Qcoj.

Module Qb4R.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbMG QGR Q1y QbA QaEX Qof Qbt Qag QQ QT QeY QkX Q3l Qjx Qd3 QN QJ Qac Qab QZ Qaj QaC QaI QcD Qc0 QYk Qaf Qao QY QU Qbp Qcc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics.
Import QcdR Qb4Q QcdS QbXq QcdT QaEX QbH Qm3 QbUq QmH QCH Qe2 QaK QQ QG Qac Qab Qaa Qak Qav Qca Qan Qdk Qfb.
Import Qcoj Qvn Qn4 Qp2 QPi Qbo Qcn Qah Qyn.
Definition delegation_spatial f:=delegation_data f ||bool_decide(f=strlit "acct_new") ||bool_decide(f=strlit "sk_make").
Definition delegation_byte(p:prog 64):=match p with StoreByte a e=>header_byte a e|_=>false end.
Definition delegation_leaf p:=pure_statement p||delegation_byte p||copy_mark p.
End Qb4R.

Module Qa02.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj QhX Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3 Qbs QFR.
Import QFa QadU Qpd QZ.
Definition root_message_amount {F}(s:state 64 F)msg:=cell_nat s msg 40<=16777216 \/gas_cell s msg 40=panSem.Word(n2w 30000000).


Import QrJ Qu0 Qai Qrj.
Lemma route_amount_after_output {F}(start last:state 64 F)msg:mapped start ->(forall s,clock last<=clock s ->reached QG.entry_call start route_body s ->has_word s(strlit "msg")msg ->allocated_operand s msg /\root_message_amount s msg) ->
reached QG.entry_call start (plain_route(strlit "process_message"))last ->has_word last(strlit "msg")msg ->
root_message_amount last msg.
Proof.
intros M Source At Msg;destruct(recover_route _ _ _ _ _ _ ordinary_route_checked (proj1 M) At)as(entry & R & Steps).
pose proof(lexical_clock _ _ _ _ _ Steps)as Earlier.
change(follows_route(out_path++[seq_first;conditional_no])route_body entry (plain_route(strlit "process_message"))last)in Steps.
destruct(follows_app _ _ _ _ _ _ Steps)as(p & u & Prefix & Suffix).
pose proof(path_code _ _ (proj1 M) _ _ R)as C.
destruct(output_prefix_slot entry u p C Prefix)as(Slot & ->);apply ordinary_selector_state in Suffix;subst last.
assert(Name:has_word entry(strlit "msg")msg)by(unfold has_word;rewrite <-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp & fp & sp & Ptr & Ord & End & _) & Gas).
assert(Reg:allocated_region entry msg)by(exists hp,fp,sp;auto).
pose proof(output_prefix_memory entry u _ msg C Reg Prefix (msg+n2w 40)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold root_message_amount,cell_nat,gas_cell in *;now rewrite Keep.
Qed.
End Qa02.

Module Qbnq.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QhI QOB Qaq9 QaC QacL QaEX Qbn Qfg.
Import list.
Import Parameters.
Import Qjo Qnb QR0 Qax QcX QG QbS QeC Qaq.
Theorem root_open_exact_credit {F}(s t:state 64 F) parent prev msg ret:
mapped s ->guest_arenas s ->w2n msg+176<=scratchStart ->empty_word s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")(n2w 0) ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\separated_records child rec [] /\root_credit t child rec (cell_nat s msg 40) /\spendable t child=cell_nat s msg 40.
Proof.
intros M Arena Range Empty Ev Cur K Msg E.
pose proof Arena as Arr;destruct Arr as(hp & fp & sp & (Hp & Fp & Sp) & Lo & High & Floor & Order & Top & Align).
assert(Gap:w2n msg+176<=w2n fp) by lia;assert(Fit:w2n msg+176<=dimword 64) by(pose proof(w2n_lt fp);lia).
destruct(gas_cell s msg 120) as[len] eqn:L;destruct(gas_cell s msg 40) as[reg] eqn:R;destruct(gas_cell s msg 48) as[bank] eqn:B.
pose proof(returned_frame_open_length s t parent msg fp sp len ret M Ev Msg Fp Sp Order (or_introl Gap) Fit L E) as Length.
destruct(heap_root_gas_layout s t parent prev msg len reg bank ret M Arena Range Ev Cur K Msg L Length R B E)
as(child & rec & -> & Ct & Kind & Et & Sep & Room & Reg & Reserve & _).
destruct(frame_open_marks_and_spill s t parent (n2w 0) msg fp sp len reg bank (ValWord child) M Empty Ev (ex_intro _ prev Cur)
K Msg Fp Sp Order (or_introl Gap) Fit L Length R B E) as(c & Eq & _ & _ & _ & Spill);injection Eq as <-.
destruct(open_returns_record s t _ (proj1 M) ltac:(exists fp,sp;repeat split;assumption) E) as(c & Eq & Record);injection Eq as <-.
exists child,rec;split;[reflexivity|split;[split;[exact Record|split;[exact Sep|intros f []]]|]].
assert(Same:spendable t child=cell_nat s msg 40)by(unfold spendable,cell_nat;rewrite Reg,Spill,R;cbn;lia).
split;[split;[exact(conj Et(conj Ct(spill_root t child rec Kind)))|lia]|exact Same].
Qed.
End Qbnq.

Module Qbcv.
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
Import QvA Qb5 QrM.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QhI QOB Qaq9 QaC QacL QaEX Qbn Qfg.
Import list.
Import Parameters.
Import Qjo Qnb QR0 Qax QcX QG QbS QeC Qaq.
Import Qbm QaS Qd3 QaF QaO.
Import QkN.

Import QgH QgN Qck QaI QaC Qa1.
Import Qbp Qof QeY Qbt Qa4 QbC Qan.
Import QrK QaEX Q3l Qjx Qcn QbH Qbo Qaa.
Import Qm3 QEs QrJ Qu0 QbgY Qsd QFa QcI QF3 QbI.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Import Qav Qu0 QcU Qd3 Qbm Qa02 Qbnq Qai Qab Qof QoU Qv4 Qa96 QbD QhV Qm3 Qrj.
Definition exact_regular_meter {F}(s:state 64 F) child rec gas:=
singleton_root s child rec /\spendable s child=gas /\exists n,reflected_potential 1 s=Some n /\gas+1<=n<=gas+2.
Lemma reflect_exact_root_credit {F}(s:state 64 F) ev rec gas:Qof.root_credit s ev rec gas ->spendable s ev=gas ->exact_regular_meter s ev rec gas.
Proof.
intros ((E & C & Chain) & Bound) Value.
assert(Tag:gas_cell s rec 16=panSem.Word(n2w 0))by(inversion Chain;subst;try assumption;match goal with H:spill_chain _ _ _ [] |- _=>inversion H end).
assert(Single:singleton_root s ev rec)by(exact(conj E(conj C Tag))).
split;[exact Single|split;[exact Value|]];rewrite(singleton_reflected_weight s ev rec Single);eexists;split;[reflexivity|].
unfold spendable in Value;unfold runnable_bit;destruct(_ && _)%bool;lia.
Qed.
Theorem prepared_meter_from_classification input ctxt s0 k s lower (fallback:Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall proc msg,lower<=clock proc ->reached QG.entry_call start process_body proc ->has_word proc(strlit "msg")msg ->
(message_operand proc msg /\root_message_amount proc msg) \/fallback) ->lower<=clock s ->reached QG.entry_call start prepared s ->
fallback \/
exists u child rec gas work,reached QG.entry_call start after_open_site u /\evaluate(preparation,u)=(None,s) /\
source_work statement_steps preparation u=Some work /\separated_records child rec [] /\(gas<=16777216 \/gas=30000000) /\exact_regular_meter u child rec gas /\
((exact_regular_meter s child rec gas /\work=skipped_cost) \/exists en fin ret j,
reached preparation u depth_prepare en /\exact_regular_meter en child rec gas /\evaluate(depth_prepare,en)=(Some(panSem.Return ret),fin) /\
source_work statement_steps depth_prepare en=Some j /\memory_globals s=memory_globals fin /\work=prep_base+j).
Proof.
intros D start Fund Time Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
destruct(timed_preparation_origin start s C Site)as(x & u & en & z & ret & T & Open & Enter & Body & Kind & (msg & Msg & Arg) & Same & Back & At & Prep).
destruct(timed_root_message start x msg C Open Arg)as(proc & Earlier & Process & Name & Frame).
destruct(Fund proc msg ltac:(lia) Process Name)as[(Operand & Amount)|Other].
{ right;pose proof(eq_trans Same Frame)as From.
destruct(message_operand_frame proc en msg From Operand)as(Arena & Range & Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=cell_nat en msg 40).
assert(Bound:gas<=16777216 \/gas=30000000).
{ unfold gas,cell_nat,gas_cell;rewrite Memory;destruct Amount as[Low|Fixed];[now left|right;unfold gas_cell in Fixed;now rewrite Fixed]. }
pose proof(installed_frame_words input ctxt s0 k _ _ en(strlit "evm_empty") D Enter ltac:(cbn;auto))as Empty.
destruct(installed_frame_words input ctxt s0 k _ _ en(strlit "cur_cont") D Enter ltac:(cbn;auto))as(prev & Cur).
destruct(installed_frame_words input ctxt s0 k _ _ en(strlit "ev") D Enter ltac:(cbn;auto))as(parent & Ev).
destruct(root_open_exact_credit en z parent prev msg ret (path_mapped _ _ _ _ M Enter) Arena Range Empty Ev Cur Kind Msg Body)as(child & rec & _ & Geo & Credit & Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,memory_globals v=memory_globals z ->exact_regular_meter v child rec gas).
{ intros v Eq;apply(reflect_exact_root_credit v child rec gas (root_credit_frame z v _ _ _ Eq Credit)).
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(source_work_total statement_steps preparation u)as(work & W).
exists u,child,rec,gas,work;split;[exact At|split;[exact Prep|split;[exact W|split;[exact Geo|split;[exact Bound|split;[exact(Copy u Back)|]]]]]].
destruct(normal_preparation_mapped_trace u s work (path_code _ _ C _ _ At) Prep W)as[(Eq & Price)|(e & f & v & j & _ & Eq & Eval & Grade & Final & Price & _ & R)].
- left;exact(conj(Copy s (eq_trans Eq Back)) Price).
- right;exists e,f,v,j;exact(conj R(conj(Copy e (eq_trans Eq Back))(conj Eval(conj Grade(conj Final Price))))). }
now left.
Qed.
End Qbcv.

Module QbpY.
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
Import QvA Qb5 QrM.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QhI QOB Qaq9 QaC QacL QaEX Qbn Qfg.
Import list.
Import Parameters.
Import Qjo Qnb QR0 Qax QcX QG QbS QeC Qaq.
Import Qbm QaS Qd3 QaF QaO.
Import QkN.

Import QgH QgN Qck QaI QaC Qa1.
Import Qbp Qof QeY Qbt Qa4 QbC Qan.
Import QrK QaEX Q3l Qjx Qcn QbH Qbo Qaa.
Import Qm3 QEs QrJ Qu0 QbgY Qsd QFa QcI QF3 QbI.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Import Qav Qu0 QcU Qd3 Qbm Qa02 Qbnq Qai Qab Qof QoU Qv4 Qa96 QbD QhV Qm3 Qrj.
Import Qbcv.
Import QfC Qjy Qbh Qxx.






Definition preparation_meter_capped {F}(cap:N)(start post:state 64 F):=
exists u child rec gas work,reached QG.entry_call start after_open_site u /\evaluate(preparation,u)=(None,post) /\
source_work statement_steps preparation u=Some work /\separated_records child rec [] /\(gas<=cap) /\exact_regular_meter u child rec gas /\
((exact_regular_meter post child rec gas /\work=skipped_cost) \/exists en fin ret j,
reached preparation u depth_prepare en /\exact_regular_meter en child rec gas /\evaluate(depth_prepare,en)=(Some(panSem.Return ret),fin) /\
source_work statement_steps depth_prepare en=Some j /\memory_globals post=memory_globals fin /\work=prep_base+j).
End QbpY.

Module QcDq.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbMG QGR Q1y QbA QaEX Qof Qbt Qag QQ QT QeY QkX Q3l Qjx Qd3 QN QJ Qac Qab QZ Qaj QaC QaI QcD Qc0 QYk Qaf Qao QY QU Qbp Qcc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics.
Import Qax Qb4P QcdR Qb4Q QcdS QbXq QcdT QaEX QbH Qm3 QbUq QmH QCH Qe2 QaK QQ QG Qac Qab Qaa Qak Qav Qca Qan Qdk Qfb.
Definition delegation_funding_at {F}(en:state 64 F) ev rec cap:=
(forall site args,calls_here site(strlit "set_delegation")args ->
preserves_invocation depth_prepare en(fun s=>root_credit s ev rec cap)site(strlit "set_delegation")args) /\
(forall site s args b ls rt,reached depth_prepare en site s ->calls_here site(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))(ev+n2w 112)%w).
End QcDq.

Module QbXr.
Import Base.
Import extra.

Import QOf QY QT Qah Qca Qd6 Qdb QeX Qfg QfH Qqi Qcn Qo9 QZ QsG QpK QaK Qct Qak QxC QMa Qmz QCk QMm QbS Qa4 QQ QcZ QaS Qyc Qd3 QqV Qab Qai QaO QbA Qjx QGZ Qjz Qpm Qev QHz QjI QLe QfC QqP Qaf QhK Qwb QJ Qac QmR Qco QuN QeS Qaa QN QG QaF QgK Qrw QHT QsT Qjy QoS QLN Qao Qau QoU.
Import HostMemory.
Import QnY QzV Qs8 BBCopy QSV QLk QIL QgR Qav Qdo Qak QQ3 QQ Qai QUh Qol QW6 QN Qun QG Q7o Q1N QKf QqT QtN QXw Q3B Q2D QVM Q7O Q73 Q8p.
Import Parameters SourceSemantics.
Import QPV.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QHQ QV4.

Import QWU.

Import QU.
Import Qas.

Import Qbf.
Import QbO.

Import QbM.
Import QzB Qct Qdy QeE.
Import QGN QFS QmG Qt8 Qeg Qdo Qqt QfH QaU QZ Qac.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN QgR.
Import QCQ QFd QD0 QrB Qt9.
Import QPg Qol QUh QEA QAJ QvK QFI BBPc QPp BBJump BBSwap QP1 QQc QQd QNk QIL BBCopy QLk QoT QkY QdE Qpk Qqi QBL Q90 Q91.
Import QtN.
Import QaNn QmH QaK Qag Qaq Qbr2 Qbo1 Qa60 Q3y Qae2 Qagn QaPR Qaa QJ Qan Qaf QG Qazy QbdH QQ QN QT Qarn Qab Qav Qak Qxx Qao Qd3 QY QCH Q5R QxB.
Import QaHK Qax QrF Q0p QbH QQR QaDU Qd6 Qca QYB.
Import QaS QeQ Qai Qc7 Qa1W QaZo Qxr.
Import QPN Q2O.
Import QPM QGk QF4 QdO.
Import Qb4R QPj QoU.
Import Qcoj Qvn Qn4 Qp2 QPi Qbo Qcn Qah Qyn.
Import panSem.
Import QaEX QbA Qcn QJ Qac Qaa Qaf QN QT Qbt QQ Qan QBN Qao.
Import Qn4 Qp2.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import Qe2 QPi QKS.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import QF4 QGk Qn4.
Import QPj Qvn Qb4R.
Import ffi.
Import lemmas.
Import QvA Qb5 QrM.
Import Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QhI QOB Qaq9 QaC QacL QaEX Qbn Qfg.
Import list.
Import Qjo Qnb QR0 Qax QcX QG QbS QeC Qaq.
Import QaS QaF QaO.
Import QkN.

Import QgH QgN Qck QaI QaC Qa1.
Import Qbp QeY Qbt Qa4 QbC Qan.
Import QrK QaEX Q3l Qjx Qcn QbH Qbo Qaa.
Import QEs QrJ QbgY Qsd QFa QcI QF3 QbI.
Import Qu0 QcU Qd3 Qbm Qa02 Qbnq Qab Qof QoU Qv4 Qa96 QbD QhV Qm3 Qrj.
Import Qbcv.
Import QfC Qjy Qbh Qxx.
Import QKw Qbma Qfb Qdk Qai QbpY Qav.
Import QfE.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbMG QGR Q1y QbA QaEX Qof Qbt Qag QQ QT QeY QkX Q3l Qjx Qd3 QN QJ Qac Qab QZ Qaj QaC QaI QcD Qc0 QYk Qaf Qao QY QU Qbp Qcc.
Import SourceSemantics.
Import QcdR Qb4Q QcdS QbXq QcdT QaEX QbH Qm3 QbUq QmH QCH Qe2 QaK QQ QG Qac Qab Qaa Qak Qav Qca Qan Qdk Qfb.
Import QcDq.
Import Qb4P QhK QrP Qh0 Qai Qax.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

 



Lemma quiet_delegation_words input ctxt s0 k en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->scratchStart<=w2n addr ->
forall p u g xs q loc sh,reached deleg_body en p u ->calls_here p g xs ->delegation_spatial g=true ->delegation_unproved g=false ->
QJ.entry_call u g xs q loc sh ->table_writes_separate q(set_locals loc(dec_clock u))addr.
Proof.
intros D start Root Floor p u g xs q loc sh Visit Call Class Un Entry.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(declaration_base _ _ _ D).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
pose proof(reached_trans _ _ _ _ _ _ Root Visit) as All.
unfold delegation_spatial in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[More|Acct]|Sk].
- destruct(delegation_cases g More)as[Eq|[Eq|Other]];[subst g|subst g|rewrite Un in Other;discriminate Other].
+ exact(heap_table_constructor_writes start u p xs q loc sh addr M Base All Call Entry Floor).
+ exact(delegation_nibble_writes input ctxt s0 k en p u xs q loc sh addr D Root Visit Call Entry Floor).
- apply bool_decide_spec in Acct;subst g.
assert(G:global_word start(strlit "empty_trie_root")).
{ change(global_word s0(strlit "empty_trie_root"));eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(account_constructor_writes start u p xs q loc sh addr M Base G All Call Entry Floor).
- apply bool_decide_spec in Sk;subst g.
destruct(reached_storage_key_range start M Base (initialized_sk_range _ _ D) p u All)as(buf & Buf & End).
destruct Entry as(vs & A & L & Tick);pose proof(path_code _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(storage_key_reached_writes (set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).

Qed.

Definition marked_writers {F} root(start:state 64 F) ev rec:=forall site s f args b ls rt,
reached root start site s ->calls_here site f args ->delegation_spatial f=true ->QQR.hash_site site f=true ->
QJ.entry_call s f args b ls rt ->funding_writes b(set_locals ls(dec_clock s)) ev rec.
Definition marked_spatial f:=checked_writer_sites delegation_spatial QQR.hash_site 12 panLang.Skip f.
Fixpoint marked_funding(n:nat)(f:funname):bool:=
if fee_name f then true else if leaves_active f && marked_spatial f then true else
match n with O=>false|S k=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>invariant_check pure_statement(marked_funding k)body|None=>false end end.
Example marked_delegation_checked:invariant_check delegation_leaf (marked_funding 10) deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma marked_spatial_sound {F} root(start:state 64 F) ev rec:code start=guest_table ->marked_writers root start ev rec ->
forall site s f args b ls rt a,reached root start site s ->calls_here site f args ->marked_spatial f=true ->
QJ.entry_call s f args b ls rt ->List.In a(root_funding_words ev rec) ->table_writes_separate b(set_locals ls(dec_clock s))a.
Proof.
intros C Writers site s f args b ls rt a At Here Good Enter InA.
refine(checked_writer_sites_sound delegation_spatial QQR.hash_site root start a C
(fun q u g xs p loc sh V H K Mk E=>Writers q u g xs p loc sh V H K Mk E a InA) 12 site s f args b ls rt At Here _ Enter).
unfold marked_spatial in Good;cbn[checked_writer_sites]in Good|-*;destruct(delegation_spatial f);[|exact Good].
unfold QQR.hash_site in Good|-*;destruct(bool_decide(f=strlit "keccak256"));[discriminate Good|reflexivity].
Qed.

Theorem marked_calls_sound {F} root(start:state 64 F) ev rec cap:mapped start ->separated_records ev rec [] ->marked_writers root start ev rec ->forall fuel,forall site f args,marked_funding fuel f=true ->calls_here site f args ->
preserves_invocation root start(fun s=>root_credit s ev rec cap)site f args.
Proof.
intros M Geo Writers;induction fuel as[|fuel IH];intros site f args Good Here;cbn[marked_funding]in Good.
all:destruct(fee_name f)eqn:Fee.
1,3:unfold fee_name in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f;
first[exact(root_fee_invocation root start site args ev rec cap M Geo)|exact(root_state_fee_invocation root start site args ev rec cap M Geo)].
all:destruct(leaves_active f &&marked_spatial f)eqn:Space.
2:discriminate Good.
1,2:apply Bool.andb_true_iff in Space as[Active W];apply(protected_root_credit root start site f args ev rec cap (proj1 M) Active);
intros s b ls rt At Enter a InA;exact(marked_spatial_sound root start ev rec (proj1 M) Writers site s f args b ls rt a At Here W Enter InA).
destruct(FLOOKUP guest_table f)as[[ps [body sh]]|]eqn:Fn in Good;[|discriminate Good].
intros s b ls rt r t At Prior Enter E Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as Cs.
pose proof Enter as(vs & A & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(invariant_check_sound root start _ (fun x y=>root_credit_frame x y ev rec cap) pure_statement
(marked_funding fuel) (fun p Pure=>pure_funding_phrase root start p ev rec cap (proj1 M) Pure) IH body Good)as Keep.
apply(Keep _ _ _ Inside (root_credit_frame s (set_locals ls(dec_clock s)) ev rec cap eq_refl Prior) E).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.

Theorem marked_delegation_credit {F}(start en:state 64 F) ev rec cap:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start deleg_body en ->
separated_records ev rec [] ->scratchStart<=w2n rec ->
marked_writers deleg_body en ev rec ->
preserves_phrase deleg_body en(fun s=>root_credit s ev rec cap)deleg_body.
Proof.
intros M B Root Geo Low Writers;pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(invariant_check_sound deleg_body en _ (fun s t=>root_credit_frame s t ev rec cap) delegation_leaf
(marked_funding 10) _ (marked_calls_sound deleg_body en ev rec cap Me Geo Writers 10)
deleg_body marked_delegation_checked).
intros p Q;unfold delegation_leaf in Q;repeat rewrite Bool.orb_true_iff in Q;destruct Q as[[Pure|Header]|Copy].
- exact(pure_funding_phrase _ _ _ _ _ _ (proj1 Me) Pure).
- destruct p;try discriminate Header;intros s r t At Live Run Flow.
pose proof(path_code _ _ (proj1 Me) _ _ At)as C.
apply(root_credit_words s t ev rec cap Live).
+ exact(run_keeps_key _ _ (proj1 active_writer_table) (StoreByte e e0,s) C eq_refl r t Run).
+ exact(run_keeps_key _ _ (proj2 active_writer_table) (StoreByte e e0,s) C eq_refl r t Run).
+ intros a InA;assert(Floor:=proj1(preparation_funding_cell en ev rec a Geo Low InA)).
refine(run_memory_cell (StoreByte e e0) s a C _ (StoreByte e e0,s)(reached_root _ _) eq_refl r t Run).
refine(direct_writer_footprint (fun _ _=>false) header_byte (fun _=>false) (StoreByte e e0) s a Header _ _ _).
* intros site u f args b ls rt Visit Here Bad;discriminate Bad.
* intros ad va u dst val Visit Bad;discriminate Bad.
* intros ad va u dst Visit Mark Dest;exact(reached_header_address start u ad va dst a M B Floor
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Visit)) Mark Dest).
- intros s r t At Live Run Flow.
destruct header_parents as(_ & _ & _ & _ & _ & _ & _ & Parent).
pose proof(marked_left_source _ _ _ _ _ _ Parent eq_refl (proj1 M)
(reached_trans _ _ _ _ _ _ Root At) Copy)as ->.
refine(preserves_plain_call deleg_body en _ (fun x y=>root_credit_frame x y ev rec cap) None _ _ eq_refl _ s r t At Live Run Flow).
apply(protected_root_credit deleg_body en code_copy (strlit "memcpy") copy_args ev rec cap (proj1 Me) eq_refl).
intros u b ls rt Hit Enter a InA;exact(reached_code_copy start u code_copy copy_args b ls rt a M B
(proj1(preparation_funding_cell en ev rec a Geo Low InA)) (reached_trans _ _ _ _ _ _ Root Hit) eq_refl (conj eq_refl eq_refl) Enter).
Qed.




 
End QbXr.

Module QbXs.
Import Qbwn.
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
Import QvA Qb5 QrM.
Import Qab QdO Q3y QQR.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QPj QaFs Q4T Qanf QagD.
Import QG6 Q3S Qj8 QN5 QaHK Qd6 Qax.
Import QabQ Q9F Qjw Qp8 Qm2.
Import QhD Q3y QQR Qxx QhK QtZ QSz.
Import Qjz.
Import QcX2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem empty_local_root_actions input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(depth_prepare,en))) ->empty_depth_authorizations en ->root_actions_at start en.
Proof.
intros D start Setters Last Sites ev rec msg Depth Root Gap Cells Floor Ext Value EntryArena.
destruct(reached_depth_record_order start en (evaluate_decls_functions _ guestAst s0 D) Depth)as(Cursor & actual & Ptr & Init).
rewrite(proj1(proj2 Root))in Ptr;injection Ptr as <-.
assert(Raw:forall entry,reached depth_prepare en deleg_body entry ->forall site s f args b ls rt,
reached deleg_body entry site s ->calls_here site f args ->delegation_unproved f=true ->
QJ.entry_call s f args b ls rt ->forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->
table_writes_separate b(set_locals ls(dec_clock s))addr).
{ intros entry Deleg site s f args b ls rt Visit Here _ Enter addr Field.
apply(descendant_write_separation deleg_body entry b _ addr(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)).
refine(empty_local_delegation_frame input ctxt s0 k en entry ev msg addr D Sites Depth Deleg EntryArena(proj1 Root)
ltac:(lia) Cells Value Ext _ _ _).
- destruct Field as[->| ->];rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia.
- apply(cursor_order_for start en rec _ (evaluate_decls_functions _ guestAst s0 D) Depth(proj1(proj2 Root))).
destruct Field as[->| ->];rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia.
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Field as[Eq|Eq];rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);lia. }
pose proof(initialized_delegation_words input ctxt s0 k en ev rec msg D Depth Root Gap Cells Floor Ext Value Raw)as Delegate.
assert(C:code en=guest_table) by exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Depth).
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
intros site f args Helper Here;unfold depth_helper in Helper;apply orb_true_iff in Helper as[H|H];apply bool_decide_spec in H;subst f.
- apply(protected_root_tag _ _ _ _ _ _ _ C);[vm_compute;reflexivity|].
intros s b ls rt At Enter Local;exact(proj2(Delegate _ _ _ _ _ _ At Here Enter) Local).
- intros s b ls rt r t At Credit Enter Run Flow;apply single_root_credit in Credit.
pose proof(path_code _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One))) by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L) as ->.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Body:reached depth_prepare en dispatch_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(V:gas_cell s ev 112=panSem.Word msg).
{ apply(original_dispatch_message en s ev msg site args C Value);try assumption.
apply(authorization_message_cell en ev msg Me (proj1 Root) Cells Value Ext ltac:(lia)).
intros q u xs p loc sh Visit Call E;exact(proj1(Delegate _ _ _ _ _ _ Visit Call E)). }
assert(Offset:w2n(rec+n2w 16)%w=w2n rec+16) by(apply frame_slot_offset;pose proof(proj1 Cells);lia).
assert(Ord:dispatch_order entry(rec+n2w 16)%w).
{ intros q u Seen Mark;split.
2:{ exact(depth_observed_arenas start en u q M (declaration_base _ _ _ D) Depth EntryArena (reached_trans _ _ _ _ _ _ Body Seen) Mark). }
destruct(depth_reached_order en u (w2n rec) q C Init (reached_trans _ _ _ _ _ _ Body Seen) Mark)as(fp & sp & Fp & Sp & Bound).
exists fp,sp;repeat split;try assumption;lia. }
assert(End:lower+1<=clock t+1)by(pose proof(last_inside _ _ _ _ _ _ Body Run)as T;lia).
pose proof(dispatch_from_account_frames input ctxt s0 k entry ev msg (rec+n2w 16)%w r t D
(reached_trans _ _ _ _ _ _ Depth Body)(proj1 Credit) Cells V Ext ltac:(lia) ltac:(lia)
(bitmap_order_frames_cell entry _ _ (path_mapped _ _ _ _ Me Body) Ord) (reusable_dispatch_setter_frame input ctxt s0 k entry (rec+n2w 16)%w (memory entry(rec+n2w 16)%w) D (reached_trans _ _ _ _ _ _ Depth Body) ltac:(lia) Ord
(timed_setter_frames start entry t r (lower+1) _ Setters (reached_trans _ _ _ _ _ _ Depth Body) Run Flow End)) Run Flow) as Mem.
assert(Allowed:leaves_active(strlit "prepare_dispatch")=true) by(vm_compute;reflexivity).
assert(G:forall key,List.forallb(entry_ok key leaves_active)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(run_keeps_key _ _ Table (dispatch_body,entry) Cs (allowed_callee _ _ Table _ _ _ _ _ _ Cs Enter Allowed) r t Run). }
apply single_root_credit;destruct Credit as(E & Cur & K);unfold singleton_root;rewrite(G _ (proj1 active_writer_table)),(G _ (proj2 active_writer_table)).
split;[exact E|split;[exact Cur|unfold gas_cell;rewrite Mem;exact K]].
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
Import QoS QahZ QpK Qo9 Qd3 QkX QCH QmH QtR Qe2 Qvn Qnh QBO Qo8 QPj QGk Qn4 QF4 Qca Qaq Qfg QY QbH Qcn Qah QQ Qak Qav Qao Qaa QG QJ Qaf Qan QN QT.
Import QaFs QhD Qal5 Qd6 QaHK QN5 Qax Qbo Qa4.
Import Qab QZ QdO Q3y.
Import Q3Z Qxx QQR QhK QtZ QSz.
Import Qjz.
Import Qa83.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Local Example empty_dispatch_decl:
FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem empty_local_log_outcomes input ctxt initial k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(depth_prepare,en))) ->empty_depth_authorizations en ->log_outcomes_at start en.
Proof.
intros D start Setters Last Sites ev msg a Depth Active Message Extent Record Cells Above Fresh
Arena Order cell Later Region p f args s body ls rt result z Helper Here Visit Entry Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Depth)as Me;pose proof(proj1 Me)as Code.
pose proof(path_code _ _ Code _ _ Visit)as Cs.
assert(Delegated:forall q v xs bd loc sh,reached depth_prepare en q v ->calls_here q(strlit "set_delegation")xs ->
QJ.entry_call v(strlit "set_delegation")xs bd loc sh ->forall c,c=(ev+n2w 112)%w \/
(w2n a<w2n c /\fresh_log_field_region ev c) ->table_writes_separate bd(set_locals loc(dec_clock v))c).
{ intros q v xs bd loc sh At Call Enter cell' Choice.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
assert(Id:bd=deleg_body).
{ destruct Enter as(vs & _ & L & _);exact(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ At) Fn L). }
subst bd;pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Call Enter)as Deleg.
refine(empty_local_delegation_frame input ctxt initial k en _ ev msg cell' D Sites Depth Deleg Arena Active
(proj1 Record) Cells Message Extent _ _ _).
- destruct Choice as[->|[Later' _]];[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Record);lia|lia].
- destruct Order as(fp & sp & Fp & Sp & R);exists fp,sp;split;[exact Fp|split;[exact Sp|]].
destruct Choice as[->|[Later' _]];[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);
destruct Fresh as(l & data & Below & Buffer & Header & _);lia|lia].
- intros i In Bad;apply(f_equal w2n)in Bad.
destruct Choice as[Eq|[Later' [Below|Eq]]];try rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);lia. }
unfold depth_helper in Helper;apply orb_true_iff in Helper as[Name|Name];apply bool_decide_spec in Name;subst f.
- exact(run_memory_cell body(set_locals ls(dec_clock s))cell Cs
(Delegated p s args body ls rt Visit Here Entry cell(or_intror(conj Later Region)))
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs Entry)result z Run).
- pose proof Entry as(vs & Operands & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs empty_dispatch_decl Lookup)as ->.
set(inner:=set_locals ls(dec_clock s))in *.
assert(Entered:reached depth_prepare en dispatch_body inner).
{ eapply reached_child;[exact Visit|].
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_trans _ _ _ _ _ _ Depth Entered)as Root.
assert(Value:gas_cell s ev 112=panSem.Word msg).
{ apply(original_dispatch_message en s ev msg p args Code Message);try assumption.
assert(Ace:w2n a<w2n ev)by(destruct Fresh as(l & data & Space & Buffer & Header & _);lia).
apply(authorization_message_cell en ev msg Me Active Cells Message Extent ltac:(lia)).
intros q u xs bd loc sh At Called Enter;exact(Delegated q u xs bd loc sh At Called Enter
(ev+n2w 112)%w(or_introl eq_refl)). }
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table)
depth_prepare en _ _ Code depth_keeps_active Visit))as Current.
assert(Cur:FLOOKUP(globals inner)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Current Active).
assert(Ord:dispatch_order inner cell).
{ intros q u At Mark.
pose proof(reached_trans _ _ _ _ _ _ Entered At)as Within.
split;[|exact(depth_observed_arenas start en u q Map (Qav.declaration_base _ _ _ D)Depth Arena Within Mark)].
destruct(depth_reached_order en u (w2n a) q Code Order Within Mark)
as(fp & sp & Fp & Sp & Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Watched:scratchStart<=w2n cell)by lia.
assert(Away:forall i,i<=192 ->i<>88 ->cell<>(ev+n2w i)%w).
{ destruct Region as[Below|AtLog];[exact(below_dispatch_offsets ev cell Cells Below)|].
intros i Small Diff Eq;apply(f_equal w2n)in Eq;rewrite AtLog in Eq.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
rewrite !frame_address in Eq by lia;lia. }
assert(End:lower+1<=clock z+1)by(pose proof(last_inside _ _ _ _ _ _ Entered Run)as T;lia).
exact(separated_dispatch_from_account_frames input ctxt initial k inner ev msg cell result z
D Root Cur Cells Value Extent Watched Away
(bitmap_order_frames_cell inner cell _ (path_mapped _ _ _ _ Me Entered)Ord)
(reusable_dispatch_setter_frame input ctxt initial k inner cell _ D Root Watched Ord(timed_setter_frames start inner z result (lower+1) cell Setters Root Run Flow End))Run Flow).
Qed.

Import Base.
Import extra.
Import HostMemory.
Import Parameters SourceSemantics.
Import QPV.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QHQ QV4.

Import QWU.

Import QU.
Import Qas.

Import Qbf.
Import QbO.

Import QbM.
Import QzB Qct Qdy QeE.
Import QGN QFS QmG Qt8 Qeg Qdo Qqt QfH QaU QZ Qac.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN QgR.
Import QCQ QFd QD0 QrB Qt9.
Import QPg Qol QUh QEA QAJ QvK QFI BBPc QPp BBJump BBSwap QP1 QQc QQd QNk QIL BBCopy QLk QoT QkY QdE Qpk Qqi QBL Q90 Q91.
Import QtN.
Import QaNn QmH QaK Qag Qaq Qbr2 Qbo1 Qa60 Q3y Qae2 Qagn QaPR Qaa QJ Qan Qaf QG Qazy QbdH QQ QN QT Qarn Qab Qav Qak Qxx Qao Qd3 QY QCH Q5R QxB.
Import QaHK Qax QrF Q0p QbH QQR QaDU Qd6 Qca QYB.
Import QaS QeQ Qai Qc7 Qa1W QaZo Qxr.
Import QPN Q2O.
Import QPM QGk QF4 QdO.
Import Qb4R QPj QoU.
Import Qcoj Qvn Qn4 Qp2 QPi Qbo Qcn Qah Qyn.
Import panSem.
Import QaEX QbA Qcn QJ Qac Qaa Qaf QN QT Qbt QQ Qan QBN Qao.
Import Qn4 Qp2.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import Qe2 QPi QKS.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import QF4 QGk Qn4.
Import QPj Qvn Qb4R.
Import ffi.
Import lemmas.
Import QvA Qb5 QrM.
Import Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QhI QOB Qaq9 QaC QacL QaEX Qbn Qfg.
Import list.
Import Qjo Qnb QR0 Qax QcX QG QbS QeC Qaq.
Import QaS QaF QaO.
Import QkN.

Import QgH QgN Qck QaI QaC Qa1.
Import Qbp QeY Qbt Qa4 QbC Qan.
Import QrK QaEX Q3l Qjx Qcn QbH Qbo Qaa.
Import QEs QrJ QbgY Qsd QFa QcI QF3 QbI.
Import Qu0 QcU Qd3 Qbm Qa02 Qbnq Qab Qof QoU Qv4 Qa96 QbD QhV Qm3 Qrj.
Import Qbcv.
Import QfC Qjy Qbh Qxx.
Import QKw Qbma Qfb Qdk Qai QbpY Qav.
Import QfE.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbMG QGR Q1y QbA QaEX Qof Qbt Qag QQ QT QeY QkX Q3l Qjx Qd3 QN QJ Qac Qab QZ Qaj QaC QaI QcD Qc0 QYk Qaf Qao QY QU Qbp Qcc.
Import SourceSemantics.
Import QcdR Qb4Q QcdS QbXq QcdT QaEX QbH Qm3 QbUq QmH QCH Qe2 QaK QQ QG Qac Qab Qaa Qak Qav Qca Qan Qdk Qfb.
Import QcDq.
Import Qb4P QhK QtZ QrP Qh0 Qai Qax.
Import QbXr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem empty_delegation_callee_words input ctxt s0 k en entry ev msg addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
empty_depth_authorizations en ->reached QG.entry_call start depth_prepare en ->
reached depth_prepare en deleg_body entry ->guest_arenas en ->active_child en ev ->scratchStart<=w2n ev ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->scratch_order(w2n addr)(globals en) ->
forall q u f xs b ls rt,reached deleg_body entry q u ->calls_here q f xs ->delegation_unproved f=true ->QQR.hash_site q f=true ->
QJ.entry_call u f xs b ls rt ->table_writes_separate b(set_locals ls(dec_clock u))addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(delegation_requires_authorizations en entry ev msg Me Ev Cells Message Deleg)as(te & count & Te & Count & Pos).
destruct(Raw ev msg te count Ev Low (proj1 Cells) Message Ext Te Count Pos entry Deleg)as(Recipient & Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(depth_recipient_seed en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(authorization_table_inputs_sound input ctxt s0 k entry D At
(empty_authorization_source_rows_sound input ctxt s0 k entry ev D At Active Low (proj1 Cells)
(fun v V=>depth_observed_arenas start en v decode_call M (declaration_base _ _ _ D)Depth Arena
(reached_trans _ _ _ _ _ _ Deleg V)eq_refl) Seed Inputs))as Tables.
intros q u f xs b ls rt Visit Here Other Mark Enter.
destruct(decide(f=strlit "keccak256"))as[->|Diff].
- pose proof(reached_trans _ _ _ _ _ _ At Visit)as All.
assert(Matched:lookup_hash_mark q=true)by exact Mark.
pose proof(marked_left_source _ lookup_hash_call Q2O.hash_tail start u q (proj1 Q2O.hash_parents) eq_refl (proj1 M) All Matched)as ->.
destruct Here as[_ EqArgs];subst xs;exact(lookup_hash_writes input ctxt s0 k u b ls rt addr D All Enter High).
- exact(authorization_writer_sound input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order
(layout_writer_sites entry (path_code _ _ (proj1 M) _ _ At) Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.

Theorem empty_range_delegation_credit input ctxt s0 k lower en ev rec msg gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
empty_depth_authorizations en ->reached QG.entry_call start depth_prepare en ->lower<=clock en ->
separated_records ev rec [] ->scratchStart<=w2n rec ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
root_credit en ev rec gas ->delegation_funding_at en ev rec gas.
Proof.
intros D start U P Raw Root Cut Geo Low Link Ext Credit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof Geo as(Fr & Gap & _);pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
pose proof Credit as((Ev & Cur & _) & _).
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:handler_frame_cells ev).
{ apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]. }
pose proof(timed_depth_entry_arenas start en lower M (Qav.declaration_base _ _ _ D) U P Root Cut)as Arena.
assert(Up:forall a,List.In a(root_funding_words ev rec) \/a=(ev+n2w 112)%w ->w2n rec<=w2n a).
{ intros a [[<-|[<-|[<-|[]]]]| ->];rewrite frame_slot_offset by lia;lia. }
assert(Body:forall site s args b ls rt,reached depth_prepare en site s ->calls_here site(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->
b=deleg_body /\reached depth_prepare en deleg_body(set_locals ls(dec_clock s))).
{ intros site s args b ls rt At Here Enter;pose proof(path_code _ _ C _ _ At)as Cs.
pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->;split;[reflexivity|].
eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
split.
- intros site args Here s b ls rt r z At Live Enter Run Flow.
destruct(Body site s args b ls rt At Here Enter)as(-> & Inside).
set(st:=set_locals ls(dec_clock s)) in *.
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as Top.
refine(marked_delegation_credit start st ev rec gas M (Qav.declaration_base _ _ _ D) Top Geo Low _
st r z (reached_root _ _) (root_credit_frame s st ev rec gas eq_refl Live) Run _).
+ intros p u f xs q loc sh Hit Call Class Mark Entry a InA.
pose proof(Up a (or_introl InA))as Ua.
destruct(delegation_unproved f)eqn:Un.
* exact(empty_delegation_callee_words input ctxt s0 k en st ev msg a D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia)
(cursor_order_for start en rec _ (proj1 M) Root Cur Ua) p u f xs q loc sh Hit Call Un Mark Entry).
* assert(More:f<>strlit "keccak256")by(intros ->;discriminate Un).
refine(quiet_delegation_words input ctxt s0 k st a D Top ltac:(lia) p u f xs q loc sh Hit Call Class Un Entry).
+ destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
- intros site s args b ls rt At Here Enter.
destruct(Body site s args b ls rt At Here Enter)as(-> & Inside).
pose proof(Up _ (or_intror eq_refl))as Ua.
refine(empty_local_delegation_frame input ctxt s0 k en _ ev msg (ev+n2w 112)%w D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia)
(cursor_order_for start en rec _ (proj1 M) Root Cur Ua) _).
intros i Li Eq;apply(f_equal w2n)in Eq;cbn[List.In]in Li.
repeat(destruct Li as[<-|Li];[rewrite !frame_slot_offset in Eq by lia;lia|]);exact Li.
Qed.

 
End QbXs.

Module QbMH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaj Qaf QU.
Import QgH QaV QeQ Qbn Qcy QaL Qag.
Import Qcv Qcp Qa5.
Import QcU Qbm QkN QaP.
Local Opaque guest_table guestAst evaluate.
Import Lia.
Import Qu0.
Open Scope N_scope.
Lemma snapshot_tick {F}(v z:state 64 F):
child_run root_snapshot_bind v snapshot_before_start z ->clock z+1<=clock v.
Proof.
intros E;unfold root_snapshot_bind in E;inversion E;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? & Tick)end.
change(clock v-1+1<=clock v);lia.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? & Tick)end.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),?u)|-_=>pose proof(evaluate_clock _ _ _ _ H)as Le;
change(clock u<=clock v-1)in Le;change(clock u+1<=clock v);lia end.
Qed.
Theorem timed_snapshot_tick {F}(start x:state 64 F):code start=guest_table ->
reached QG.entry_call start process_launch_tail x ->exists s z,clock x+1<=clock s /\
reached QG.entry_call start prepared s /\evaluate(snapshot_store,z)=(None,x) /\memory_globals z=memory_globals s /\exists w,has_word z(strlit "snapshot")w.
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P QG.entry_call start x process_launch_tail Code eq_refl eq_refl X eq_refl)
as(p & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Edge) as T1.
apply before_start_exact in Mark;subst p;unfold snapshot_before_start in Edge;inversion Edge;subst.
destruct(reached_incoming _ _ _ D1 P1 QG.entry_call start z snapshot_before_start Code eq_refl eq_refl At eq_refl)
as(p & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Step) as T2.
apply snapshot_bind_exact in Mark;subst p;pose proof(snapshot_tick _ _ Step)as Tick.
assert(Mem:memory_globals z=memory_globals v /\exists w,has_word z(strlit "snapshot")w).
{ unfold root_snapshot_bind in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One |- _=>destruct(shaped_one a H) as[w ->];exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n"))) eq_refl st last _ (path_code _ _ Code _ _ R) B) end. }
destruct(reached_incoming _ _ _ D2 P2 QG.entry_call start v root_snapshot_bind Code eq_refl eq_refl R eq_refl)
as(p & s & Prep & Before & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Before) as T3.
apply prepared_exact in Mark;subst p;rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
exists s,z;split;[lia|auto].
Qed.
End QbMH.

Module Qa03.
Import QbXs.
Import QaTf QbMH.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QnT Qca QFs.
Import QGR Qd3 QaI QaC QaO.
Import Parameters.
Import Qaa QUl Qrj Qam3 Qaqc QYk Qu0 Qfb Qai Qdy Qav Qax Qdk.
Import Qanf Qkq.
Import QeC Qaq.
Import Qjz QhK QtZ QcX2.
Theorem prepared_message_root_exited input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
setter_tables_from start(lower+1) ->exited_authorizations start lower ->lower<=clock x ->reached QG.entry_call start process_launch_tail x ->
exists ev rec,singleton_root x ev rec /\w2n rec+104<=w2n ev /\handler_frame_cells ev /\
frame_record ev /\scratchStart<=w2n rec.
Proof.
intros D start Prior Saved Setters Rows Low At;assert(C:code start=guest_table) by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start) by(split;[exact C|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(declaration_base _ _ _ D).
destruct(timed_snapshot_tick start x C At) as(s & z & Clock & Site & Store & Same & w & V).
destruct(timed_preparation_origin start s C Site) as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & (msg & Msg & Op) & InData & OutData & Path & Prep).
destruct(timed_root_message start opening msg C Open Op) as(proc & Time & Process & Ptr & _).
pose proof(process_message_extent start proc msg lower Map (paired_earlier_constructors start lower Map Base Prior Saved) ltac:(lia) Process Ptr) as Extent.
pose proof(paired_message_arenas start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia)) as Arenas.
assert(A:guest_arenas frame) by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(installed_frame_words input ctxt s0 k QG.entry_call (function_body guestFn_frame_open) frame (strlit "ev") D Enter ltac:(cbn;auto)) as(parent & Parent).
pose proof(installed_frame_words input ctxt s0 k QG.entry_call (function_body guestFn_frame_open) frame (strlit "cur_cont") D Enter ltac:(cbn;auto)) as Cur.
destruct(heap_message_record_layout frame done_ parent (n2w 0)msg ret (path_mapped _ _ _ _ Map Enter) A Extent Parent Cur Kind Msg Run)
as(ev & rec & Returned & Active & Record & Gap & Cells & Value & Floor & Away).
assert(FA:frame_arena frame).
{ destruct A as(h & fp & sp & (_ & Fp & Sp) & _ & _ & Lo & Order & Hi & _).
exists fp,sp;auto 8. }
destruct(open_returns_record frame done_ ret(path_code _ _ C _ _ Enter)FA Run)
as(allocated & Exact & Layout).
rewrite Returned in Exact;injection Exact as <-.
destruct(frame_open_link frame done_ parent(n2w 0)msg ret Parent Cur Kind Msg Run) as(c & r & prev & _ & Ec & Rc & _ & _ & Tag & _).
rewrite Active in Ec;injection Ec as <-;rewrite Record in Rc;injection Rc as <-.
assert(Pub:singleton_root u ev rec) by(exact(singleton_root_frame done_ u ev rec OutData (conj Active(conj Record Tag)))).
assert(Mu:mapped u) by exact(path_mapped _ _ _ _ Map Path).
assert(Foot:forall en,reached preparation u depth_prepare en ->memory_globals en=memory_globals u ->
reservoir_tag_separate en ev rec /\depth_tag_actions en ev rec).
{ intros en Edge Eq;pose proof(singleton_root_frame u en ev rec Eq Pub) as Root;split.
- apply(published_message_misses_reservoir_tag en ev rec msg (path_mapped _ _ _ _ Mu Edge) Root Cells);[|exact Away].
unfold gas_cell;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value.
- assert(AtOpen:guest_arenas done_)by exact(open_preserves_arenas frame done_ _ (path_mapped _ _ _ _ Map Enter) A Run Logic.I).
assert(Entry:guest_arenas en).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd Eq:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact AtOpen. }
assert(Pu:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
apply(empty_local_root_actions input ctxt s0 k en lower D Setters ltac:(pose proof(exit_inside _ _ _ _ _ _ Prep Edge);lia) (Rows u en Pu Tu Edge Eq ltac:(rewrite Prep;cbn [snd];lia)) ev rec msg);try assumption.
2:{ unfold gas_cell;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
eapply reached_trans;[eapply reached_child;[exact Path|apply seq_left_run]|exact Edge]. }
pose proof(singleton_root_frame s z ev rec Same (normal_prepare_actions u s ev rec Mu Pub Gap Cells Foot Prep)) as(E & R & K).
destruct(stored_word z x _ _ _ _ (gas_address_eval z _ rec 24 R) (V:eval z(Var Local(strlit "snapshot"))=_) Store) as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store) as(_ & G);exists ev,rec;split;[|exact(conj Gap(conj Cells(conj Layout Floor)))];unfold singleton_root;rewrite G;split;[exact E|split;[exact R|]].
unfold gas_cell;rewrite Keep;[exact K|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End Qa03.

Module Qba1.
Import QbXs.
Import QaTf QbMH.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QnT Qca QFs.
Import QGR Qd3 QaI QaC QaO.
Import Parameters.
Import Qaa QUl Qrj Qam3 Qaqc QYk Qu0 Qfb Qai Qdy Qav Qax Qdk.
Import Qanf Qkq QeC.
Import Qj8 Qd6 QiT QFD QLO Qo9 QpK Qarf QahZ QY Qaq Qfg.
Import QoS Qjz QhK QtZ Qa83.
Theorem prepared_ordered_logs_exited input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
setter_tables_from start(lower+1) ->exited_authorizations start lower ->
lower<=clock x ->reached QG.entry_call start process_launch_tail x ->
exists ev rec,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\fresh_logs_above x ev(rec+n2w 103)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(timed_snapshot_tick start x C At)as(s & z & Clock & Site & Store & Same & w & Snapshot).
destruct(timed_preparation_origin start s C Site)
as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & (msg & Msg & Op) & InData & OutData & Path & Prep).
destruct(timed_root_message start opening msg C Open Op)as(proc & Time & Process & Ptr & _).
pose proof(process_message_extent start proc msg lower Map
(paired_earlier_constructors start lower Map Base Prior Saved)ltac:(lia)Process Ptr)as Extent.
pose proof(paired_message_arenas start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia))as Arenas.
assert(A:guest_arenas frame)by(unfold guest_arenas,arena_pointers in *;
rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(installed_frame_words input ctxt s0 k QG.entry_call
(function_body guestFn_frame_open)frame (strlit "ev")D Enter ltac:(cbn;auto))as(parent & Parent).
pose proof(installed_frame_words input ctxt s0 k QG.entry_call
(function_body guestFn_frame_open)frame (strlit "cur_cont")D Enter ltac:(cbn;auto))as Cur.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(heap_message_record_layout frame done_ parent(n2w 0)msg ret Mf A Extent Parent Cur Kind Msg Run)
as(ev & rec & Returned & Active & Current & Gap & Cells & Value & Floor & Away).
assert(FA:frame_arena frame).
{ destruct A as(h & fp & sp & (_ & Fp & Sp) & _ & _ & Lo & Order & Hi & _).
exists fp,sp;auto 8. }
destruct(open_returns_record frame done_ ret(proj1 Mf)FA Run)as(allocated & Exact & Layout).
rewrite Returned in Exact;injection Exact as <-.
destruct(frame_open_places_fresh_log_buffer frame done_ parent(n2w 0)msg ret Mf Parent Cur Kind Msg Run)
as(other & linked & Other & _ & Linked & _ & _ & Logs & AddressOrder).
rewrite Returned in Other;injection Other as <-;rewrite Current in Linked;injection Linked as <-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply frame_address;lia).
assert(Above:scratchStart<=w2n a)by lia.
pose proof(open_preserves_arenas frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(frame_open_record_order frame done_ ret(proj1 Mf)Run)as(_ & cursor & Key & Order).
rewrite Current in Key;injection Key as <-.
assert(OpenedOrder:scratch_order(w2n a)(globals done_)).
{ destruct Order as(fp & sp & Fp & Sp & Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(StartLogs:fresh_logs_above done_ ev a).
{ apply(fresh_logs_separate_cell done_ ev a Logs);intros l data L Data;
pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:fresh_logs_above u ev a).
{ apply(fresh_log_fields_memory_frame done_ u ev a Layout StartLogs);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
assert(PrepLogs:fresh_logs_above s ev a).
{ refine(returning_preparation_keeps_fresh_logs u s ev a(proj1 Mu)Layout FromOpen _ Prep).
intros en result value Depth In Call.
assert(Dp:reached QG.entry_call start depth_prepare en).
{ eapply reached_trans;[eapply reached_child;[exact Path|apply seq_left_run]|exact Depth]. }
assert(Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd In:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact Active. }
assert(Message:gas_cell en ev 112=panSem.Word msg).
{ unfold gas_cell;rewrite(f_equal fst In:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
assert(EnLogs:fresh_logs_above en ev a).
{ apply(fresh_log_fields_memory_frame u en ev a Layout FromOpen);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
assert(EnArena:guest_arenas en)by(unfold guest_arenas,arena_pointers in *;rewrite G;exact DoneArena).
assert(EnOrder:scratch_order(w2n a)(globals en))by(rewrite G;exact OpenedOrder).
intros cell Later Region.
pose proof(path_mapped _ _ _ _ Map Dp)as Men.
assert(Pu:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
refine(depth_prepare_outcome_keeps_log_cell en result ev msg value cell Men Ev Message Cells Extent _ _
(empty_local_log_outcomes input ctxt s0 k en lower D Setters ltac:(pose proof(exit_inside _ _ _ _ _ _ Prep Depth);lia) (Rows u en Pu Tu Depth In ltac:(rewrite Prep;cbn [snd];lia)) ev msg a Dp Ev Message Extent Layout Cells Above EnLogs EnArena EnOrder cell Later Region)Call).
- lia.
- destruct Region as[Below| ->];[lia|rewrite frame_address by lia;lia].
}
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.QoS.preparation_keeps_key_when_returning u s (strlit "cur_cont")(proj1 Mu)
(proj2 active_writer_table)(proj2 ProofBatch0066.QoS.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.QoS.preparation_keeps_key_when_returning u s (strlit "ev")(proj1 Mu)
(proj1 active_writer_table)(proj1 ProofBatch0066.QoS.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Active. }
destruct(stored_word z x (gas_addr(strlit "cur_cont")24)(Var Local(strlit "snapshot"))
(rec+n2w 24)%w w (gas_address_eval z _ rec 24 Curz)Snapshot Store)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Globals).
exists ev,rec;rewrite Globals;split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|]]]]].
assert(After:fresh_logs_above x ev a).
{ apply(fresh_log_fields_memory_frame s x ev a Layout PrepLogs);intros addr Later.
rewrite Keep.
- exact(f_equal(fun m=>m addr)(f_equal fst Same)).
- intro Eq;apply(f_equal w2n)in Eq;rewrite frame_address in Eq by lia;lia. }
exact After.
Qed.

Theorem prepared_fresh_log_outcomes_exited input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
setter_tables_from start(lower+1) ->exited_authorizations start lower ->
lower<=clock x ->reached QG.entry_call start process_launch_tail x ->
exists ev rec,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
fresh_logs_above x ev(rec+n2w 16)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
destruct(prepared_ordered_logs_exited input ctxt s0 k x lower D Prior Saved Setters Rows Low At)
as(ev & rec & E & C & Fr & Floor & Gap & l & data & Older & Rest).
exists ev,rec;split;[exact E|split;[exact C|exists l,data;split;[|exact Rest]]].
destruct Fr as(_ & Room & _);change scratchEnd with 2965299200 in Room.
rewrite frame_address in Older by(change(dimword 64)with 18446744073709551616;lia).
rewrite frame_address by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qba1.

Module QcX3.
Import Qba.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH.
Import QmH QhP QaK.
Import QJJ Qc9 QaLR.

Import Qfx Qs6 QYk.
Import QaDK Qh0 QzI.

Import Qn4 QYB Qbr Qcj QaY Qau QbPc.
Import Lia.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma dispatch_suffix_tick {F}(en t:state 64 F)rv:
evaluate(dispatch_after_authorizations,en)=(Some(panSem.Return rv),t) ->
clock t+1<=clock en.
Proof.
change(evaluate(Seq Skip(Seq dispatch_discard depth_exit),en)=(Some(panSem.Return rv),t) ->clock t+1<=clock en).
rewrite skip_before_eval;intro Run.
pose proof(returning_call_ticks _ _ _ _ _ _ Run)as NZ.
destruct(seq_return_after _ _ _ _ _ (fun s z w E=>no_return_sound(dispatch_discard,s)eq_refl _ _ E w eq_refl) Run)as(mid & Call & Rest).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & rt & v & u & _ & _ & Body & _ & ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock u<=clock en-1)in T.
pose proof(evaluate_clock _ _ _ _ Rest)as L;change(clock t<=clock u)in L;lia.
Qed.

Lemma auth_without_return:no_return depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delegation_exit_tick {F}(en fin entry:state 64 F)rv:
code en=guest_table ->evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) ->
reached depth_prepare en deleg_body entry ->
clock fin+1<=clock(snd(evaluate(deleg_body,entry))).
Proof.
intros C Run At.
destruct delegation_body_cut as(Closed & Init & End).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init End At)as(site & x & Call & R & Sub).
rewrite depth_message_origin in R,Run;rewrite skip_before_eval in Run.
destruct(reach_first _ _ _ _ R)as[(<- & _)|(a & u & Edge & Tail)];[discriminate Call|];inversion Edge;subst.
- rewrite(excluded_reach _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail)in Call;discriminate.
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & v & E & Path)];[discriminate Call|].
unfold depth_message_decl in E,Run;inversion E;subst.
destruct(finished_decl false _ _ _ _ _ _ _ Run)as(val1 & z1 & Read1 & Body1 & ->).
match goal with H:eval en _=Some _ |- _=>rewrite H in Read1;injection Read1 as <- end.
rewrite depth_environment_shape in Path,Body1.
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(q & v & Step & More)];[discriminate Call|];inversion Step;subst.
destruct(finished_decl false _ _ _ _ _ _ _ Body1)as(val2 & z2 & Read2 & Body2 & ->).
match goal with H:eval (set_var _ _ _) _=Some _ |- _=>rewrite H in Read2;injection Read2 as <- end.
destruct(reach_first _ _ _ _ More)as[(<- & _)|(q & v & Step' & Rest)];[discriminate Call|];inversion Step';subst.
+ destruct(seq_return_after _ _ _ _ _ (fun s z w E=>no_return_sound(depth_authorizations,s)auth_without_return _ _ E w eq_refl) Body2)as(after & Auth & Suffix).
pose proof(dispatch_suffix_tick _ _ _ Suffix)as Tick.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Rest Sub))as B.
rewrite Auth in B;exact(N.le_trans _ _ _ Tick B).
+ assert(Code:code v=guest_table)by(match goal with H:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H)C)end).
pose proof(excluded_reach _ _ nested_delegation_excluded _ _ _ _ Code dispatch_suffix_excludes Rest)as No;rewrite No in Call;discriminate Call.
Qed.
End QcX3.

Module QbzT.
Import QaSb Qbwm.
Import Qbwn.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QaDU QaNn QmH Qah Qcn QaK Qag Qaq Qca Qbr2 Qbo1 Qa60 Q3y Qae2 Qagn Qn4 QaPR Qaa QJ Qan Qaf QG QPj QdO Qazy QbdH QQ QN QT Qarn Qab Qav Qak Qxx Qao Qd3 QY QCH Q5R QxB.
Open Scope N_scope.
Local Opaque evaluate.

Import QaHK Qax QrF Q0p QbH QQR QPM QaDU Qd6 Qca QPj QF4 QGk QYB.
Import QaS QeQ Qai Qc7 Qa1W QaZo Qxr.
Import Qjz QcDp QcX3 Qa4V QaY QbRS.
Open Scope N_scope.
Definition return_authorizations {F}(start:state 64 F)lower:=forall prep en,
reached QG.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
(exists rv fin,evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
empty_depth_authorizations en.

Theorem catalog_return_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
invocation_warming_catalogs start(lower+1) ->creation_authorization_environment start(lower+1) ->
ready_timed_writer_sites start(lower+1) ->return_authorizations start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same (rv & fin & Result & Cut) ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(delegation_exit_tick en fin entry rv
(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ At Step)) Result Visit)as Bound.
assert(ClockEnd:lower+1<=clock fin+1)by lia.
destruct(ready_timed_at_zero entry(ready_writers_above_exit entry (lower+1) (N.le_trans _ _ _ ClockEnd Bound)
(Writers prep en entry At Step Same Visit)))as(Cat & Gate & J & Dt & W).
exact(empty_delegation_catalog_rows input ctxt s0 k entry D (reached_trans _ _ _ _ _ _ At ToEntry) Cat Gate J Dt W). }
exact(prepared_positive_recipient input ctxt s0 k prep en lower ev msg te count D U P
(catalog_open_recipients start (lower+1) M (declaration_base _ _ _ D) U P Catalog Create)
At Time Same Active Msg Te Cnt Pos).
Qed.
End QbzT.

Module QAR.
Import QaSb Qbwm.
Import QaP.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QaDU QaNn QmH Qah Qcn QaK Qag Qaq Qca Qbr2 Qbo1 Qa60 Q3y Qae2 Qagn Qn4 QaPR Qaa QJ Qan Qaf QG QPj QdO Qazy QbdH QQ QN QT Qarn Qab Qav Qak Qxx Qao Qd3 QY QCH Q5R QxB.
Open Scope N_scope.
Local Opaque evaluate.

Import QaHK Qax QrF Q0p QbH QQR QPM QaDU Qd6 Qca QPj QF4 QGk QYB.
Import QaS QeQ Qai Qc7 Qa1W QaZo Qxr.
Import Qjz QcDp QcX3 Qa4V QaY QbRS.
Open Scope N_scope.
Import QbzT QaTf.
 
Definition completed_authorizations {F}(start:state 64 F) lower:=
exited_authorizations start lower /\return_authorizations start lower.

Lemma completed_authorizations_up {F}(start:state 64 F) low high:
low<=high ->completed_authorizations start low ->completed_authorizations start high.
Proof.
intros Le (Exit & Ret);split.
- intros prep en At Time Step Same E;exact(Exit prep en At ltac:(lia) Step Same ltac:(lia)).
- intros prep en At Time Step Same (rv & fin & Done & Last).
exact(Ret prep en At ltac:(lia) Step Same (ex_intro _ rv(ex_intro _ fin(conj Done (N.le_trans _ _ _ Le Last))))).
Qed.
Theorem catalog_completed_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
invocation_warming_catalogs start(lower+1) ->creation_authorization_environment start(lower+1) ->
ready_timed_writer_sites start(lower+1) ->completed_authorizations start lower.
Proof.
intros D start U P Cat Create Sites.
exact(conj(catalog_exited_authorizations input ctxt s0 k lower D U P Cat Create Sites)
(catalog_return_authorizations input ctxt s0 k lower D U P Cat Create Sites)).
Qed.

 
Theorem guarded_completed_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
invocation_warming_catalogs start(lower+1) ->creation_authorization_environment start(lower+1) ->
(lower<=clock start ->ready_timed_writer_sites start(lower+1)) ->completed_authorizations start lower.
Proof.
intros D start U P Cat Create Sites.
destruct(N.le_gt_cases lower (clock start))as[InRange|Past].
- exact(catalog_completed_authorizations input ctxt s0 k lower D U P Cat Create (Sites InRange)).
- split;intros prep en At Time;pose proof(path_clock_bound _ _ _ _ At);lia.
Qed.
End QAR.

Module QaBP.
Import Qbwn.
Import Qjz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGR Qa4 QYk QmH Qjx Qbp Qag Qcc Qd3 QkX QeY Qbt QG6 QbC Qca Qaq Qfg QaC QaI Qaj QY QU Qcn Qah QJ Qan Qaf Qab QQ Qbo QG QN QT QbH QcD Qc0 Qao.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Import QahZ QaK QaMx Qej Q1y QbA Qak Qaa QaP Qai Qax QcZ.

Import QaS Qe2 QRW QFA QqV QuN QaTL QPM QaQN Qeq QhK QtZ QSz QhD QmH QCH Qn4 Q6K Q3S Qca QKw QJ Qan QkX QZ Qav QazR QbC Qag.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQR Qeq QPM QRW QPj QdO QhK QtZ Qaq Qwi QG QQ QT QN QJ QZ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai QaS Qd3 QbH Qag Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qeq QPM QRW QPj QhK QtZ Qaq Qwi QG QQ QT QN QJ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai QaS Qd3 QbH Qag Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import Qab QZ QdO Q3y QQR.
Open Scope N_scope.
Import QAJ Q3y.
Import Q4H QbV QKw QaK Qv5 Qyr Qeq QaHK Qax Qaz Qaq QaNn QhD QbL Qca QoS Qc7.
Example opening_arena_check:arena_check(add_arena_routine opening_routines(strlit "frame_new"))frame_open_body=true.
Proof. vm_compute;reflexivity. Qed.


Import QAJ QEA QbzT.
Definition return_depth_field_authorizations {F}(field:word 64->word 64->Prop)(start:state 64 F) lower:=forall prep en ev rec msg,
reached QG.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
(exists rv fin,evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
(forall a,a=(ev+n2w 112)%w \/field ev a ->authorization_word_sites en msg a).

Definition return_depth_operand_authorizations {F}:=@return_depth_field_authorizations F operand_stack_field.
Definition return_depth_buffer_authorizations {F}:=@return_depth_field_authorizations F buffer_header_field.

Theorem return_guarded_depth_fields input ctxt s0 k lower (field:word 64->word 64->Prop):
(forall ev a,field ev a ->prepared_layout_field ev a) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations field start lower ->
forall s en fin ev rec v,
reached QG.entry_call start preparation s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
reached preparation s depth_prepare en ->memory_globals en=memory_globals s ->
evaluate(depth_prepare,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
forall a,field ev a ->memory fin a=memory en a.
Proof.
intros Class D start U P Setters Sites prep en fin ev rec v Site Ev Cur Fr Gap Inside Same Run Cut a Field.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
assert(Time:lower<=clock prep)by(pose proof(path_clock_bound _ _ _ _ Inside);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:active_child en ev)by(unfold active_child in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Cut))) V Ext)as Auth.
assert(Init:QazR.word_locals start).
{ change(QazR.word_locals s0);eapply declarations_keep_word_locals;[exact D|apply wl_empty]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(prepared_layout_offset _ _ (Class ev a Field))as(i & Fits & ->);rewrite frame_slot_offset by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i [48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(prepared_layout_offset _ _ (Class ev a Field))as(i & Fits & ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !frame_slot_offset in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/ cell=a ->
table_writes_separate b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(initialized_delegation_word input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite frame_slot_offset by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app [48;56;80] [64;72;184;192] i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(depth_prepare_layout_field en fin ev msg v a Me A V Cells Fr Ext (Class ev a Field));[| |exact Run].
- intros p x At;exact(proj1(reached_word_locals QG.entry_call start p x (proj1 M) eq_refl Init(reached_trans _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold depth_helper in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+ exact(run_memory_cell body(set_locals ls(dec_clock x))a (path_code _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qbo.checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ At)Enter)r z Body).
+ pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in *.
assert(R:reached depth_prepare en dispatch_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:gas_cell x ev 112=panSem.Word msg).
{ apply(original_dispatch_message en x ev msg site args C V);try assumption.
apply(authorization_message_cell en ev msg Me A Cells V Ext (proj1 Fr)).
intros; eapply Delegate;try eassumption;now left. }
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C depth_keeps_active At))as G.
pose proof(opened_record_order_at_dispatch start prep en entry lower ev rec a M (declaration_base _ _ _ D) U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(pose proof(finished_inside _ _ _ _ _ _ _ _ Run R Body);lia).
exact(dispatch_exact_offsets_from_accounts input ctxt s0 k entry ev msg a r z D Global (eq_trans G A) Cells Msg Ext Floor Away
(bitmap_order_frames_cell entry a _ (path_mapped _ _ _ _ Me R) Ord)
(reusable_dispatch_setter_frame input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r (lower+1) a Setters Global Body Good End))Body Good).
Qed.

Theorem return_guarded_depth_operands input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_operand_authorizations start lower ->depth_operand_fields start lower.
Proof. exact(return_guarded_depth_fields input ctxt s0 k lower operand_stack_field (fun ev a H=>or_introl H)). Qed.
Definition return_preparation_field_sites {F}(start:state 64 F) lower:=forall prep en ev rec msg,
reached QG.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
(exists rv fin,evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
forall a,a=(ev+n2w 112)%w \/prepared_layout_field ev a ->nonhash_preparation_sites en msg a.

Theorem return_preparation_field_authorizations input ctxt s0 k lower field:
(forall ev a,field ev a ->prepared_layout_field ev a) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
return_preparation_field_sites start lower ->return_depth_field_authorizations field start lower.
Proof.
intros Class D start Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Choice.
assert(Field:addr=(ev+n2w 112)%w \/prepared_layout_field ev addr)by(destruct Choice;[now left|right;now apply Class]).
pose proof(Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field)as Raw.
intros te count T Cnt Pos entry InDeleg site s f args b ls rt Site Call Sel Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Hit InDeleg)as At.
destruct Layout as((Lo & Hi & Al) & Ev & _).
assert(Off:exists i,List.In i [112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|].
destruct(prepared_layout_offset _ _ F)as(i & I & E);exists i;split;[now right|exact E]. }
destruct Off as(i & Off & Eq).
change(w2n ev+280<=2965299200)in Hi.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:scratchStart<=w2n addr)by(rewrite Eq,frame_slot_offset by(cbn in Off;intuition lia);lia).
apply(descendant_write_separation deleg_body entry b (set_locals ls(dec_clock s)) addr
(entry_reached _ _ _ _ _ _ _ _ _ Site Call Enter)).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (path_code _ _ (proj1 M) _ _ Hit) depth_keeps_active InDeleg))as G.
assert(Active:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals en=globals prep)).
refine(delegation_nonhash_footprint input ctxt s0 k entry ev addr D At (eq_trans G Active) High _ _).
- intros j J Bad;rewrite Eq in Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by(cbn in Off,J;intuition lia).
cbn in Off,J;intuition lia.
- intros q u g xs body loc sh Visit Here SelG Diff E;destruct(delegation_cases g SelG)as[->|[->|Other]].
+ exact(heap_table_constructor_writes start u q xs body loc sh addr M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ At Visit) Here E High).
+ exact(delegation_nibble_writes input ctxt s0 k entry q u xs body loc sh addr D At Visit Here E High).
+ exact(Raw te count T Cnt Pos entry InDeleg q u g xs body loc sh Visit Here Other Diff E).
Qed.
Theorem return_prepared_authorization_fields input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
return_authorizations start lower ->return_preparation_field_sites start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field
te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Diff Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:active_child en ev)by(unfold active_child;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_ & Hi & _);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:handler_frame_cells ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite <-(proj2 Me);
exact(frame_record_slot_domain en ev Me Record i ltac:(lia) Align)]. }
assert(Off:exists i,List.In i [112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|];destruct(prepared_layout_offset _ _ F)as(i & I & E);exists i;split;[now right|exact E]. }
destruct Off as(i & Off & ->).
apply(descendant_write_separation deleg_body entry b _ _ (entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(empty_local_delegation_frame input ctxt s0 k en entry ev msg _ D (Raw prep en Root Time Depth Same Exit) At Deleg
(preparation_depth_arenas start prep en lower M (declaration_base _ _ _ D) U P Root Time Same)
Active (proj1 Record) Cells Msg Ext _ _ _).
- rewrite frame_slot_offset by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(cursor_order_for start en rec _ (proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite frame_slot_offset by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End QaBP.

Module QcX4.
Import QbzT Qbwn QaBP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qca Qn4 Q3y Qav QdO QZ QaK Qak QQ Qab Qai QaNn QEA Qjz Qaa QN QQR QG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem return_receipt_packet_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
return_authorizations start lower ->return_depth_field_authorizations (fun ev a=>a=(ev+n2w 136)%w) start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field
te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:active_child en ev)by(unfold active_child;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_ & Hi & _);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:handler_frame_cells ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite <-(proj2 Me);
exact(frame_record_slot_domain en ev Me Record i ltac:(lia) Align)]. }
assert(Off:exists i,List.In i [112;136] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|Eq];[exists 112|exists 136];split;cbn;auto. }
destruct Off as(i & Off & ->).
apply(descendant_write_separation deleg_body entry b _ _ (entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(empty_local_delegation_frame input ctxt s0 k en entry ev msg _ D (Raw prep en Root Time Depth Same Exit) At Deleg
(preparation_depth_arenas start prep en lower M (declaration_base _ _ _ D) U P Root Time Same)
Active (proj1 Record) Cells Msg Ext _ _ _).
- rewrite frame_slot_offset by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(cursor_order_for start en rec _ (proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite frame_slot_offset by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End QcX4.

Module QcDr.
Import QbzT Qbwn QaBP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGR Qa4 QYk QmH Qjx Qbp Qag Qcc Qd3 QkX QeY Qbt QG6 QbC Qca Qaq Qfg QaC QaI Qaj QY QU Qcn Qah QJ Qan Qaf Qab QQ Qbo QG QN QT QbH QcD Qc0 Qao.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Import QahZ QaK QaMx Qej Q1y QbA Qak Qaa QaP Qai Qax QcZ.

Import QaS Qe2 QRW QFA QqV QuN QaTL QPM QaQN Qeq QhK QtZ QSz QhD QmH QCH Qn4 Q6K Q3S Qca QKw QJ Qan QkX QZ Qav QazR QbC Qag.


 
Theorem return_depth_handle_outcome input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations(fun ev a=>a=(ev+n2w 136)%w)start lower ->
forall prep en ev rec,
reached QG.entry_call start preparation prep ->lower<=clock prep ->active_child prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
(exists rv fin,evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
depth_prepare_outcome_cells en(ev+n2w 136)%w.
Proof.
intros D start U P Setters Sites prep en ev rec Site Time Ev Cur Fr Gap Inside Same Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:active_child en ev)by(unfold active_child in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same Exit V Ext)as Auth.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
set(a:=(ev+n2w 136)%w).
assert(Ha:w2n a=w2n ev+136)by(unfold a;rewrite frame_slot_offset by lia;reflexivity).
assert(Away:forall i,List.In i [48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;rewrite Ha,frame_slot_offset in Eq by(cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/ cell=a ->
table_writes_separate b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(initialized_delegation_word input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite frame_slot_offset by lia|rewrite Ha];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app [48;56;80] [64;72;184;192] i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold depth_helper in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
- exact(run_memory_cell body(set_locals ls(dec_clock x))a (path_code _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qbo.checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ At)Enter)r z Body).
- pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in *.
assert(R:reached depth_prepare en dispatch_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:gas_cell x ev 112=panSem.Word msg).
{ apply(original_dispatch_message en x ev msg site args C V);try assumption.
apply(authorization_message_cell en ev msg Me A Cells V Ext (proj1 Fr)).
intros; eapply Delegate;try eassumption;now left. }
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C depth_keeps_active At))as G.
pose proof(opened_record_order_at_dispatch start prep en entry lower ev rec a M (declaration_base _ _ _ D) U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(destruct Exit as(rv & fin & Run & Cut);pose proof(finished_inside _ _ _ _ _ _ _ _ Run R Body);lia).
exact(dispatch_exact_offsets_from_accounts input ctxt s0 k entry ev msg a r z D Global (eq_trans G A) Cells Msg Ext Floor Away
(bitmap_order_frames_cell entry a _ (path_mapped _ _ _ _ Me R) Ord)
(reusable_dispatch_setter_frame input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r (lower+1) a Setters Global Body Good End))Body Good).
Qed.
End QcDr.

Module Qcok.
Import QbzT Qbwn QaBP QcDr QbXs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QIg QY QT Qca Qd6 QahZ Qfg Qav Qay Qcn Qo9 QZ QbL Qaq QpK Qip QaK Qak Qcx QbR Qam3 QK3 QbS QQ QcZ QaS QUl Qu0 Qd3 Q1J QFD Qj8 QqV Qgg Qo6 Qab Qai Qrj QaO QgU QbA QKw QZr Qjz Qa83 QTo QhK QtZ QJ Qag Qsw Qkq Qco QuN QeQ QeC Qarp Qaa QN QG QaF QoS Qax.
Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Local Example prepare_heap_checks:check_marks [] depth_prepare=true /\writes_other_heap depth_prepare=true /\
excludes_site mem_init_mark after_memory_init depth_prepare=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Theorem return_receipt_prepare_keeps_packet input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations(fun ev a=>a=(ev+n2w 136)%w)start lower ->
return_authorizations start lower ->
forall prep en fin ev rec cut v,
reached QG.entry_call start preparation prep ->lower<=clock prep ->active_child prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
scratchStart<=w2n cut ->w2n cut<w2n ev ->fresh_logs_above en ev cut ->guest_arenas en ->scratch_order(w2n cut)(globals en) ->
full_packet en ev rec ->
(forall a,owned_packet_cell en ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a /\w2n a<w2n ev)) ->
evaluate(depth_prepare,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->full_packet fin ev rec /\(forall a,owned_packet_cell fin ev a ->owned_packet_cell en ev a) /\
memory fin(ev+n2w 88)%w=memory en(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep en fin ev rec cut v Site Time Ev Cur Fr Gap Inside Same Low Below Fresh Arena Order Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:active_child en ev)by(unfold active_child in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(return_depth_handle_outcome input ctxt s0 k lower D U P Setters Auth136 prep en ev rec Site Time Ev Cur Fr Gap Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Exit))))as Out136.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(mapped_preserved _ _ _ _ Run Me)as Mf.
assert(Keep:forall a,owned_packet_cell en ev a ->memory fin a=memory en a).
{ intros a O.
assert(Cell:scratchStart<=w2n a /\w2n a<w2n ev+192 /\depth_prepare_outcome_cells en a).
{ destruct(Where a O)as[->|[->|(Hi & Lo)]].
- rewrite frame_slot_offset by lia;split;[lia|split;[lia|]].
apply(empty_local_log_outcomes input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Exit)))) ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order);[rewrite frame_slot_offset by lia;lia|right;reflexivity].
- rewrite frame_slot_offset by lia;split;[lia|split;[lia|exact Out136]].
- split;[lia|split;[lia|]].
exact(empty_local_log_outcomes input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Exit)))) ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order a Hi(or_introl Lo)). }
destruct Cell as(Sc & Bl & Calls).
exact(depth_prepare_outcome_keeps_log_cell en fin ev msg v a Me A V Cells Ext Sc Bl Calls Run). }
assert(O88:owned_packet_cell en ev(ev+n2w 88)%w)
by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & P136 & _);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[intros a O;exact(owned_cell_transfer en fin ev rec a Pk Keep O)|exact(Keep _ O88)]].
apply(full_packet_frame en fin ev rec Pk(mapped_addrs en fin Me Mf));[|exact Keep].
intros low L;destruct prepare_heap_checks as(Marks & Pure & No).
exact(resuming_marked_heap_floor depth_prepare en fin low _ C Marks Pure No L Run I).
Qed.

 
Theorem return_receipt_preparation_keeps_packet input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations(fun ev a=>a=(ev+n2w 136)%w)start lower ->
return_authorizations start lower ->
forall prep s ev rec cut,
reached QG.entry_call start preparation prep ->lower<=clock prep ->active_child prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
scratchStart<=w2n cut ->w2n cut<w2n ev ->
(forall en,reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
fresh_logs_above en ev cut /\guest_arenas en /\scratch_order(w2n cut)(globals en)) ->
full_packet prep ev rec ->
(forall a,owned_packet_cell prep ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a /\w2n a<w2n ev)) ->
evaluate(preparation,prep)=(None,s) ->lower<=clock s ->full_packet s ev rec /\(forall a,owned_packet_cell s ev a ->owned_packet_cell prep ev a) /\
memory s(ev+n2w 88)%w=memory prep(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep s ev rec cut Site Time Ev Cur Fr Gap Low Below Hyp Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
pose proof(mapped_preserved _ _ _ _ Run Mp)as Ms.
destruct(QaO.source_work_total statement_steps preparation prep)as(cost & Work).
destruct(normal_preparation_mapped_trace prep s cost(proj1 Mp)Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & Dom & Visit)].
- destruct(packet_mg_transfer prep s ev rec Same Mp Ms Pk)as(A & B);split;[exact A|split;[exact B|exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Same))]].
- assert(Men:mapped en)by(split;[exact Ce|rewrite Dom;exact(proj2 Mp)]).
destruct(packet_mg_transfer prep en ev rec In Mp Men Pk)as(Pen & Oen).
destruct(Hyp en Visit In)as(Fresh & Arena & Order).
destruct(return_receipt_prepare_keeps_packet input ctxt s0 k lower D U P Setters Auth136 Rows prep en z ev rec cut value
Site Time Ev Cur Fr Gap Visit In Low Below Fresh Arena Order Pen(fun a A=>Where a(Oen a A))Call ltac:(pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Call);lia))as(Pz & Oz & Kz).
pose proof(mapped_preserved _ _ _ _ Call Men)as Mz.
destruct(packet_mg_transfer z s ev rec Out Mz Ms Pz)as(Ps & Os).
split;[exact Ps|split;[intros a A;exact(Oen a(Oz a(Os a A)))|]].
rewrite(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Out:memory s=memory z)),Kz;exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst In:memory en=memory prep)).
Qed.

 
Theorem return_receipt_launch_tail_packet input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations(fun ev a=>a=(ev+n2w 136)%w)start lower ->
return_authorizations start lower ->depth_operand_fields start lower ->
lower+1<=clock x ->reached QG.entry_call start process_launch_tail x ->
exists ev rec l,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\full_packet x ev rec /\
(forall a,owned_packet_cell x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n rec+104<=w2n a /\w2n a<w2n ev)) /\
bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l.
Proof.
intros D start U P Setters Auth136 Rows OpF Low At.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(timed_snapshot start x C At)as(s & z & Clock & Site & Store & Same & w & Snapshot).
destruct(timed_preparation_origin start s C Site)
as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & (msg & Msg & Op) & InData & OutData & Path & Prep).
destruct(timed_root_message start opening msg C Open Op)as(proc & Time & Process & Ptr & _).
pose proof(process_message_extent start proc msg(lower+1)Map
(paired_earlier_constructors start(lower+1)Map Base U P)ltac:(lia)Process Ptr)as Extent.
pose proof(paired_message_arenas start opening root_open(lower+1)Map Base U P eq_refl Open ltac:(lia))as Arenas.
assert(A:guest_arenas frame)by(unfold guest_arenas,arena_pointers in *;
rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(installed_frame_words input ctxt s0 k QG.entry_call
(function_body guestFn_frame_open)frame (strlit "ev")D Enter ltac:(cbn;auto))as(parent & Parent).
pose proof(installed_frame_words input ctxt s0 k QG.entry_call
(function_body guestFn_frame_open)frame (strlit "cur_cont")D Enter ltac:(cbn;auto))as Prev.
pose proof(installed_frame_words input ctxt s0 k QG.entry_call
(function_body guestFn_frame_open)frame (strlit "evm_empty")D Enter ltac:(cbn;auto))as EmptyFrame.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(heap_message_record_layout frame done_ parent(n2w 0)msg ret Mf A Extent Parent Prev Kind Msg Run)
as(ev & rec & Returned & Active & Current & Gap & Cells & Value & Floor & Away).
assert(FA:frame_arena frame).
{ destruct A as(h & fp & sp & (_ & Fp & Sp) & _ & _ & Lo & Order & Hi & _).
exists fp,sp;auto 8. }
destruct(open_returns_record frame done_ ret(proj1 Mf)FA Run)as(allocated & Exact & Layout).
rewrite Returned in Exact;injection Exact as <-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply frame_address;lia).
assert(Above:scratchStart<=w2n a)by lia.
assert(Below:w2n a<w2n ev)by lia.
pose proof(open_preserves_arenas frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(frame_open_record_order frame done_ ret(proj1 Mf)Run)as(_ & cursor & Key & Order).
rewrite Current in Key;injection Key as <-.
assert(OpenedOrder:scratch_order(w2n a)(globals done_)).
{ destruct Order as(fp & sp & Fp & Sp & Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(frame_open_places_fresh_log_buffer frame done_ parent(n2w 0)msg ret Mf Parent Prev Kind Msg Run)
as(other & linked & Other & _ & Linked & _ & _ & Logs & AddressOrder).
rewrite Returned in Other;injection Other as <-;rewrite Current in Linked;injection Linked as <-.
assert(StartLogs:fresh_logs_above done_ ev a).
{ apply(fresh_logs_separate_cell done_ ev a Logs);intros l data L Data;
pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:fresh_logs_above u ev a).
{ apply(fresh_log_fields_memory_frame done_ u ev a Layout StartLogs);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
pose proof(mapped_preserved _ _ _ _ Run Mf)as Md.
assert(EmptyDone:empty_word done_).
{ pose proof(installed_frame_words input ctxt s0 k QG.entry_call _ u(strlit "evm_empty")D Path ltac:(cbn;auto))as(e & Ee).
exists e;rewrite <-(f_equal snd OutData:globals u=globals done_);exact Ee. }
destruct(installed_full_packet input ctxt s0 k frame done_ (n2w 0) msg ret D Enter Kind Msg Run DoneArena EmptyDone)
as(child & rec' & Ret' & Cur' & _ & Full).
rewrite Returned in Ret';injection Ret' as <-;rewrite Current in Cur';injection Cur' as <-.
pose proof(Full ltac:(destruct Layout as(_ & Roof & _);lia))as Pd.
destruct(frame_open_where input ctxt s0 k frame done_ (n2w 0) msg ret D Enter Kind Msg Run DoneArena EmptyDone)
as(child & rec' & Ret' & Cur' & Where).
rewrite Returned in Ret';injection Ret' as <-;rewrite Current in Cur';injection Cur' as <-.
destruct(frame_open_placement frame done_ parent(n2w 0)msg ret Mf EmptyFrame Parent Prev Kind Msg Run)
as(child & rec' & l & Ret' & Cur' & L88 & Pl).
rewrite Returned in Ret';injection Ret' as <-;rewrite Current in Cur';injection Cur' as <-.
destruct(packet_mg_transfer done_ u ev rec OutData Md Mu Pd)as(Pu & Ou).
assert(Gu:globals u=globals done_)by exact(f_equal snd OutData).
assert(SiteU:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(ActU:active_child u ev)by(unfold active_child;rewrite Gu;exact Active).
assert(CurU:FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gu;exact Current).
assert(Hyp:forall en,reached preparation u depth_prepare en ->memory_globals en=memory_globals u ->
fresh_logs_above en ev a /\guest_arenas en /\scratch_order(w2n a)(globals en)).
{ intros en Depth In.
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
split;[|split;[unfold guest_arenas,arena_pointers in *;rewrite G;exact DoneArena|rewrite G;exact OpenedOrder]].
apply(fresh_log_fields_memory_frame u en ev a Layout FromOpen);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(WhereU:forall c,owned_packet_cell u ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n a<w2n c /\w2n c<w2n ev)).
{ intros c O;destruct(Where c(Ou c O))as[E|[E|(Lo & Hi)]];[left;exact E|right;left;exact E|right;right;lia]. }
destruct(return_receipt_preparation_keeps_packet input ctxt s0 k lower D U P Setters Auth136 Rows u s ev rec a SiteU ltac:(lia) ActU CurU Layout Gap
Above Below Hyp Pu WhereU Prep ltac:(lia))as(Ps & Os & K88s).
assert(Ops:forall j,(j=8 \/j=232) ->memory s(ev+n2w j)%w=memory u(ev+n2w j)%w).
{ intros j J.
assert(Af:operand_stack_field ev(ev+n2w j)%w)by(exists j;split;[destruct J as[-> | ->];cbn;tauto|reflexivity]).
destruct(source_work_total statement_steps preparation u)as(jj & W).
destruct(normal_preparation_mapped_trace u s jj(proj1 Mu) Prep W)
as[(Eq & _)|(en & fin & v & cost & C' & SameE & Body & Grade & End & _ & _ & Inside)].
- now rewrite(f_equal fst Eq:memory s=memory u).
- assert(Cut:lower<=clock fin)by(pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Prep Body);lia).
rewrite(f_equal fst End:memory s=memory fin),(OpF u en fin ev rec v SiteU ActU CurU Layout Gap Inside SameE Body Cut _ Af).
now rewrite(f_equal fst SameE:memory en=memory u). }
pose proof(path_mapped _ _ _ _ Map At)as Mx.
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
assert(Mz:mapped z).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dz & _ & _ & _ & _ & _ & Cz & _).
split;[rewrite <-Cz;exact(proj1 Mx)|rewrite <-Dz;exact(proj2 Mx)]. }
assert(Sz:memory_globals z=memory_globals s)by exact Same.
destruct(packet_mg_transfer s z ev rec Sz Ms Mz Ps)as(Pz & Oz).
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.QoS.preparation_keeps_key_when_returning u s (strlit "cur_cont")(proj1 Mu)
(proj2 active_writer_table)(proj2 ProofBatch0066.QoS.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.QoS.preparation_keeps_key_when_returning u s (strlit "ev")(proj1 Mu)
(proj1 active_writer_table)(proj1 ProofBatch0066.QoS.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Active. }
assert(WhereZ:forall c,owned_packet_cell z ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n rec+104<=w2n c /\w2n c<w2n ev))
by(intros c O;exact(Where c(Ou c(Os c(Oz c O))))).
destruct(snapshot_packet z x ev rec w Mz Mx Curz Snapshot Store Layout Gap Pz WhereZ)as(Px & Ox & Kx).
destruct(snapshot_store_effect z x rec w Curz Snapshot Store)as(Gx & _).
assert(Mzs:memory z=memory s)by exact(f_equal fst Same).
assert(Mud:memory u=memory done_)by exact(f_equal fst OutData).
assert(F8:forall j,(j=8 \/j=232) ->memory x(ev+n2w j)%w=memory done_(ev+n2w j)%w).
{ intros j J;rewrite(Kx j ltac:(destruct J as[-> | ->];auto)),Mzs,(Ops j J),Mud;reflexivity. }
assert(F88:memory x(ev+n2w 88)%w=memory done_(ev+n2w 88)%w)
by(rewrite(Kx 88 ltac:(auto)),Mzs,K88s,Mud;reflexivity).
exists ev,rec,l;rewrite Gx.
split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|split;[exact Px|split]]]]]].
- intros c O;exact(WhereZ c(Ox c O)).
- split.
+ intros base cap B8 B232;apply Pl;unfold gas_cell in *;[rewrite <-(F8 8(or_introl eq_refl));exact B8|rewrite <-(F8 232(or_intror eq_refl));exact B232].
+ unfold gas_cell in *;rewrite F88;exact L88.
Qed.
End Qcok.

Module QcX5.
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
Import QzT QaKH QcQs QY QT Qah QaW Qee QfH Qfd Qcn Qo9 QZ QbL Qaq Qip QaK QbS Qa4 QQ Qo6 Qab Qpm Qev QTo QSU QJ Qac Qag Qaa QN QG Q97 QsT QsO Qjy Qad.
Import QaY QK3.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import Parameters.

Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.


Theorem timed_starter_packet input ctxt s0 k s t ev rec ret cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(function_body guestFn_frame_start)s ->
empty_word s ->active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->full_packet s ev rec ->
(forall a,owned_packet_cell s ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall en,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
forall r z,evaluate(prologue,en)=(r,z) ->finish_or_error r ->clock t<=clock z ->
forall a,owned_packet_cell s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->transfer_call_frame en a) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
fresh_logs_above s ev cut ->scratchStart<=w2n cut ->starter_log t ev /\
full_packet t ev rec /\(forall a,owned_packet_cell t ev a ->owned_packet_cell s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w /\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w /\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run Fresh High.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(frame_start_bound_result _ _ _ (proj1 Ms) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:memory_globals en=memory_globals s)by(unfold memory_globals;rewrite Mem,Glo;reflexivity).
destruct(q_transfer s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen & Oen & _ & _ & _).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\finish_or_error rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\
forall a,handler_outside ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_frame_keys st u ev rec err rv [strlit "heap_ptr"] heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+ rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+ intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Hb & Kb).
pose proof(reached_return_time _ _ _ _ Site)as Zt;rewrite Run,B in Zt;cbn[snd]in Zt.
specialize(Move en Site Entry rr z B Flow Zt).
destruct(startup_tail_writes _ _ _ _ Rb Tail)as(G & W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,handler_outside ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(mapped_preserved _ _ _ _ B Men)as Mz.
pose proof(mapped_preserved _ _ _ _ Run Ms)as Mt.
destruct(prologue_keeps_packet input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold active_child;rewrite Glo;exact Ev) Fr Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))
(fun a A=>Move a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R])) B Flow)as(Pz & Oz & K8 & K232 & K88).
assert(Hpz:exists hp,heap_ptr_at z hp)
by(destruct Pz as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp & H & _);exists hp;exact H).
destruct Hpz as(hp & Hpz).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->handler_outside ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia
|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,owned_packet_cell z ev a ->memory t a=memory z a)
by(intros a A;exact(Kt a(cell_handler_outside z ev rec hp a(full_pair z ev rec Pz)Fr Hpz Rlow A))).
split.
2:{
split;[|split;[|split;[|split]]].
- apply(full_packet_frame z t ev rec Pz(mapped_addrs z t Mz Mt));[|exact Keep].
intros low(h & H & L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(owned_cell_transfer z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
}
assert(Fen:fresh_logs_above en ev cut).
{ unfold fresh_logs_above,gas_cell;rewrite Mem;exact Fresh. }
destruct(prologue_starter input ctxt s0 k en z rr ev rec cut D M Ren
ltac:(unfold active_child;rewrite Glo;exact Ev) Fr Pen
(fun a A=>Move a (or_introl(Oen a A))) Fen High B Flow)
as(l & data & Lo & Buf & Header & Slot & Data & Size).
exists l,data;split;[exact Lo|split;[exact Buf|split;[exact Header|]]].
assert(HeaderKeep:forall i,List.In i [0;16] ->gas_cell t l i=gas_cell z l i).
{ intros i I;apply Keep;right;exists l;split;[exact Slot|exists i;split;[cbn in I|-*;tauto|reflexivity]]. }
rewrite !HeaderKeep by(cbn;auto);split;[|auto].
unfold gas_cell;rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl))));exact Slot.
Qed.
End QcX5.

Module Qdwh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QIg QY QT Qca Qd6 QahZ Qfg Qav Qay Qcn Qo9 QZ QbL Qaq QpK Qip QaK Qak Qcx QbR Qam3 QK3 QbS QQ QcZ QaS QUl Qu0 Qd3 Q1J QFD Qj8 QqV Qgg Qo6 Qab Qai Qrj QaO QgU QbA QKw QZr Qjz Qa83 QTo QhK QJ Qag Qsw Qkq Qco QuN QeQ QeC Qarp Qaa QN QG QaF QoS Qax.
Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Local Example prepare_heap_checks:check_marks [] depth_prepare=true /\writes_other_heap depth_prepare=true /\
excludes_site mem_init_mark after_memory_init depth_prepare=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 



 



 
End Qdwh.

Module QaIc.
Import QaTf Qa03 Qba1 QAR QcX4 Qcok QaBP.
Import Q4P Qrw.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QtZ QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import panLang.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QtZ QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qcn Qah Qaq QG QJ Qan Qaf QN QT Qaa Qg9 Qdb QaG Qa4 Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc QZ.
Import QHz QHT QMm QMa Qpm QxC QoS QpK QkC.

Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import QaBm.
Import QFX.
Local Opaque evaluate guest_table guestAst.
Theorem root_transfer_high_timed_exited input ctxt s0 k cut x en r fin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
setter_tables_from start(cut+1) ->exited_authorizations start cut ->
timed_transfer_sites start cut ->
cut<=clock x ->reached QG.entry_call start process_launch_tail x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->state_frame en=state_frame x ->
evaluate(prologue,en)=(r,fin) ->finish_or_error r ->cut<=clock fin ->
forall cell,w2n rec<=w2n cell ->transfer_call_frame en cell.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct(prepared_message_root_exited input ctxt s0 k x cut D U P Setters Auth Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=guest_table)by exact(path_code _ _ C0 _ _ Site).
destruct(timed_prepared_scratch_cap start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
destruct(gas_cell en ev 112)as[msg]eqn:Ptr.
intros cell Later.
destruct(classic(quiet_transfer en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(prologue_domains en fin ev msg r Even Ptr Run NoErr)as(D1 & D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _ (quiet_excludes_move_ether en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->scratch_order(w2n w)(globals en) ->transfer_call_frame en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia.
Qed.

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
Import SourceSemantics.
Import Parameters.
Import Q19 QcaB QaKH QY QT Qah Qcn Qo9 QZ QbL Qaq Qip QaK Qak Qlb QbS QQ QaS Qo6 Qab Qai QZr Qpm Qev Qaf QhK QtZ Qwb QJ Qac Qag QmR Qco QuN QN QG QoS Qao Qau.
Import Qaa QcX5 Qdwh QEA QAJ Qa4 Qjz QkC QjI.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QFX.
Local Opaque evaluate guest_table guestAst.
Theorem timed_call_starter_timed_exited input ctxt s0 k x y ev rec cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start process_launch_tail x ->
evaluate(Qco.start_call,x)=(None,y) ->
empty_word x ->active_child x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->full_packet x ev rec ->
(forall a,owned_packet_cell x ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,owned_packet_cell x ev a ->w2n rec<=w2n a) ->
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
setter_tables_from start(cut+1) ->exited_authorizations start cut ->
timed_transfer_sites start cut ->
cut<=clock y ->
fresh_logs_above x ev (rec+n2w 103)%w ->starter_log y ev /\
full_packet y ev rec /\(forall a,owned_packet_cell y ev a ->owned_packet_cell x ev a) /\
memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w /\memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w /\
memory y(ev+n2w 88)%w=memory x(ev+n2w 88)%w.
Proof.
intros D start M At Call Empty Act Cur Fr Gap Rlow Pk Scr Out Bound U P Se Auth Sites Time Fresh.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(mapped_preserved _ _ _ _ Call Mx)as My.
pose proof(evaluate_clock _ _ _ _ Call)as Le.
pose proof(normal_call_has_clock _ _ _ _ _ Call)as Tick.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & [= <-] & L & Body & _ & ->).
destruct(Qlb.fs_lookup)as(ps & Fn).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](function_body guestFn_frame_start)ls sh).
{ exists [];split;[reflexivity|split;[exact L|exact Tick]]. }
assert(Act2:reached QG.entry_call start (function_body guestFn_frame_start) entry).
{ refine(reached_child _ _ Qco.start_call x _ _ _ (called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
pose proof(path_mapped _ _ _ _ M Act2)as Men.
assert(MG:memory_globals entry=memory_globals x)by reflexivity.
destruct(packet_mg_transfer x entry ev rec MG Mx Men Pk)as(Pen & Oen).
assert(High:scratchStart<=w2n(rec+n2w 103)%w).
{ rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
assert(Move:forall en,reached(function_body guestFn_frame_start)entry prologue en ->state_frame en=state_frame entry ->
forall r z,evaluate(prologue,en)=(r,z) ->finish_or_error r ->clock last<=clock z ->
forall a,owned_packet_cell entry ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->transfer_call_frame en a).
{ intros en Here Frame r z Run Good Z a A.
change(cut<=clock last)in Time.
refine(root_transfer_high_timed_exited input ctxt s0 k cut x en r z ev rec D U P Se Auth
Sites (N.le_trans _ _ _ Time Le) At Act Cur
(reached_trans _ _ _ _ _ _ Act2 Here) Frame Run Good (N.le_trans _ _ _ Time Z) a _).
destruct A as[Own|[-> | ->]];[exact(Bound a(Oen a Own))| |];
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(timed_starter_packet input ctxt s0 k entry last ev rec ret (rec+n2w 103)%w D M Act2 Empty Act Cur Fr Gap Rlow Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A)) Move Body Fresh High)
as(Log & Pl & Ol & K8 & K232 & K88).
split;[exact Log|].
pose proof(mapped_preserved _ _ _ _ Body Men)as Ml.
destruct(packet_mg_transfer last(set_locals(locals x)last)ev rec eq_refl Ml My Pl)as(Py & Oy).
split;[exact Py|split;[intros a A;exact(Oen a(Ol a(Oy a A)))|split;[exact K8|split;[exact K232|exact K88]]]].
Qed.
Theorem timed_driver_packet_fields_timed_exited input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->completed_authorizations start lower ->
timed_transfer_sites start (lower+1) ->
reached QG.entry_call start driver head ->lower+1<=clock head ->
beacon_packet_fields head.
Proof.
intros D start U P Setters Rows Sites At Time ev rec Ev Cur.
pose proof(proj1(completed_authorizations_up start lower (lower+1) ltac:(lia) Rows))as Auth.
pose proof(return_receipt_packet_authorizations input ctxt s0 k lower D U P (proj2 Rows))as Auth136.
pose proof(return_prepared_authorization_fields input ctxt s0 k lower D U P (proj2 Rows))as Fields.
pose proof(return_guarded_depth_operands input ctxt s0 k lower D U P Setters
(return_preparation_field_authorizations input ctxt s0 k lower _(fun ev a H=>or_introl H)D Fields))as OpF.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain _ _ _ D)]).
destruct(timed_driver_startup_cutoff _ _ C At)as(x & y & Cl & Cy & Xt & Call & End).
assert(Cx:=path_code _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold active_child in Ev;rewrite Eq in Ev,Cur.
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(Qco.start_call,x) Cx eq_refl _ _ Call)in Ev.
rewrite(run_keeps_key _ _ (proj2 active_writer_table)(Qco.start_call,x) Cx eq_refl _ _ Call)in Cur.
destruct(return_receipt_launch_tail_packet input ctxt s0 k x lower D U P Setters Auth136 (proj2 Rows) OpF ltac:(lia) Xt)
as(ev' & rec' & l & Evx & Curx & Fr & Rlow & Gap & Px & Where & Pl & L88).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Evx in Ev;injection Ev as ->.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Curx in Cur;injection Cur as ->.
pose proof(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D Xt ltac:(cbn;auto))as Empty.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Scr:forall a,owned_packet_cell x ev a ->scratchStart<=w2n a)
by(intros a A;destruct(Where a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(Out:forall a,owned_packet_cell x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a)
by(intros a A;destruct(Where a A)as[E|[E|(_ & Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct(prepared_ordered_logs_exited input ctxt s0 k x (lower+1) D U P (setter_tables_next _ _ Setters) Auth ltac:(lia) Xt)
as(e & r & E & R & _ & _ & _ & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(Bound:forall a,owned_packet_cell x ev a ->w2n rec<=w2n a)
by(intros a A;destruct(Where a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
pose proof(mapped_preserved _ _ _ _ Call Mx)as My.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(timed_call_starter_timed_exited input ctxt s0 k x y ev rec (lower+1) D M Xt Call Empty Evx Curx Fr Gap Rlow Px Scr Out Bound
U P (setter_tables_next _ _ Setters) Auth Sites ltac:(lia) Fresh)
as((q & data & Above & _ & _ & Handle & Ptr & Cap) & Py & Oy & K8 & K232 & K88).
destruct(packet_mg_transfer y head ev rec End My Mh Py)as(Ph & Oh).
pose proof(f_equal fst End:memory head=memory y)as Mhy.
assert(Slot:gas_cell head ev 88=panSem.Word l)by(unfold gas_cell in *;rewrite Mhy,K88;exact L88).
exists l;refine(conj Ph(conj _(conj Slot(conj (fun a A=>Scr a(Oy a(Oh a A))) _)))).
- intros base cap B8 B232;apply Pl;unfold gas_cell in *;[rewrite <-K8,<-Mhy;exact B8|rewrite <-K232,<-Mhy;exact B232].
- unfold gas_cell in *;rewrite Mhy in Slot |- *.
rewrite Handle in Slot;injection Slot as <-.
split;[exact Cap|intros d Read;rewrite Ptr in Read;injection Read as <-;exact Above].
Qed.
End QaIc.

Module Qdwi.
Import QaBP.
Import QY.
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
Import QG Qmz Qwb Qai Qah Qcn Qco QdL QJ Qaf QT QN Qak QbS Qav QQ Qaq QeX QaS QaK Qaa Qac QbM Qbf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QnN Qpk QeS QbB Qb4 QE6.
Import Qqi QGS QqV Qnx Qcu Qdy Qax Qwy Qj8 Qd6 QeE Qu0 QgC QEs QgH QgN QdN Qao QZ Qaj QQ QbL QbA QKw Qab Qbm QaC QaI.

Import QRW QhK QtZ Qct Qajf QgK Qabu QGm QdQ QcZ Qan QkX Qb33 Qfb ProtectedGlobal QaW QaZ QaF QaO Qd3.
Theorem return_guarded_launch_buffer input ctxt s0 k lower x ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_buffer_authorizations start lower ->
reached QG.entry_call start process_launch_tail x ->active_child x ev ->lower<=clock x ->
placed_frame_buffer x ev.
Proof.
intros D start U P Setters Auth Xt Ex Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(timed_snapshot start x (proj1 M) Xt)as(post & z & T & Ready & Store & Eq & w & Snap).
destruct(timed_preparation_origin start post (proj1 M) Ready)as(open & s & op & fin & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(initialized_preparation_buffer input ctxt s0 k lower s D U P Site ltac:(lia))
as(child & rec & Fr & Lo & Gap & (Ev & R & Empty & Stack) & Buf).
pose proof(normal_preparation_keys s post(path_code _ _ (proj1 M) _ _ Site)Run)as Keys.
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
unfold active_child in Ex,Ev;rewrite KeysX,Ev in Ex by auto;injection Ex as <-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval z _ rec 24 Cz) (Snap:eval z (Var Local(strlit "snapshot"))=_) Store)as(_ & _ & Keep).
assert(Bpost:placed_frame_buffer post child).
{ destruct(source_work_total statement_steps preparation s)as(j & W).
destruct(normal_preparation_mapped_trace s post j(path_code _ _ (proj1 M) _ _ Site) Run W)
as[(Same & _)|(en & last & v & cost & C & Same & Body & Grade & End & _ & _ & Inside)].
- exact(buffer_data_transfer s post child Same Buf).
- apply(buffer_data_transfer last post child End).
apply(buffer_fields_transfer en last child).
+ exact(full_globals_sound _ _ (@checked_keys_sound _ _) _ depth_keeps_frame_floor en last _ (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Site Inside)) Body).
+ intros i I;apply(return_guarded_depth_fields input ctxt s0 k lower buffer_header_field (fun ev a H=>or_intror H)
D U P Setters Auth s en last child rec v Site Ev R Fr Gap Inside Same Body).
* pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Run Body);lia.
* exists i;split;[destruct I as[->|[->| ->]];cbn;auto|reflexivity].
+ exact(buffer_data_transfer s en child Same Buf). }
apply(buffer_fields_transfer z x child);[now rewrite G| |exact(buffer_data_transfer post z child Eq Bpost)].
intros i I;apply Keep;intro Bad;apply(f_equal w2n)in Bad;destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi.
unfold buffer_offset in I;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qdwi.

Module Qaej.
Import QaTf Qa03 Qba1 QaBP Qdwi.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.

Import QOf QY QT Qah Qca Qd6 Qdb QeX Qfg QfH Qqi Qcn Qo9 QZ QsG QpK QaK Qct Qak QxC QMa Qmz QCk QMm QbS Qa4 QQ QcZ QaS Qyc Qd3 QqV Qab Qai QaO QbA Qjx QGZ Qjz Qpm Qev QHz QjI QLe QfC QqP Qaf QhK QtZ Qwb QJ Qac QmR Qco QuN QeS Qaa QN QG QaF QgK Qrw QHT QsT Qjy QoS QLN Qao Qau QoU.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import QFX.
Local Opaque evaluate guest_table guestAst.
Theorem payment_root_at_timed_exited input ctxt initial k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
setter_tables_from start(lower+1) ->exited_authorizations start lower ->
timed_transfer_sites start lower ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
forall s,lower<=clock s+1 ->reached QG.entry_call start driver_body s ->root_structure s.
Proof.
intros D start Setters Auth Sites U P.
apply(timed_launch_with_returning_prologue input ctxt initial k lower D).
- intros x Time At;exact(prepared_message_root_exited input ctxt initial k x lower D U P Setters Auth Time At).
- intros x en fin r ev rec Cut Origin Site Frame Root Record Floor Gap Run End Time.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
assert(Re:singleton_root en ev rec)by(change(singleton_root(state_frame en)ev rec);rewrite Frame;exact Root).
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply frame_address;destruct Record as(_ & Room & _);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia. }
destruct(gas_cell en ev 112)as[msg]eqn:Ptr;destruct(classic(quiet_transfer en msg))as[Quiet|Busy].
+ destruct(prologue_active_globals en fin r (path_code _ _ C0 _ _ Site) Run)as[Ev Cur].
destruct Re as(E & C & T);split;[exact(eq_trans Ev E)|split;[exact(eq_trans Cur C)|]].
unfold gas_cell;rewrite(initialized_quiet_prologue_cell input ctxt initial k en ev msg (rec+n2w 16)%w r fin
D Site E Record ltac:(lia) ltac:(left;lia) Ptr Quiet Run End);exact T.
+ destruct(prepared_fresh_log_outcomes_exited input ctxt initial k x lower D U P Setters Auth Cut Origin)as(e & cursor & E & R & Fresh).
rewrite(proj1 Root)in E;injection E as <-;rewrite(proj1(proj2 Root))in R;injection R as <-.
assert(FreshEn:fresh_logs_above en ev(rec+n2w 16)%w).
{ apply(fresh_log_fields_memory_frame x en ev _ Record Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
refine(prologue_return_from_move input ctxt initial k lower x en r fin ev rec D U P FreshEn Cut Origin Site Frame Root Record Floor Gap Run End Time _ (modexp_division_frame (rec+n2w 16)%w ltac:(lia))).
exact(Sites x en r fin ev rec msg Cut Origin Site Frame Root Record Floor Gap Run End Time Ptr Busy).
Qed.
Theorem payment_prologue_fields_timed_exited input ctxt s0 k cut x en r fin ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
setter_tables_from start(cut+1) ->exited_authorizations start cut ->
timed_transfer_sites start cut ->
cut<=clock x ->reached QG.entry_call start process_launch_tail x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->state_frame en=state_frame x ->
evaluate(prologue,en)=(r,fin) ->finish_or_error r ->cut<=clock fin ->
precompile_observed_cell_bf ev a ->w2n ev<=w2n a ->
memory fin a=memory en a.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin Obs High.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct(prepared_message_root_exited input ctxt s0 k x cut D U P Setters Auth Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Above:scratchStart<=w2n a)by lia.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=guest_table)by exact(path_code _ _ C0 _ _ Site).
destruct(gas_cell en ev 112)as[msg]eqn:Ptr;destruct(classic(quiet_transfer en msg))as[Quiet|Busy].
- exact(initialized_quiet_prologue_observed_bf input ctxt s0 k en ev msg a r fin D Site Even Fr Above Obs Ptr Quiet Run Flow).
- destruct(prepared_fresh_log_outcomes_exited input ctxt s0 k x cut D U P Setters Auth Time At)as(e & cursor & E & R & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply frame_address;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:fresh_logs_above en ev(rec+n2w 16)%w).
{ apply(fresh_log_fields_memory_frame x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(timed_prepared_scratch_cap start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
assert(Scopes:forall w,scratchStart<=w2n w ->scratch_order(w2n w)(globals en) ->transfer_call_frame en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
refine(startup_prologue_record_word input ctxt s0 k en fin r ev(rec+n2w 16)%w a cut D Site Even Fr FreshEn ltac:(lia)ltac:(lia)High Run Flow TimeFin _ _).
+ intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:scratch_order(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
+ intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=guest_table)by exact(path_code _ _ Ce _ _ AtY).
assert(Target:b=precompile_dispatch)by(rewrite(Qdb.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(initialized_dispatch_keeps_observed_cell_bf input ctxt s0 k site y args ls rt ev a o z D
(Qaa.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(modexp_division_frame a Above)Eval Good).
Qed.
Theorem payment_root_placement_timed_exited input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
depth_operand_fields start lower ->setter_tables_from start(lower+1+1) ->exited_authorizations start (lower+1) ->
timed_transfer_sites start (lower+1) ->
forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->root_operand_placement head.
Proof.
intros D start U P Depth Setters Auth Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
apply(root_placement_from_fields1 input ctxt s0 k lower D U P).
- intros s t ev Site E Time Run a A;destruct(source_work_total statement_steps preparation s)as(j & W).
destruct(normal_preparation_mapped_trace s t j(path_code _ _ (proj1 M) _ _ Site) Run W)
as[(Eq & _)|(en & fin & v & cost & C & Same & Body & Grade & End & _ & _ & Inside)].
+ now rewrite(f_equal fst Eq:memory t=memory s).
+ destruct(preparation_record_layout input ctxt s0 k lower s D U P Site ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(child & rec & Ev & Fr & Cur & Lo & Gap).
unfold active_child in E,Ev;rewrite Ev in E;injection E as <-.
assert(Cut:lower<=clock fin)by(pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Run Body);lia).
rewrite(f_equal fst End:memory t=memory fin),(Depth s en fin child rec v Site Ev Cur Fr Gap Inside Same Body Cut a A).
now rewrite(f_equal fst Same:memory en=memory s).
- intros x y ev At E Time Call a A;pose proof(evaluate_clock _ _ _ _ Call)as Tick.
destruct(initialized_launch_record input ctxt s0 k lower x ev D U P At ltac:(lia) E)as(rec & Fr & Cur & Lo & Gap).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D At ltac:(cbn;auto))as Empty.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Mx);apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(operand_stack_field_offset ev rec a Fr Gap A))as Outside.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(normal_call_has_clock _ _ _ _ _ Call)).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct(classic(quiet_system_message x ev))as[Q|B].
+ exact(proj2(quiet_start_table_words en last ev rec ret Mx Empty E Cur Fr Gap Q Body) a Outside).
+ assert(Entry:reached process_launch_tail x (function_body guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with (rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
assert(Keep:forall pen z rr,reached(function_body guestFn_frame_start)en prologue pen ->
state_frame pen=state_frame en ->evaluate(prologue,pen)=(rr,z) ->finish_or_error rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Body Do)as T.
destruct A as(i & Ii & ->).
assert(Hi:w2n ev<=w2n(ev+n2w i)%w)by(assert(Ib:i<=232)by(cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by(pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia).
refine(payment_prologue_fields_timed_exited input ctxt s0 k(lower+1)x pen rr z ev rec _ D U P Setters Auth Sites ltac:(lia)At E Cur
(Qaa.reached_trans _ _ _ _ _ _ At(Qaa.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
left;right;exists i;split;[cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];tauto|reflexivity]. }
exact(proj2(startup_protected_cell en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
Theorem payment_root_buffer_timed_exited input ctxt s0 k lower head ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_buffer_authorizations start lower ->exited_authorizations start (lower+1) ->
timed_transfer_sites start (lower+1) ->
reached QG.entry_call start driver head ->lower+1<=clock head ->active_child head ev ->
placed_frame_buffer head ev.
Proof.
intros D start U P Setters Auth Rows Sites At Time Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(timed_driver_startup_cutoff _ _ (proj1 M) At)as(x & y & Cl & Cy & Xt & Call & End).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
assert(E:active_child x ev).
{ unfold active_child in *;rewrite(f_equal snd End:globals head=globals y)in Active.
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(Qco.start_call,x)(proj1 Mx) eq_refl _ _ Call)in Active;exact Active. }
pose proof(return_guarded_launch_buffer input ctxt s0 k lower x ev D U P Setters Auth Xt E ltac:(lia))as Buf.
destruct(initialized_launch_record input ctxt s0 k lower x ev D U P Xt ltac:(lia) E)as(rec & Fr & Cur & Lo & Gap).
pose proof(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D Xt ltac:(cbn;auto))as Empty.
apply(buffer_data_transfer y head ev End).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(normal_call_has_clock _ _ _ _ _ Call)).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *;change(placed_frame_buffer last ev).
destruct(classic(quiet_system_message x ev))as[Q|B].
- exact(quiet_start_buffer en last ev rec ret Mx Empty E Cur Fr Gap Q Body Buf).
- assert(Entry:reached process_launch_tail x (function_body guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with (rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
apply(buffer_fields_transfer en last ev);[exact(unchanged_frame_pointer (function_body guestFn_frame_start) en last _ (proj1 Mx) ltac:(vm_compute;reflexivity) Body)| |exact Buf].
intros i I;set(a:=(ev+n2w i)%w).
assert(Outside:handler_outside ev rec a).
{ unfold a;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;unfold buffer_offset in I.
split;[intros off K Eq;apply(f_equal w2n)in Eq;cbn in K;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Keep:forall pen z rr,reached(function_body guestFn_frame_start)en prologue pen ->
state_frame pen=state_frame en ->evaluate(prologue,pen)=(rr,z) ->finish_or_error rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good;pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Body Do)as T.
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
assert(Hi:w2n ev<=w2n a)by(unfold a;unfold buffer_offset in I;rewrite frame_slot_offset by(pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);lia).
refine(payment_prologue_fields_timed_exited input ctxt s0 k(lower+1)x pen rr z ev rec a D U P (setter_tables_next _ _ Setters) Rows Sites ltac:(change(clock head+1<=clock last)in Cy;lia)Xt E Cur
(Qaa.reached_trans _ _ _ _ _ _ Xt(Qaa.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(clock head+1<=clock last)in Cy;lia)_ Hi).
right;exists i;split;[exact I|reflexivity]. }
exact(proj2(startup_protected_cell en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End Qaej.

Module QYd.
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
Import QVz QakR Qbo9 Qas QvM QpG QaE Qye QkB QnI Qsq QaQ Qam Qar Qad Qbk.
Import Qdd.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma store_operand (s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
operand_heap s t ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op (RT & item & address & inner & (Place & Prefix) & Gaps & Loc & High & Rows & Sep).
pose proof Prefix as((hp & H & A & Cap & _) & _).
pose proof Op as(G & D & Byte & K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold heap_ptr_at;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|
now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(owning_heap_frame s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- refine(cache_heap_step s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp
Place Prefix H _ A (conj(N.le_refl _)Cap) _ D Byte _).
+ unfold heap_ptr_at;now rewrite G.
+ intros;now rewrite G.
+ intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(operand_rows s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n tx) inner B L Op Rows).
Qed.

 
Theorem store_bundle_read (s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall item address inner,
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_record_gaps bs tx msg item ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner ->
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(forall r,List.In r inner ->apart_from(instance_segments item)r) ->
preserves_reservations s t bs tx msg fence first /\
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner /\
exists post,placed_prefix t ws post kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg post /\forall hp,heap_ptr_at s hp ->cache_separation_step hp item post) ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder Low After (RT & item & address & inner & Cache & Gaps & Loc & High & Rows & Sep) Read.
assert(Clear:forall r,List.In r inner ->apart_from(instance_segments item)r).
{ intros q I b len c k Seg;exact(Sep q I b len c k (or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(Keep & Next & it & Pc & New & Grow).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof Lay as(H & _ & _ & _ & Tx & Fence & Msg & Bound & _).
specialize(Grow hp H).
split;[exact(Keep X RT)|].
exists it,address,inner;refine(conj Pc(conj New(conj _(conj _(conj Next _))))).
- exact(Grow log journal_bytes Low ltac:(vm_compute;discriminate) ltac:(lia) Loc).
- intros b len Part.
destruct RT as(h & _ & _ & _ & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-.
destruct(Bounds b len Part)as(Min & Size & End).
exact(Grow b len Min ltac:(lia) End (High b len Part)).
- intros q I b len c k Part Seg.
destruct Part as[P|[P|P]].
+ exact(Sep q I b len c k (or_introl P) Seg).
+ exact(Sep q I b len c k (or_intror(or_introl P)) Seg).
+ pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
destruct(inner_segment_span s hp q c k Rq Seg)as(Lc & Width & End).
pose proof(proj1 Rq)as Base;change(2701131776<=w2n(table_address q))in Base.
assert(Apart:forall d size,instance_segments item d size ->segment_apart c k d size).
{ intros d size Hit;destruct(Clear q I d size c k Hit Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia) ltac:(lia) End Apart b len P);[right|left];assumption.
Qed.
End QYd.

Module QaDx.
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
Import QcA QhR Qh6 Qas QvM QpG Qdi QbK QkB QY7 Qqu QHj Qhl QiZ QaQ Qad.
Import QlL Qiz QqI.
Import QyY Qar.
Open Scope N_scope.

 
Lemma same_rows_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h os fs ws owns:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros (H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _)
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
subst os' fs' ws';exists h,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique Bounds'))))))))))))))).
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.

Theorem storage_rows_growing {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs) ->
preserves_regions s t bs tx msg fence first ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(reserved_chain s bs tx msg fence first frames ->
forall p v,List.In(p,v)frames ->forall q,List.In q inner ->apart_from(packet_allocations s p)q) ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
(reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) \/
(forall base,heap_ptr_at s base ->w2n base<=w2n b)) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros builder ((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
CC Move Rows Step.
destruct(CC ws item Cache Place Gaps)as(Live & Placed).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
assert(Same:forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
{ intros owns Own;destruct(Move owns Own)as(more & Rt & Sub).
exact(runtime_subset t bs tx msg fence first owns more Rt Sub). }
split;[|exact Same].
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(Same _ Tables))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old & u & v & Hit & Prev0)|New].
- exact(High Old ws item Cache u v Hit b len Prev0).
- intros d size Seg _;right.
destruct Cache as(h & H & _ & _ & Min & Ready).
exact(N.le_trans _ _ _ (proj2(proj2(cache_regions_fit s h ws item Min Ready d size (or_intror Seg))))(New h H)). }
assert(Clear:reserved_chain s bs tx msg fence first frames ->
forall p v,List.In(p,v)frames ->forall q,List.In q inner ->apart_from(packet_allocations s p)q).
{ intros Res p v I q Hit b len c k Part Seg.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext Hit hp old fresh warm Lay))as Rq.
refine(Apart hp q (proj1 Lay) Rq (Reg q Hit) b len c k (or_introl _) Seg).
split;[exact Res|exists p,v;auto]. }
destruct(Rows address lo inner Prev Clear)as(nextP & (rn & Data) & Floor).
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_ & _ & _ & _ & (top & os & fs & hot & Post) & _ & Et & Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(inner_extended_sep t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q & _).
assert(q=r)by exact(reusable_address_unique t top h q r Q Ready Eq);subst q.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(Res & p0 & v & Hit & Rel)|(Above & w & it & Curr & S)].
- destruct(Step Res p0 v Hit b len Rel)as[Prev0|New].
+ exact(Apart hp r (proj1 Lay) Rq (Reg r I) b len c k (or_introl Prev0) Seg).
+ right;exact(N.le_trans _ _ _ (ready_segments_below s hp r c k Rq Seg)(New hp (proj1 Lay))).
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
refine(Apart hp r (proj1 Lay) Rq (Reg r I) b len c k (or_intror _) Seg).
split;[exact Above|exists ws,item;auto].
Qed.

Theorem storage_rows_moving {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs) ->
preserves_regions s t bs tx msg fence first ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros builder Head CC Move Rows Step.
refine(storage_rows_growing s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move (fun a l i R _=>Rows a l i R) _).
intros Res p r I b len Rel;left;exact(Step Res p r I b len Rel).
Qed.

Theorem storage_rows_step {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs) ->
(forall hp os fs hot,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp os fs hot ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first hp os fs hot) ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
(exists ws item,live_cache s ws item /\live_cache t ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros builder Head CC Layout Rows Step.
split.
{ pose proof Head as((ws & item & Gap & Place & Cache & _) & _).
exists ws,item;exact(conj Cache(proj1(CC ws item Cache Place Gap))). }
refine(storage_rows_moving s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC _ Rows Step).
destruct Head as(_ & _ & _ & address & lo & prior & Low & R & Fl & Apart).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
intros owns Own;exists owns;split;[|auto].
exact(same_rows_reservations s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm owns
Lay (Layout hp old fresh warm Lay) Own).
Qed.
End QaDx.

Module QVm.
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
Import QlL QcA QhR Qh6 Qas QpG QyY Qac QkB QnI Qqu QaDx Qhl Qad.
Open Scope N_scope.

Definition cache_motion {F}(s t:state 64 F):Prop:=
forall hp ws item next,heap_ptr_at s hp ->live_cache s ws item ->live_cache t ws next ->
cache_separation_step hp item next.

Lemma cache_motion_witness {F}(s t:state 64 F) ws item next:
live_cache s ws item ->live_cache t ws next ->
(forall hp,heap_ptr_at s hp ->cache_separation_step hp item next) ->
cache_motion s t.
Proof.
intros A B Keep hp w i j H C D.
destruct(live_cache_unique s ws item w i A C)as(E & G);subst w i.
destruct(live_cache_unique t ws next ws j B D)as(_ & Eq);subst j.
exact(Keep hp H).
Qed.

Lemma cache_motion_frame {F}(x a u y:state 64 F):
state_frame a=state_frame x ->state_frame y=state_frame u ->
cache_motion a u ->cache_motion x y.
Proof.
intros Entry End Move.
change(cache_motion(state_frame x)(state_frame y));rewrite <-Entry,End;exact Move.
Qed.

Theorem storage_rows_motion {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs) ->
preserves_regions s t bs tx msg fence first ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
cache_motion s t.
Proof.
intros builder Head CC Move Rows Step.
split;[exact(proj1(storage_rows_moving s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move Rows Step))|].
destruct Head as((ws & item & Gap & Place & Cache & _) & _).
refine(cache_motion_witness s t ws item item Cache (proj1(CC ws item Cache Place Gap)) _).
intros hp H b len _ _ _ Clear;exact Clear.
Qed.
End QVm.

Module QzG.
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
Import QcA QakR Qas QpG QaE QVm QkB Qsq QaQ Qam Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
 
Definition storage_pin:Type:=(table_instance * (N * word 64))%type.
Definition pin_floor (tx:word 64)(tag:storage_pin):N:=N.max (w2n tx) (fst (snd tag)).

Definition pinned_bundle {F}(stamp:storage_pin)(s:state 64 F) bs pl rows n bo arr tx log buf msg fence first ws kb (X:word 64->N->Prop):=
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning s bs tx msg fence first X /\
exists item address inner,
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg item /\
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) /\
(forall b len,X b len ->forall c k,instance_segments item c k ->segment_apart b len c k) /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(pin_floor tx stamp)inner /\
(forall q,List.In q inner ->apart_from(fun b len=>X b len \/cache_regions ws item b len)q) /\ item=fst stamp /\ address=snd(snd stamp).

Section Fixed.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pack:=(fun x:state 64 F=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Pin:=(fun stamp (x:state 64 F)=>pinned_bundle stamp x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma pin_bundle x:Pack x ->exists stamp,Pin stamp x.
Proof.
intros(R & item & address & L & P & G & J & H & Rows & Sep).
exists (item,(0,address));split;[exact R|].
exists item,address,L;unfold pin_floor;cbn[fst snd];rewrite N.max_0_r;exact(conj P(conj G(conj J(conj H(conj Rows(conj Sep (conj eq_refl eq_refl))))))).
Qed.

Lemma unpin_bundle stamp x:Pin stamp x ->Pack x /\live_cache x ws (fst stamp).
Proof.
intros(R & item & address & L & P & G & J & H & Rows & Sep & Eq & _).
subst item;split;[|exact(proj1(proj2 P))].
split;[exact R|].
exists (fst stamp),address,L;refine(conj P(conj G(conj J(conj H(conj _ Sep))))).
destruct Rows as(reg & Data & Low).
exists reg;split;[exact Data|].
intros ptr Registered;exact(N.le_trans _ _ _ (N.le_max_l _ _) (Low ptr Registered)).
Qed.

Lemma pinned_motion x y:Pack x ->(forall stamp,Pin stamp x -> Pin stamp y) ->
Pack y /\cache_motion x y.
Proof.
intros Pre Keep;destruct(pin_bundle x Pre)as(stamp & Initial).
destruct(unpin_bundle stamp y (Keep stamp Initial))as(Post & End).
split;[exact Post|].
refine(cache_motion_witness x y ws (fst stamp) (fst stamp) (proj2(unpin_bundle stamp x Initial)) End _).
intros base Top b len Min Size Bound Clear;exact Clear.
Qed.
End Fixed.
End QzG.

Module QH5.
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
Import QcA Qh6 QVm QYd.
Import QzG Qac.
Import QVz QakR Qbo9 Qas QvM QpG QaE Qye QkB QnI Qsq QaQ Qam Qar Qad Qbk.
Import Qdd.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Pin.
Context (stamp:storage_pin).
Local Abbreviation Pack:=(pinned_bundle stamp).

Lemma pinned_operand (s t:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
operand_heap s t ->
Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op (RT & item & address & inner & (Place & Prefix) & Gaps & Loc & High & Rows & Sep & Stable).
pose proof Prefix as((hp & H & A & Cap & _) & _).
pose proof Op as(G & D & Byte & K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold heap_ptr_at;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|
now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(owning_heap_frame s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _ (conj Sep Stable)))))).
- refine(cache_heap_step s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp
Place Prefix H _ A (conj(N.le_refl _)Cap) _ D Byte _).
+ unfold heap_ptr_at;now rewrite G.
+ intros;now rewrite G.
+ intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(operand_rows s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx stamp) inner B L Op Rows).
Qed.

Lemma pinned_frame (s t:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame t=state_frame s ->
Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(pinned_operand s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(operand_heap_frame s s t Eq);repeat split;intros;reflexivity.
Qed.
End Pin.
End QH5.

Module Qwa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qiq Q1j QVz Qu2 QaxE Q7m Qazz Qas QT Qah QU Q3Y Qee QaU Qjp QaE Qa4 QagK QQ QbO QaO QeI Qcu QJ Qac Qag Qsq QYd Qlj QmR QqI QN QaF Qw3 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma store_bundle_frame (s t:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame t=state_frame s ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(store_operand s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(operand_heap_frame s s t Eq);repeat split;intros;reflexivity.
Qed.

Import QH5 QzG Qar.
Section TrackCache.
Context (cacheTag:storage_pin).
Lemma launch_bundle_dispatch (s u:S) op bs pl rows n bo arr tx log buf msg fence first ws kb X:
let Q:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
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
exact(pinned_frame cacheTag t (set_locals (locals s) z) bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin (proj1(Step h t _ At En Hr I (fun _ _=>Fin)))).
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
destruct(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)
as(RT & item & address & items & (Placed & Cache) & Gaps & Loc & High & Rows & Sep).
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(pinned_frame cacheTag last u bs pl rows n bo arr tx log buf msg fence first ws kb X Before After End).
split;[exact(runtime_tables_heap_frame entry last bs tx msg fence first X RT D B Keys ltac:(intros;apply Words;lia))|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+ apply(cache_placed_slab entry last ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Words;change(w2n heap_limit)with scratchStart in Max;lia.
+ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first entry last _ _ D B _ Cache).
* intros key J0;apply Keys;apply in_or_app;now left.
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Exec).
* intros q Bound;apply Words;lia.
+ apply(rows_dispatch_words bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first (pin_floor tx cacheTag) items Before After entry last (function_body guestFn_frame_exception) _ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ ((function_body guestFn_frame_exception),entry)(proj1 Mz) _ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros q Bound;apply Words;lia.
Qed.

Lemma refund_bundle (s t:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->refund_path s t ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Path (RT & item & address & L & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
split.
{ clear -Path RT;revert RT.
induction Path as[x y (G & D & B & K)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J];intro R.
- apply(runtime_tables_heap_frame x y _ _ _ _ _ _ R D B);[intros;now rewrite G|exact K].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel r Check M Fr St Run Flow)as(_ & Keys & Low).
refine(runtime_tables_heap_frame x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(runtime_tables_heap_frame x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- exact(J(IH R)). }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix Placed).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(refund_below_scratch s t Path);lia.
- exact(refund_cache s t ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Path Prefix).
- exact(refund_rows s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End TrackCache.
End Qwa.

Module QazF.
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
Import QU QaU Qe6 Qfs Qbf Qc5 Qaj QiO QaO QaB Qa0 QJ Qac QN QAS QaF.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem history_iteration_results {F} root (start s t:state 64 F):
code s=guest_table ->reached root start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
(exists mid fin,reached root start frame_finish_select mid /\evaluate(frame_step_select,before_selection s)=(None,mid) /\
has_word mid(strlit "done")(n2w 1) /\state_frame mid=state_frame s /\evaluate(frame_finish_select,mid)=(None,fin) /\t=leave_local s fin(strlit "done")) \/
(exists pc u,let call:=frame_call_state(before_selection s)pc in reached root start frame_dispatch_call call /\
evaluate(frame_dispatch_call,call)=(None,u) /\t=leave_dispatch s u pc /\
eval s (gas_load(strlit "ev")0)=Some pc /\forall j,~cleanup_step s t j).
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
exists pc,u;split;[exact Path|split;[exact Call|split;[reflexivity|split;[exact Pc|]]]].
intros j0 (m & final & k & Sel & Done & _).
lazymatch type of Left with evaluate(_,_)=(None,?mid0)=>change(evaluate(frame_step_select,before_selection s)=(None,mid0))in Left end;rewrite Left in Sel;injection Sel as <-.
change(has_word last (strlit "done")(n2w 1))in Done.
unfold has_word in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.
End QazF.

Module Qacf.
Import Qfs QaO QaF.
Import Qck3 QeI QaFG Qbk Qad Qcu Qas QiL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QFm QjL Qg1 QU Qq6 QaU Qbf QbM Qc5 QeE QaE Qmk Qb4 QbB QQ QaS QdL Qab QaB Qaf QJ Qac Qm0 QaUA QN.
Import QazF Qfs QiO Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Section PrefixFloor.
Context {F:Type}(head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64)(low:N)(Live:state 64 F->Prop).
Let P:state 64 F->Prop:=beacon_live bs pl rows n bo arr tx log buf address msg fence first low.

 
Lemma history_floor_priced (a out:state 64 F) (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped a ->driver_stack_placed a ->priced_stack_at a op ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->P a ->P out.
Proof.
intros Before After M (ev & rec & Fe & Small & Gap & Stack) Price Fetch Call LiveA.
pose proof LiveA as(_ & (_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & Hp & Al & Hi & _) & _) & _).
destruct(priced_dispatch_footprint a out ev rec hp op Price Fetch M Fe Small Gap Stack Hp Hi Call)as(_ & K & W).
pose proof(priced_dispatch_counters a out ev rec op M Fe Stack Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(floored_live_heap a out hp hp bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first low LiveA _
(J QiL.journal_key ltac:(cbn;tauto)) (J (strlit "journal") ltac:(cbn;tauto))
(J (strlit "journal_cap") ltac:(cbn;tauto)) Before After).
constructor;[exact Hp|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
Qed.

Definition history_dispatch_result {G}(x y u:state 64 G) pc :=
y=leave_dispatch(dec_clock x)u pc /\
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
forall j,~cleanup_step(dec_clock x)y j.

Definition history_floor_edges :=
forall x y,live_history Live head x ->Qb4.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,cleanup_step(dec_clock x)y j ->P y) /\
(forall pc u,let a:=frame_call_state(before_selection(dec_clock x))pc in
reached driver head frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,u) ->
state_frame y=state_frame u ->lower<clock u ->history_dispatch_result x y u pc ->P a -> ~rollback_priced_dispatch a ->
forall op:word 8,eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
driver_stack_placed a -> ~priced_stack_at a op ->P u).

Theorem history_floor_prefix:
mapped head ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n address ->P head ->(forall a,Live a ->driver_stack_placed a) ->history_floor_edges ->
forall z,live_history Live head z ->enters_loop frame_guard z=true ->lower<clock z ->P z.
Proof.
intros M Low Before After Addr Seed Placed Steps z History On Time.
assert(Frame:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y)
by(intros x y E;exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(Frame head (initial_frames head) eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
specialize(IH Enabled ltac:(lia)).
destruct(Steps x y Previous Past Enabled Run On Time Lx (Ly On) IH)as(Child & Dispatch).
destruct(QdL.frame_loop_enter x Enabled)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w Guard NZ Cl))as At.
destruct(history_iteration_results driver head _ _ (path_code _ _ (proj1 M) _ _ At)At Run)
as[(mid & fin & Site & Sel & Done & E & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
+ destruct(source_work_total statement_steps frame_finish_select mid)as(j & W).
apply(Child (12+j)).
exists mid,fin,j;exact(conj Sel(conj Done(conj E(conj End(conj W(conj eq_refl(or_introl eq_refl))))))).
+ set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof(Frame x a eq_refl IH)as Pa.
eapply(Frame out);[reflexivity|].
apply(beacon_live_dispatch bs pl rows n bo arr tx log buf address msg fence first low Before After a out
(path_mapped _ _ _ _ M Site) Body Pa).
intro Miss.
destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Stack:driver_stack_placed a).
{ destruct(Placed x Lx)as(ev & rec & Fr & Small & Gap & S).
exists ev,rec;exact(conj Fr(conj Small(conj Gap(startup_stack_data x a ev rec eq_refl S)))). }
destruct(classic(priced_stack_at a op))as[Price|Rest].
* exact(history_floor_priced a out op Before After (path_mapped _ _ _ _ M Site) Stack Price Fetch Body Pa).
* exact(Dispatch pc out Site Body eq_refl Time (conj eq_refl(conj Pc NC)) Pa Miss op Fetch Stack Rest).
Qed.
End PrefixFloor.
End Qacf.

Module Qalt.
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
Import Qaw QfB Q6k Qiq Qaeb QmJ QaZq QEZ QfL Qas QY Qah QnM QaU Qaq QaV Qwu Qaso Qts QSZ QaE Qbr Qv9 Qdi QQ Qab QjV Qcu QJ QbMq Qqu QaDx Qhl QiZ QaQ QN Qam QG Qaz Qbv Qek Qad Q9S.
Import QyY.
Import QcA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example counter92:counter_route(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma dispatch_key_gap input ctxt s0 k s bs tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log.
Proof.
intros D start M Site Bs Ts J BT.
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(tail_transaction_floor input ctxt s0 k st _ s bs tx D Visit From Bs Ts BT)as(j & Fit & _ & Name).
destruct(proj1 journal_globals_fixed)as(Stable & All).
rewrite(proj2(reached_keeps_key _ _ All _ _ _ _(proj1(path_mapped _ _ _ _ M Visit))Stable From))in J.
rewrite J in Name;injection Name as <-;exact Fit.
Qed.

Theorem tload_storage_step input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 92)) ->frame_record ev ->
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

pose proof Head as(_ & _ & _ & z & l0 & pri & _ & (r0 & ll & _ & _ & (h0 & o & rr & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Name & _) & _) & _) & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M0 Site Bs Ts Name BT)as KeyGap.
change(w2n hp<=scratchStart)in Max.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)frame_dispatch_call s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs) D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia) ltac:(lia) Call)as(_ & G & Mem).
pose proof(dispatch_counter_frame s t _ M Fetch counter92 Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->sk_safe bs log a ->memory t a=memory s a).
{ intros a Low End Safe;specialize(Safe Key KeyGap);apply Mem;[unfold tload_keep;lia|lia]. }
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H).
refine(storage_rows_step s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ _ _ Step).
- intros ws item Cache Place Gaps.
pose proof(cache_slot_below_block s ws bs item Cache Place)as(_ & Span).
destruct Cache as(h & H0 & A0 & Cap & L0 & R).
pose proof(heap_fold s hp h H H0)as Eq;subst h.
pose proof(proj2(dispatch_witness_workspace input ctxt s0 k s ws kb D Site (proj1 R) Kb))as Bottom.
split.
+ exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(cache_regions_frame s t hp hp ws item R (N.le_refl _) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s) (proj1 M) eq_refl _ _ Call).
* intros c len q Seg Fit;apply Mem.
-- unfold contained_word,tload_keep in *;destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof R as(_ & _ & _ & Room & Ready).
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg).
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(cache_regions_fit s hp ws item L0 R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ destruct Place as(l & u & Min & P).
pose proof P as(tab & b & i & v & c & S & Bound & _).
pose proof R as(_ & (_ & Slot) & _ & Room & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
intros;apply Mem;[unfold tload_keep;lia|lia].
- intros h os fs hot Layout;pose proof(heap_fold s hp h H(proj1 Layout))as Eq;subst h.
refine(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp os fs hot Layout Pt A (conj(N.le_refl _)Max) _ _ Dom Byte _).
+ apply G;cbn;tauto.
+ apply G;cbn;tauto.
+ intros q Cell;apply W.
* exact(lookup_layout_above_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
* exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
* intros K1 K2.
destruct Cell as[I|[I|[I|(r & c & len & I & Seg & Fq)]]];unfold contained_word in *;try lia.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct(proj1 Group r I)as(_ & Away).
assert(Region:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first (block_key_address bs) 64)
by(left;apply QfB.active_key_region).
specialize(Away _ _ c len Region Seg);unfold segment_apart in Away;lia.
- intros addr lo inner Rows.
refine(beacon_interval_rows s t bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first lo inner Before After G J Dom Byte _ Rows).
intros top x Ptr;pose proof(heap_fold s hp top H Ptr)as Eq;subst top;exact(W x).
Qed.
End Qalt.

Module QakZ.
Import Qfs QaO QaF.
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
Import QMf QaRR QbmC QaZr Qaeb QaZq QFm QtH Qas QjL Qg1 Qah QU QnM QaU Qbf QbM Qc5 Qaso Qts QSZ QaE Qb4 Qdi QbB QQ QaS Qab QeI QJ Qac Qacf Qm0 Qalt QaUA Qaa QN Qkd QG Qaz Qbv Qek Qad Q9S.
Import Qajm QgM QaQ Qbi QaH QZ QY Qar Qam Qaw QfB Qbd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma heap_interval_accounts {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
(forall b k,message_table_regions bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall top a,heap_ptr_at s top ->w2n bs<=w2n a ->w2n a+8<=w2n top ->outside_ancestor bs a ->
sk_safe bs log a ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & _ & _ & Gr & _)
Sub Dom Byte W.
change(w2n hp<=scratchStart)in Max.
refine(sparse_account_snapshot s t bs tx hp os Dom Byte Bl _ _).
- intros i J;unfold gas_cell;apply(W hp _ H);unfold outside_ancestor,sk_safe;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros q I.
destruct(proj1 Gr q (in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(Q & Clear).
split;[exact Q|];intros b k a Seg Cell.
destruct Q as(Lo & _ & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Lo Wide b k Seg)as(B & Size & End).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Key:owns(block_key_address bs)64).
{ apply Sub;left;exact(active_key_region bs pl rows n bo arr tx log builder). }
pose proof(Clear _ _ b k Pre Seg)as Low.
pose proof(Clear _ _ b k Key Seg)as Away.
unfold contained_word in Cell;unfold segment_apart in Low,Away.
change(w2n(n2w 88:word 64))with 88 in Low.
apply(W hp _ H);unfold outside_ancestor,sk_safe;lia.
Qed.

Lemma interval_accounts {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
(forall b k,message_table_regions bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=scratchStart ->outside_ancestor bs a ->
sk_safe bs log a ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros Rt Sub Dom Byte W.
refine(heap_interval_accounts s t bs pl rows n bo arr tx log builder msg fence first owns Rt Sub Dom Byte _).
destruct Rt as(hp & os & fs & ws & H & A & Max & _).
intros top a P Low End;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
change(w2n hp<=scratchStart)in Max;apply W;lia.
Qed.
End QakZ.

Module QTT.
Import QEZ QakZ QgM QzG Qar Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qiq Q1j QVz Qu2 QaxE Q7m Qazz Qas QT Qah QU Q3Y Qee QaU Qjp QaE Qa4 QagK QQ QbO QaO QeI Qcu QJ Qac Qag Qsq QYd Qlj QmR QqI QN QaF Qw3 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cells.
Context (tag:storage_pin)(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pin:=(fun x:S=>pinned_bundle tag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma pin_world_snapshot (x y:S) hp:
Pin x ->heap_ptr_at x hp ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
QgM.account_snapshot x y bs tx.
Proof.
intros (_ & item & address & inner & (Placed & Cache) & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & RM & _) & _) & _) H Dom B Keep.
destruct(cache_slot_below_block x ws bs item (proj1 Cache) Placed)as(Wlo & Floor).
refine(heap_interval_accounts x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first _ RM (fun _ _ W=>W) Dom B _).
intros h a Ph Low End _ _;unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-;apply Keep;lia.
Qed.

Lemma pin_low_snapshot (x y:S):
Pin x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
QgM.account_snapshot x y bs tx.
Proof.
intros (_ & item & address & inner & _ & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & RM & _) & _) & _) Dom B Keep.
refine(interval_accounts x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first _ RM (fun _ _ W=>W) Dom B _).
intros a _ End _ _;exact(Keep a End).
Qed.

Lemma pin_refund_snapshot (x y:S):
Pin x ->refund_path x y ->QgM.account_snapshot x y bs tx.
Proof.
intros Seed Path.
assert(E:memaddrs y=memaddrs x /\be y=be x).
{ clear Seed;induction Path as[u v (_ & D & B & _)|stmt u v ev rec fuel r Check M Fr St Run Flow|stmt u v r Run Keys Low|u v w A IH C J].
- exact(conj D B).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);auto.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);auto.
- exact(conj(eq_trans(proj1 J)(proj1 IH))(eq_trans(proj2 J)(proj2 IH))). }
exact(pin_low_snapshot x y Seed (proj1 E)(proj2 E)(refund_below_scratch x y Path)).
Qed.
End Cells.
End QTT.

Module QaOp.
Import QTT QgM.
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
Import Qacz QagM Qdd QbhS QEV Qbo9 Qas QY QT QU Qc2 QZ Qaq QaxV QaK QaE QQ Qye QJ QwX Qsq QYd QN Qbk Qdq Qae.
Import QH5 QzG Qar QVm QcA Qh6.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma bundle_heap_frame (x y:T) bs pl rows n bo arr tx log buf msg fence first ws kb X hp stop:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
table_heap_frame x y hp stop ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros BL LT F Keys (R & item & address & L & (Placed & Prefix) & Gaps & Loc & High & Rows & Saved).
pose proof F as[H T0 Al Span _ _ D B W].
split;[exact(owning_heap_frame x y bs tx msg fence first X hp stop R F)|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Saved))))).
- exact(cache_heap_step x y ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp stop
Placed Prefix H T0 Al Span Keys D B W).
- refine(rows_heap_step x y hp stop bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (pin_floor tx cacheTag) L Rows F _ BL LT).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
Qed.

Definition publish_storage (en:T) child message bs pl rows n bo arr tx log buf msg fence first ws kb X:=
forall x y rv hp len key,
reached Qc2.finish_body en (function_body guestFn_set_code)x ->
table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) ->mapped x ->active_child x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
gas_cell x child 160=panSem.Word(n2w 0) ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->has_word x(strlit "addr")key ->
gas_cell x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
preserves_reservations en x bs tx msg fence first ->caller_table_links x ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot x y bs tx.

Lemma returned_deposit_bundle (en mid:T) child message bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped en ->active_child en child ->frame_record child ->caller_table_links en ->
returned_deposit en en mid child message ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
publish_storage en child message bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,pinned_bundle cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot en mid bs tx.
Proof.
intros BL LT M A Fr Links Ret Seed Publish.
pose proof(proj1 Seed)as R.
pose proof R as(hp & os & fs & warm & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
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
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x)k=FLOOKUP(globals en)k).
{ intros k Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
pose proof(bundle_heap_frame en x bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
destruct(Publish x y rv hp len key At Step Mx Ax (proj2 Safe (strlit "scratch_ptr") ltac:(cbn;tauto)) Zero Code Len Addr Cell Msg Small Bound Pass
(payment_runtime_frame en x bs tx msg fence first X _ _ R Step Links) Body Sx)as(ws1 & kb1 & Sy & Sxy).
exists ws1,kb1;split.
2:{ refine(account_snapshot_trans en x mid bs tx _
(account_snapshot_trans x y mid bs tx Sxy
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X y mid Sy D B
(fun a _=>f_equal (fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
destruct Step as[Ptr P Alx Span Bs Ts Dx Bx W0].
exact(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X en x _ Seed Ptr Dx Bx
(fun a _=>W0 a)). }
refine(pinned_operand cacheTag y mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X BL LT _ Sy).
exact(conj(f_equal snd MG)(conj D(conj B(fun a _=>f_equal (fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
Qed.
End TrackCache.
End QaOp.

Module QGz.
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
Import Qaw QcA QaO9 Qu2 QEZ Qas QnM QaE QiL Qv9 Qdi QjV Qsq QHj Qbi QaQ QN Qam Qad Qae.
Open Scope N_scope.
Import QH5 QzG Qar.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table evaluate.
Import ListNotations.

Lemma larger_heap_same_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h top os fs ws owns:
w2n h<=w2n top ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first top os fs ws ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Grow (H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _)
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
2:{ intros b len I;specialize(Bounds' b len I);lia. }
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.

Lemma world_bundle (x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem
(RT & item & address & items & (Placed & Cache) & Gaps & Loc & High & Rows & Sep).
destruct(cache_slot_below_block x ws bs item (proj1 Cache) Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & Apart).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
assert(Post:runtime_lookup_layout z bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ refine(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Lay T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split;[exact(larger_heap_same_rows x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm X (proj1 Span) Lay Post RT)|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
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
exists stop,old,fresh,warm;exact(conj Post Apart).
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
refine(fresh_row_frame x z bs pl rows n bo arr tx first log _ address builder msg fence first (pin_floor tx cacheTag) hp old fresh warm items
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
End TrackCache.
End QGz.

Module QYe.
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
Import Q2A Qiq Qkz QcA QkH QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZN Qap QaU Qak QQ QcZ Qtp Qp6 QNi Qab Qai QjV Qaf QJ Qde Qpr Qaa QFE QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem root_optional_cache input ctxt initial k main sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached QG.entry_call start main sys ->
reached main sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
pose proof Placed as(l & r & Min & tab & _ & _ & _ & _ & Slot & Below & _).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold QY.gas_cell in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qak.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(Origin after_block_read en
(Qaa.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
assert(Done:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O ws s t).
{ destruct Mode as[(Kp & Kb)|(Kp & Kb)].
- exact(cache_tri_optional_account_tables ws (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_frozen (function_body guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run). }
destruct Done
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
split.
{ apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_account_optional,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.

Theorem dispatch_optional_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys.
exact(root_optional_cache input ctxt initial k frame_dispatch_call sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D (fun p u=>dispatch_nibble_origin input ctxt initial k sys p u D Sys) Sys).
Qed.
End QYe.

Module QatB.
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
Import Qk6 QbP QaA QUK Qa8L Qu2 QakR Qbzd QaMG QEV QT QU QaSZ Qav Qap QpG QaU QaE QQ QcZ Qtp Qp6 Qcy QSA Qab Qai QbQ QJ Qde Qac QYe Qeu Qfx Qpr Qaa QN Qmw QG.
Import QZN Qah.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Theorem root_getter_rows_placed input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first /\floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
mapped start ->reached QG.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->
(account_key_phase true s tx key /\ account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Mode Addr Run Time.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E (Pl & Rows);exact(conj(placed_frame_eq a b ws item kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(rows_frame_step a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E Rows)). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
assert(ModeE:account_key_phase true en tx key /\account_block_key en bs key \/
table_resident_key_at en tx 8 20 key /\table_resident_key_at en bs 72 20 key).
{ destruct Mode as[(Phase & Block)|(Phase & Block)].
- left;exact(conj(account_key_phase_frame true s en tx key E Phase)(account_block_key_frame_k s en bs key E Block)).
- right;exact(conj(table_resident_key_frame s en tx 8 20 key E Phase)(table_resident_key_frame s en bs 72 20 key E Block)). }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct GE as((Place & Cache) & Rows).
split.
- exact(root_optional_cache input ctxt s0 k main sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Origin Sys (Qaa.reached_trans _ _ _ _ _ _ Path At) U P Get ltac:(lia) Work Sponge key ModeE (Ad _ Addr) Cache Place).
- destruct ModeE as[(Tx & Bs)|(Tx & Bs)].
+ exact(optional_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D (Qaa.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge B After key Tx Bs (Ad _ Addr) Rows).
+ exact(resident_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D (Qaa.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge B After key Tx Bs (Ad _ Addr) Rows). }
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
destruct Tb as((Place & Cache) & Rows).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & warm & H & A & Hi & BT & TF & FM & MF & FH & _) & _) & _).
pose proof(Qaa.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
split.
{ destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
split.
- refine(cache_placed_slab b u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros;apply Keep;lia.
- exact(cache_prefix_heap_only b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Cache H Pt Al Span
(empty_globals b u (path_mapped _ _ _ _ Map Site) Empty) Dom By Keep). }
exact(rows_heap_step b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Rows Alloc
(fun k I=>empty_globals b u (path_mapped _ _ _ _ Map Site) Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate)) B After).
Qed.

Theorem dispatch_getter_rows_placed input ctxt s0 k lower sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first /\floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
let main:=frame_dispatch_call in
mapped start ->reached QG.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->
(account_key_phase true s tx key /\ account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys.
exact(root_getter_rows_placed input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb
D (fun p u=>dispatch_nibble_origin input ctxt s0 k sys p u D Sys) Map Sys).
Qed.
End QatB.

Module QaDy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6k Qik QfL Qah Qav Qak Qbb QaE Qcd QQ Qa7 Qdc Qaf QJ QaH QN QG Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem attempt_table_bounds input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail d ->reached initialized_attempt_tail d body en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
w2n(block_key_address bs)+64<=w2n log /\storage_key_order bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Proof.
intros D start Visit Path R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof R as(h & old & fresh & warm & _ & _ & Limit & Positive & Tlo & Fence & Msg & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k d _ en bs tx D Visit Path B T Positive)as(j & Low & High & Name).
destruct journal_globals_fixed as((Stable & JK) & (Fixed & CK)).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(initialized_tail_journal start d M (Qav.declaration_base _ _ _ D) Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
destruct(Qcd.initialized_block_key_address input ctxt s0 k d D Visit)as(base & BG & K).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Path)),BG in B.
injection B as ->.
destruct initialized_tail_checked as(_ & _ & _ & _ & StableKey & Keeps & _).
pose proof(block_key_above_record bs ltac:(lia)).
split;[exact Low|]. split;[split;lia|]. split;[rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs StableKey Path));exact K|].
split;[lia|]. split;[exact High|].
rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.
End QaDy.

Module QaRb.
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
Import Qk6 QjH Qatz Qatk QWi Qahq Qavf QauT Qu2 QR5 Qjm QxY Qdd QT0 QEZ QfL Qas QT Qym QU QalX Qap QaU Qak QIo QQ QcZ Qtp Qp6 Qab Qai QJ Qde Qac Qag Qaqn QatB Qwa Qsq QGz Qpr Qaa QN Qam Qhr QG Qaz.
Import QaDy Qiq Qah Qbb QjM QcJ Qcb QhY Qhe Qwu Qbr QaV Qaf.
Open Scope N_scope.
Import QH5 QzG Qar.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).

Theorem attempt_nonce_bundle sel ws kb input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached QG.entry_call boot initialized_attempt_tail d ->reached initialized_attempt_tail d nonce s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Root)as C.
assert(Origin:forall p u,reached initialized_attempt_tail d p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt initial k d D Root). }
pose proof Seed as(_ & i0 & a0 & l0 & (_ & (h0 & _ & _ & _ & _ & (Ws & _)) & _) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ d _ s C (proj2 ws_pointer_after_init) Rd))in Ws.
destruct(initialized_attempt_witness_cache input ctxt initial k d D Root)
as(h_init & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
destruct(attempt_table_bounds input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd (proj1 I) J)as(High & Order & _ & Before & After & _).
pose proof(indexed_transfer_lookup s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Created). }
assert(Both:Tables z /\preserves_reservations g z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(separated_creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New & Keep & Words);auto.
- destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New & Keep & Words);auto. }
destruct Both as(New & Keep & Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(created_key_keep g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
split;[exact(Keep sel RT)|].
pose proof(indexed_transfer_lookup g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca /\ account_block_key g bs ca \/
table_resident_key_at g tx 8 20 ca /\table_resident_key_at g bs 72 20 ca).
{ destruct(readable_key_reads bs tx msg fence first g ca Kg (proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(key_facts_of_lookup g bs tx ca (proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(root_getter_rows_placed input ctxt initial k lower initialized_attempt_tail d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items ca val ws item kb
D Origin Map Root (reached_trans _ _ _ _ _ _ Rd At) U P (conj Place Rows) Before After Floor Work Mode Arg Get ltac:(lia))as(Post & Next).
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(created_key_keep z u _ _ _ _ _ _ (fun X H=>proj1(relocation_heap z u _ _ _ _ _ hp top Frame X H)) Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ & JK).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C StableJ Path)),
<-(proj2(reached_keeps_key _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(attempt_table_bounds input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)
as(_ & _ & Buf & _ & _ & Cap).
assert(Bu:pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(world_bundle cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
assert(ReadTx:separated_account_commit_key tx ca \/created_key u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm & Idx & Floors & All).
destruct(transfer_early_commit u last bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ M At) Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)
as(_ & _ & _ & _ & Move & _ & Early).
split;[exact(Move sel RT)|].
assert(Gap:journal_cache_gap log inner item).
{ intros b0 len c0 size [(-> & ->)|(q0 & In0 & Seg)] Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
destruct(cache_slot_below_block u ws bs item(proj1 Cache)Placed)as(Base & Span).
destruct(commit_layout_local bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) boot u last v ca inner ws item kb
Map (reached_trans _ _ _ _ _ _ Root Path) Base Span Gap Order High After New Buf Rows Cache A Ku Body)as(Rend & Cend).
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(cache_placed_slab u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.



End TrackCache.
End QaRb.

Module QaZI.
Import Qacs.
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
Import Qaw QY QT QU Qyh QZ QQ Qajm QgM Qh4 Qko Qbi QaH QN Qam Qar QaJ Qbe QaR.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

 
Lemma nonblock_mutation_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (access:bool) sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp (if access then message_access_rows else tx_rows) ->
gas_cell s (if access then msg else tx)(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
QgM.account_snapshot s t bs tx.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Sp Field M T Body.
assert(Binding:exists item,List.In item(fresh++warm) /\tab=table_address item).
{ destruct access.
- destruct(row_binding_member _ _ _ _ sp Warm Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
exists item;split;[apply in_or_app;right;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0.
- destruct(row_binding_member _ _ _ _ sp Tx Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
exists item;split;[apply in_or_app;left;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0. }
destruct Binding as(item & It & ->).
assert(In:List.In item((old++fresh)++warm))by(rewrite <-app_assoc;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s /\be t=be s /\
forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,instance_segments item c k ->segment_apart b len c k) ->
contained_word b len a ->memory t a=memory s a).
{ destruct Body as[(key & value & K & V & Run)|Run];
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:apart_from (fun x n=>x=b /\n=len) item).
{ intros x nn c k (-> & ->);apply Apart. }
exact(reusable_set_segment s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End
(proj1(apart_as_segments _ _)A b len (conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(runtime_delete_writes s t item hp ret Ready(proj1 M)T Run).
intros(c & k & Seg & C);pose proof(Apart c k Seg);unfold contained_word,segment_apart in *;lia. }
destruct Effect as(D & B & Keep).
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
exact(Keep b len a Low Size End (fun c k=>proj2(proj1 Group item In)b len c k Ob) Cell). }

refine(kept_account_snapshot s t bs tx hp old D B Block _ _).
- intros i J;unfold gas_cell;apply(Owned bs 80);[left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
assert(Ne:table_address item<>table_address r).
{ rewrite <-app_assoc in ND;exact(not_eq_sym(distinct_parts old (fresh++warm) r item ND Old It)). }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End (fun c k=>Peer b len c k Seg)Cell).
Qed.

Lemma tx_mutation_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->
gas_cell s tx(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
QgM.account_snapshot s t bs tx.
Proof.
exact(nonblock_mutation_snapshot s t bs pl rows n bo arr tx log builder msg fence first false sp tab ret).
Qed.
End QaZI.

Module Qbgl.
Import QaZI QgM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdp Qaw Qa3 QY QT QU QZ QaD QQ Qat Qg6 Qac QaH QN Qam Qar QaJ Qad Qbe QaR Qb0 Qae.

Open Scope N_scope.

Import Qgo QciK.

Theorem transaction_read_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row tx_rows ->mapped s ->has_word s(strlit name)key ->
evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->QgM.account_snapshot s t bs tx.
Proof.
intros G Member M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) name tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
refine(account_snapshot_frame s fin t bs tx Exit _).
refine(account_snapshot_trans s en fin bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _).
refine(tx_mutation_snapshot en fin bs pl rows n bo arr tx log builder msg fence first row _ rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G) Member SlotE Me T _).
left;exists key,(n2w 1);auto.
Qed.
End Qbgl.

Module QcDs.
Import QPu QxA.
Import Qbi.
Import QT.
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
Import Qbj Qa3 QY QZ QIr Qa2 Qac QbK Qacs QaH QN QKm Qam Qar Qh5 QamW QaJ QaR QbW.
Import QuF QwI QgM Qaw QIG Qph Qb0 Qko Qad QaX Qbe QQ QU QJ QlK Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma block_set_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->gas_cell s bs 72=Word(table_address r) ->truncate_row s hp r ->
(supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) \/ resident_read_key hp r key) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
QgM.account_snapshot s t bs tx.
Proof.
intros (h & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & _ & Group & ND & Bounds)
Ptr Slot Tr Rel M T K V Run.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(source_forall2_left _ _ _ Bl account_index_table ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Field) & _).
change(gas_cell s bs 72=Word(table_address q))in Field.
rewrite Slot in Field;injection Field as Addr.
assert(InQ:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=q)by exact(reusable_address_unique s hp hp r q (proj1 Tr)(proj1(proj1 Group q InQ))Addr).
subst q.
assert(Keep:forall b k a,message_table_regions bs pl rows n bo arr tx log builder fence first b k ->
contained_word b k a ->memory t a=memory s a).
{ intros b k a Own Cell;destruct(Bounds b k Own)as(Low & Size & End).
exact(reusable_set_segment s t hp r key value ret (proj1 Tr) Ptr Lim M T K V Run b k a Low Size End
(proj1(apart_as_segments _ _)(proj2(proj1 Group r InQ))b k Own)Cell). }
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
split.
- refine(block_snapshot_kept s t bs tx hp old fresh warm Bl Tx
(fun item J=>proj1(proj1 Group item (in_or_app _ _ _(or_introl J)))) ND Fit _).
intros b k a [(-> & ->)|[(-> & ->)|(item & J & Ne & _ & Seg)]] Cell.
+ apply(Keep bs 80);[left;left;left;auto|exact Cell].
+ apply(Keep tx 72);[left;right;auto|exact Cell].
+ change(table_address item<>theWord(gas_cell s bs 72))in Ne;rewrite Slot in Ne.
assert(A:List.In item((old++fresh)++warm))by(apply in_or_app;now left).
destruct(proj1(proj1 Group item A))as(Base & _ & Str & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Str b k Seg)as(Low & Size & End).
apply(reusable_set_segment s t hp r key value ret (proj1 Tr) Ptr Lim M T K V Run b k a Low Size End);[|exact Cell].
exact(proj1(apart_as_segments _ _)(proj2 Group r item InQ A (not_eq_sym Ne))b k Seg).
- assert(Field:gas_cell t bs 72=Word(table_address r)).
{ rewrite <-Slot;unfold gas_cell;apply(Keep bs 80);[left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Shape:truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order)).
{ destruct Rel as[Public|Resident].
- exact(public_set_supported_key s t hp r key (Word value) ret Tr Ptr Al Lim Public M T K V Run).
- exact(resident_query_truncate_result s t hp r key value ret Tr Ptr Al Lim Resident M T K V Run). }
destruct Shape
as[Same|(ns & ord & stop & _ & _ & Grown)].
+ exact(mark_step_growth s t bs tx hp hp r r (proj1 Tr) Slot (proj1 Same) Field ltac:(lia) eq_refl (or_introl eq_refl)).
+ exact(mark_step_growth s t bs tx hp stop r (relocated_row r hp ns ord) (proj1 Tr) Slot (proj1 Grown) Field ltac:(lia) eq_refl (or_intror(N.le_refl _))).
Qed.
End QcDs.

Module Qa9d.
Import Qpr QPu.
Import QaX.
Import QaD.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdp QaA Qb6 QT QU QLE QKZ Qgo QQ Qp6 QGg Qab Qg6 Qhw QJ Qac QaH QN QaJ QML Qae.

Open Scope N_scope.

Import QcDs Qbgl QgM Qtp QjZ QZ Qb0 Qph Q8g Qar Qam QY Qaw QaR Qad.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table guestAst.

Lemma mark_block_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
(account_block_key s bs key \/table_resident_key_at s bs 72 20 key) ->
mapped s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
QgM.account_snapshot s t bs tx.
Proof.
intros Tables Phase M K Run.
assert(Ready:exists hp item,heap_ptr_at s hp /\leaf_table_slot s bs 72(table_address item) /\
truncate_row s hp item /\ (supported_set_key(table_address item)(array_order(table_arrays_at item))
(array_capacity(table_arrays_at item))key hp(table_bytes item) \/resident_read_key hp item key)).
{ destruct Phase as[Phase|(hp & item & P & S & R & Size & Rel)].
2:{ exists hp,item;exact(conj P(conj S(conj R(or_intror Rel)))). }
destruct Phase as[((hp & item & P & S & R & Size) & Above & Fit)|(hp & item & P & S & R & Size & Rel)].
- exists hp,item;split;[exact P|split;[exact S|split;[exact R|left;right;rewrite Size;auto]]].
- exists hp,item;exact(conj P(conj S(conj R(or_introl(or_introl Rel))))). }
destruct Ready as(hp & item & Ptr & Slot & Row & Rel).
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en bs 72=Word(table_address item))
by(change(gas_cell(state_frame en)bs 72=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
refine(account_snapshot_frame s fin t bs tx Exit _).
refine(account_snapshot_trans s en fin bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _).
exact(block_set_snapshot en fin bs pl rows n bo arr tx log builder msg fence first hp item key (n2w 1) rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables) Pe Field
(truncate_row_frame s en hp item Entry Row) Rel Me T Key V Body).
Qed.

Theorem lookup_snapshot {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start block_lookup_tail s ->
R s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
(forall x y v,reached root start after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->QgM.account_snapshot x y bs tx) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->QgM.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(account_snapshot_frame s s t bs tx Frame(account_snapshot_start s bs tx)).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(ProofBatch0080.Qtp.account_block_key_frame s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
refine(account_snapshot_frame s done_ t bs tx Exit _).
refine(account_snapshot_trans s before done_ bs tx _ (Witness before done_ ret AtWitness Tb Read)).
refine(account_snapshot_frame s marked before bs tx Next _).
refine(account_snapshot_trans s mark marked bs tx
(account_snapshot_frame s s mark bs tx Entry(account_snapshot_start s bs tx)) _).
exact(mark_block_snapshot mark marked bs pl rows n bo arr tx log builder msg fence first key value
Tm (or_introl(ProofBatch0080.Qtp.account_block_key_frame s mark bs key Entry Phase)) Mm Key Write).
Qed.

Local Definition optional_tail:=after_account_mark(function_body guestFn_get_account_optional).

Theorem optional_snapshot {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
R s ->account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
(forall x y v,reached root start after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->QgM.account_snapshot x y bs tx) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->QgM.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(ProofBatch0080.Qtp.account_mark_keeps_block_key s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
pose proof(transaction_read_snapshot s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Tables (or_introl eq_refl) Ms Addr Mark)as Su.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(account_snapshot_frame s u t bs tx Same Su).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
pose proof(ProofBatch0080.Qtp.account_mark_keeps_block_key mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (ProofBatch0080.Qtp.account_block_key_frame u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
refine(account_snapshot_frame s last t bs tx Exit _).
refine(account_snapshot_trans s marked last bs tx _
(lookup_snapshot root start marked last key value bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM)Witness Read)).
refine(account_snapshot_trans s mark marked bs tx (account_snapshot_frame s u mark bs tx Entry Su) _).
exact(transaction_read_snapshot mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Rm (or_introl eq_refl) Mm AddrM MarkM).
Qed.
End Qa9d.

Module Qaqo.
Import QaHp Qpr Qbgl QaJ QR5 Qjm Qja.
Import Qad.
Import Qa9d QakZ QgM Qaw QZ Qg6 Qb6.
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
Import Qk6 Qa67 Qcap Qbr4 QT QU Qap QpG Qak QaE QGw QQ QcZ Qtp Qp6 QSA Qab Qai QJ Qaa Qbi QaH QFu QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Theorem get_account_snapshot_mode input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
QgM.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Key Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(All:R t /\QgM.account_snapshot s t bs tx).
2:{ exact(proj2 All). }
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(fun u=>R u /\QgM.account_snapshot s u bs tx)
D Visit(reached_root _ _)(conj RM(account_snapshot_start s bs tx)) _ _ _ _ Run).
- intros u v E (A & B);exact(conj(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E A)
(account_snapshot_frame s u v bs tx E B)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (A & Snap) Fr.
split;[exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|].
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(account_snapshot_trans s u v bs tx Snap
(heap_interval_accounts u v bs pl rows n bo arr tx log builder msg fence first owns A (fun _ _ W=>W) Dom Byte _)).
intros top addr Ptr _ End _ _;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Keep addr End).
- intros en last v At Fr Ad (A & Snap) Opt.
assert(Witness:forall x y rv,reached (function_body guestFn_get_account) s after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y /\QgM.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read)|].
refine(heap_interval_accounts x y bs pl rows n bo arr tx log builder msg fence first owns Rm (fun _ _ W=>W) Dom Be _).
intros top addr Ptr Low End _ _;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Keep addr Low End). }
destruct Key as[(Kp & Kb)|Resident].
2:{ refine(resident_optional bs pl rows n bo arr tx log builder msg fence first _ s Ms
(fun z=>QgM.account_snapshot s z bs tx) _ _ _ _ en last key v At A
(table_resident_key_frame s en tx 8 20 key Fr (proj1 Resident))
(table_resident_key_frame s en bs 72 20 key Fr (proj2 Resident)) (Ad key Ka) Opt Snap).
- intros x y _ E Old;exact(account_snapshot_frame s x y bs tx E Old).
- intros x y addr Rx _ Mx _ Bind Write Old.
exact(account_snapshot_trans s x y bs tx Old
(transaction_read_snapshot x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr Rx (or_introl eq_refl) Mx Bind Write)).
- intros x y addr rv Rx _ Mx B Bind Write Old.
exact(account_snapshot_trans s x y bs tx Old
(mark_block_snapshot x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx (or_intror B) Mx Bind Write)).
- intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry & Sxy).
exact(conj Ry(account_snapshot_trans s x y bs tx Old Sxy)). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(account_block_key_frame_k s en bs key Fr Kb)as Block.
split.
+ exact(returning_optional_account_tables _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block (Ad key Ka)
(fun x y rv W Q E=>proj1(Witness x y rv W Q E)) Opt).
+ exact(account_snapshot_trans s en last bs tx Snap
(optional_snapshot _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block (Ad key Ka)
(fun x y rv W Q E=>proj2(Witness x y rv W Q E)) Opt)).
Qed.

Theorem get_account_snapshot input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_key bs tx msg fence first s key ->has_word s(strlit "addr")key ->
QgM.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge Ix key Key Ka.
refine(get_account_snapshot_mode input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge (proj1 Ix) key _ Ka).
destruct(readable_key_reads bs tx msg fence first s key Key (proj2(proj2 Ix)))as[Sep|Resident];[left|now right].
assert(Mode:lookup_key s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
exact(key_facts_of_lookup s bs tx key (proj2(proj2 Ix))Mode).
Qed.
End Qaqo.

Module QbXt.
Import Qaqo QTT QgM Qa9d.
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
Import ListNotations.
Import Qaw QaTU QclB Qbb9 Qbpd QclC QbQS Qu2 Qdd Qbca Qiz Qa5W Qa5V QEZ Qacu Qas QT QU QZN Qap QaU QaK Qak QaE Qja QPq QQ QcZ Qab Qai QJ Qde Qg6 Qac Qwa Qsq QGz Qpr Qaa QN Qj3 QG Qad.
Import QcJ Qcb.
Open Scope N_scope.
Import QH5 QzG Qar.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Theorem checks_bundle sel ws kb main sys input ctxt s0 k (s t:S) sp key ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached QG.entry_call start main sys ->reached main sys deploy_checks s ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->table_resident_key_at s bs 72 20 key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros D start builder Origin Sys Visit Work Before After U P Run Low Sp Floor Sponge Key Bk Ix Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ split;[|exact(account_snapshot_frame s s t bs tx Eq(account_snapshot_start s bs tx))]. exact(pinned_frame cacheTag s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Seed). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(runtime_msg_state_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(block_read_mark_layout x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(table_resident_key_frame s x bs 72 20 key Ex Bk)as Bx.
pose proof(deploy_mark_indexes x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(lookup_indexes_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(Origin _ a (reached_trans _ _ _ _ _ _ Visit Ra))Nib)as Now.
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name setter_layout_keys ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold setter_layout_keys;cbn[List.map List.In];tauto]. }
assert(Ha:heap_ptr_at a hp)by(change(heap_ptr_at(state_frame a)hp);rewrite Ea;exact H).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2 & os & fs & warm2 & HH & Align & Hi & BT & TF & FM & MF & Fh & _).
unfold heap_ptr_at in H,HH;rewrite H in HH;injection HH as <-.
destruct(pinned_frame cacheTag s x bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Ex Seed)
as(RT & item & address & items & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
destruct(cache_slot_below_block x ws bs item (proj1 Prefix) Placed)as(LowWs & Top).
assert(Mid:pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ split.
- set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/sel b len).
pose proof(join_reservations x bs tx msg fence first O sel R RT)as Joined.
destruct(deploy_mark_layout x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)
ltac:(left;left;right;split;reflexivity) ltac:(left;right;split;reflexivity))as(Y & _).
exact(runtime_subset y bs tx msg fence first sel Both Y(fun _ _ I=>or_intror I)).
- exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+ apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros cell A;apply(deploy_mark_band ws x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark LowWs Top cell);lia.
+ exact(deploy_mark_cache x y key r bs pl rows n bo arr tx log builder msg fence first ws item kb Mx R Bx Kx Mark Prefix).
+ exact(deploy_mark_rows x y key r bs pl rows n bo arr tx log builder msg fence first first (n2w 0) address (pin_floor tx cacheTag) items Mx R Bx Kx Mark Before After Rows). }
destruct(root_window input ctxt s0 k a b lower ws hp nib sp sp q D Root U P ltac:(lia) Ha Align ltac:(lia)
Front Now Below Read Floor (N.le_refl _) Spa)as(stop & Out).
destruct Out as[H0 H1 Al0 Span Keys Dom Byte Keep _].
split.
2:{ pose proof(account_snapshot_trans s x y bs tx (account_snapshot_frame s s x bs tx Ex (account_snapshot_start s bs tx))
(mark_block_snapshot x y bs pl rows n bo arr tx log builder msg fence first key r R (or_intror Bx) Mx Kx Mark))as Sy.
exact(account_snapshot_frame s b t bs tx Et(account_snapshot_trans s a b bs tx
(account_snapshot_frame s y a bs tx Ea Sy)
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel a b hp
(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid) H0 Dom Byte Keep))). }
apply(pinned_frame cacheTag b t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Et).
refine(world_bundle cacheTag a b hp stop bs pl rows n bo arr tx log buf msg fence first ws kb sel H0 H1 Al0 Span Dom Byte _ Before After Keep
(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid)).
intros name N;apply Keys;unfold window_keys;cbn[List.map List.In]in N|-*;tauto.
Qed.
End TrackCache.
End QbXt.

Module Qald.
Import QgM QTT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhp QdV Qbp QIX Qas QyS Qel QT Qo3 QaW QU QaoK Qaq QaI QaC Qb5 QQI QaE QS0 QPT QbC Qvk QaoX Qpf Qvm Qy2 QQ Qm2 Qf2 Qab Q51 Qan Qbt Qag QanL Qa9b Qbee QaAt Qsq QYd QGz Qjw Qmg QN Qa9 Qw3 Qad Qao Qau Qae.
Open Scope N_scope.
Import QH5 QzG Qar.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma creation_stack_keys:
forallb(fun k=>forallb(preserves_key k 7)effect_helpers)storage_globals=true.
Proof. vm_compute;reflexivity. Qed.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Let builder:=BuilderKeyBuffer buf.
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Bundle:=(fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Definition creation_registered (x:S):=Live x /\Bundle x /\account_snapshot a x bs tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma creation_registered_local (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
creation_registered x ->qbb o ev rec z ->creation_registered z.
Proof.
intros Fr Gap G D B Keep (L & Ix & Snap) Iz.
split;[exact(creation_live_local a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap G D B Keep L Iz)|].
split.
2:{ refine(account_snapshot_trans a x z bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Ix D B _)).
intros q H;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia]. }
refine(pinned_operand cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (conj G(conj D(conj B _))) Ix).
intros q H;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia].
Qed.

Lemma creation_registered_data (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->memory_globals z=memory_globals x ->
memaddrs z=memaddrs x ->be z=be x ->creation_registered x ->creation_registered z.
Proof.
intros Fr Gap E D B L.
exact(creation_registered_local x z Fr Gap (f_equal snd E:globals z=globals x) D B
(fun q _=>f_equal (fun m=>m q)(f_equal fst E:memory z=memory x)) L (qbb_data o x z ev rec E (proj1(proj1 L)))).
Qed.

Lemma creation_registered_store (x z:S) dst val r:
frame_record ev ->w2n rec+104<=w2n ev ->slot_write[64;72;184]dst val=true ->
creation_registered x ->evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->creation_registered z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1 L))as Ix.
pose proof(store_light_q x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr w Sp (proj1(proj1(proj1(proj1 Ix)))) A V)as(i & wv & In & -> & ->).
refine(creation_registered_local x z Fe Gap (proj2(store_keeps_bindings _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In refund_frame_fields]in In|-*;tauto.
Qed.

Lemma creation_registered_clear (x z:S) r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->creation_registered x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->launch_flow r ->creation_registered z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(retclear_light_r x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@avoids_evm_error HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qau.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(ordinary_call_exit _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(creation_registered_local x y Fe Gap G D B _ L Iz) end.
intros q Free;apply Keep;intros i I;apply Free;cbn[refund_frame_fields List.In]in I|-*;tauto.
Qed.
Lemma creation_registered_gas root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/ f=strlit "credit_state_gas_refund") ->
calls_here site f args ->preserves_invocation root h creation_registered site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 L))as Ix.
pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Free:forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->
forall i,List.In i [64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[refund_frame_fields List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(charge_inv_q root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_registered_local x z Fr Gap
(charge_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ state_charge_leaves r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q (Free q H)).
- pose proof(credit_inv_light root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)credit_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_registered_local x z Fr Gap
(credit_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ [strlit "min"] r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q (Free q H)).
Qed.

Lemma creation_registered_stack root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
stack_effect f=true ->calls_here site f args ->preserves_invocation root h creation_registered site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At (L & BundleX & Snap) Enter Run Flow.
split;[exact(creation_stack_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(stack_call_catalog_observation root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof BundleX as((hp & _ & _ & _ & Ptr & Al & Max & _) & _).
assert(Pt:heap_ptr_at z hp).
{ unfold heap_ptr_at;rewrite(Keys (strlit "heap_ptr") ltac:(vm_compute;tauto));exact Ptr. }
split.
2:{ refine(account_snapshot_trans a x z bs tx Snap
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z hp BundleX Ptr D B _)).
intros q _ End;apply Low;change(w2n heap_limit)with scratchStart in Max;lia. }
refine(world_bundle cacheTag x z hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Pt Al
(conj(N.le_refl _)Max)D B _ Before After _ BundleX).
- intros key I.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & _ & Found & _);rewrite(proj1 Mx)in Found.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))((proj1(forallb_forall _ _))creation_stack_keys key I) f(effect_member f Check))
vs p ls rt Found (set_locals ls(dec_clock x)) z r (proj1 Mx) Run).
- intros q _ End;apply Low;change(w2n heap_limit)with scratchStart in Max;lia.
Qed.
Lemma creation_checked_registered (s t:S) stmt r writers:
checked_extra_effects reject_special(create_direct writers)stmt=true ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->creation_registered s ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s creation_registered site f args) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->creation_registered t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>creation_registered_data x z Fe Gap)as T.
refine(mapped_lexical_check stmt s creation_registered (fun p=>reject_special p || arithmetic_read_only(arithmetic_reader 5)p)
(writes_or_reads(create_direct writers)) M (fun x z _=>T x z) _ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(T x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold reject_special in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply retclear_shape in Rc;subst q.
exact(creation_registered_clear x z r0 Mx Fe Gap Full Body Fl).
+ destruct q;try discriminate Sp.
exact(creation_registered_store x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s creation_registered f Ar T M site args Here). }
unfold create_direct in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+ apply lexical_invocation_from_reached.
exact(creation_registered_stack stmt s site f args M Fe Gap Stack Here).
+ apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s creation_registered _ Ar T M site args Here).
+ apply bool_decide_spec in Cg;apply lexical_invocation_from_reached.
exact(creation_registered_gas stmt s site f args M Fe Gap (or_introl Cg) Here).
+ apply bool_decide_spec in Credit;apply lexical_invocation_from_reached.
exact(creation_registered_gas stmt s site f args M Fe Gap (or_intror Credit) Here).
+ exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
End TrackCache.
End Qald.

Module QaZJ.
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
Import Qaw QaHp Qb6 QT QU Qap Qak QGw QQ QcZ Qtp Qp6 Qab Qai QJ QakZ Qa9d Qbgl QgM Qpr Qaa QaH QFu QN QG QaJ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem read_optional_snapshot input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall key,(account_key_phase true s tx key /\ account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->
has_word s(strlit "addr")key ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
QgM.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Mode Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Witness:forall x y rv,reached (function_body guestFn_get_account_optional) s after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y /\QgM.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read)|].
refine(heap_interval_accounts x y bs pl rows n bo arr tx log builder msg fence first owns Rm (fun _ _ W=>W) Dom Be _).
intros top addr Ptr Low End _ _;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Keep addr Low End). }
destruct Mode as[(Phase & Block)|(Tx & Bl)].
- split.
+ exact(returning_optional_account_tables _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms
(reached_root _ _) RM Phase Block Ka (fun x y rv W Q E=>proj1(Witness x y rv W Q E)) Run).
+ exact(optional_snapshot _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms
(reached_root _ _) RM Phase Block Ka (fun x y rv W Q E=>proj2(Witness x y rv W Q E)) Run).
- refine(resident_optional bs pl rows n bo arr tx log builder msg fence first _ s Ms
(fun z=>QgM.account_snapshot s z bs tx) _ _ _ _ s t key ret (reached_root _ _) RM
Tx Bl Ka Run (account_snapshot_start s bs tx)).
+ intros x y _ E Old;exact(account_snapshot_frame s x y bs tx E Old).
+ intros x y addr Rx _ Mx _ Bind Write Old.
exact(account_snapshot_trans s x y bs tx Old
(transaction_read_snapshot x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr Rx (or_introl eq_refl) Mx Bind Write)).
+ intros x y addr rv Rx _ Mx B Bind Write Old.
exact(account_snapshot_trans s x y bs tx Old
(mark_block_snapshot x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx (or_intror B) Mx Bind Write)).
+ intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry & Sxy).
exact(conj Ry(account_snapshot_trans s x y bs tx Old Sxy)).
Qed.
End QaZJ.

Module QcdU.
Import QgM QaZI Qaqo QaJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 QbP Qano Q9X QR5 QaDW Qjm Qas QT Qnp QaoK Qa4R QpB Qap QaU QbL Qaq Qbu QaK Qak QaE Qja QbC QxD QQ Qa7 Qtp Qp6 Qab Qakz Qai Qan QJ Qde QaUR Qald QanL QatB QaNy Qwa Qmg Qpr Qaa QN Qa9 QG Qao.
Open Scope N_scope.
Import QH5 QzG Qar.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma creation_sender_registered sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->active_child h ev ->empty_word h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
calls_here site(strlit "get_account")args ->
preserves_lexical_invocation(before_mark gc_m1 gc_body)h
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(L & Seed & Snap) Enter Body Fl.
split;[exact(creation_sender_live input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_ & _ & _ & Index & _).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(creation_sender_path h x site args (proj1 M) At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(cut_invocation_anchor a u h x z gc_m1 gc_body site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0 & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(readable_key_regions bs tx msg fence first h c addr
(regions_frame h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 Decl)|exact(declaration_domain guestAst _ s0 Decl)]).
assert(Mode:account_key_phase true c tx addr /\ account_block_key c bs addr \/
table_resident_key_at c tx 8 20 addr /\table_resident_key_at c bs 72 20 addr).
{ destruct(readable_key_reads bs tx msg fence first c addr Kc (proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(key_facts_of_lookup c bs tx addr (proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(paid_low_key c bs pl rows n bo arr tx log builder msg fence first addr Ic KeyLow)|now left]. }
destruct(dispatch_getter_rows_placed input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items addr rv ws item kb
Decl M0 Site Rp U P (conj Place Rows) Before After Floor Work Mode Addr Body Lz)as(Post & Next).
split.
2:{ exact(account_snapshot_trans a x z bs tx Snap(account_snapshot_trans x c z bs tx
(account_snapshot_frame x x c bs tx eq_refl(account_snapshot_start x bs tx))
(get_account_snapshot_mode input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor (proj1 Ic) addr Mode Addr))). }
split.
+ exact(proj1(receipt_getter_packet sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr (readable_key_reads bs tx msg fence first c addr Kc (proj2(proj2 Ic))) Addr Ic sel RT)).
+ exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.

Lemma creation_registered_prefix sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
evaluate(before_mark gc_m1 gc_body,h)=(r,t) ->launch_flow r ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h t _ r create_get
(proj1 creation_pointer_checks)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
destruct (proj1 L) as(((St & _) & _) & _ & _ & Ix & _).
destruct(proj1 St)as(Ev & _ & Emp & _).
exact(creation_sender_registered sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End TrackCache.
End QcdU.

Module Qa7w.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjm Qb7 Qqa Qjn QyS Qnp QaoK Qap QaU Qaq Qbu QaE Qa4 QIK QbC QaL QQ Qa7 Qab Qai Qan QJ Qde Qac Qag QaUR Qald QcdU QaAt Qmg QN QG QXH.
Open Scope N_scope.
Import QH5 QzG Qar.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Live:=(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).

Lemma creation_registered_stage (en:S) p mark c yes b (s t:S) r arm:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->
prefix_target mark [] p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->launch_flow v ->Live y) ->
checked_extra_effects reject_special(create_direct arm)yes=true ->
(forall u,reached gc_body en yes u ->forall site f args,arm f=true ->calls_here site f args ->
preserves_lexical_invocation yes u Live site f args) ->
reached gc_body en p s ->evaluate(p,s)=(r,t) ->finish_or_error r ->
Live t \/exists m last,reached gc_body en b m /\Live m /\evaluate(b,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s /\
reached gc_body en(Seq(If c yes panLang.Skip)b)u /\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ Root Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- exact(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u & last & Path & Site & Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(mapped_preserved _ _ _ _ Exec Ms)as Mp.
refine(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre u Fr Gap
(eq_sym Data) _ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->launch_flow v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try (injection E as <- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After u m _ v arm L (path_mapped _ _ _ _ M Site) Fr Gap Iu (ArmSites u SiteB) E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma creation_registered_first_cut sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached gc_body h gc_rest1 m /\P m /\evaluate(gc_rest1,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
refine(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ h t r
(fun _=>false) M Fr Gap C1 _ (proj1(proj2 creation_pointer_checks)) _ (reached_root _ _) Run Flow).
- intros y v;exact(creation_registered_prefix cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma creation_registered_to_nonce sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->
forall site f args,create_reads f=true ->calls_here site f args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site f args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(creation_registered_first_cut sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct creation_pointer_checks as(_ & _ & K & J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 gc_rest1,m)=(v,y) ->launch_flow v ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel y).
{ intros y v;exact(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m y _ v create_reads
K (path_mapped _ _ _ _ M Visit) Fr Gap Im (Reads m Visit Im)). }
destruct(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ m last r
create_inc M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here)) Visit Rest Flow)as[Done|(y & z & Hit & Iy & Body & Final)].
- left;exact(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End TrackCache.
End Qa7w.

Module Qa9e.
Import QgM QaZI Qaqo QaJ.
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
Import extra.
Import ListNotations.
Import Qaw QbP Q1M QjH Qu2 Qdd QafN Qa8J QEZ Qas QY QT QU Qnp QaFU Qbv8 QavH QtD Qaq Qbu QaE Qja QPq QxD QQ QgW QJn QbA QlQ Qan Qac Qca4 Qald QbkD Qbwh Qwa Qsq Qmg QkW QN Qam Qar Qa9 QaJ Qad Qb0.
Open Scope N_scope.
Import QH5 QzG Qar.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_warm_bundle sel ws kb (s t:S) ev bs pl rows n bo arr tx log buf msg fence first ca:
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(warm_call,s)=(None,t) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros builder Before After M Fr Ev Link Tr K Created I Run Seed.
pose proof(proj1(creation_warm_packet sel s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run))as Pass.
destruct(proj1 I)as(hp & old & fresh & warm & Ptr & Al & Lim & _).
destruct(Tr hp Ptr)as(r & Slot & Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
destruct(creation_setter_view s t ev (table_address r) ca M K Ev (conj D(eq_trans Link Slot)) Run)
as(en & fin & rv & Entry & Exit & Names & Tab & Key & V & SetCall).
pose proof(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm & Cache & Idx).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en msg 152=Word(table_address r))by(rewrite(f_equal(fun x=>gas_cell x msg 152)Entry:gas_cell en msg 152=gas_cell s msg 152);exact Slot).
assert(H:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
pose proof(truncate_row_data s en hp r (f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry) Row)as Re.
pose proof(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(created_access_key en bs tx msg fence first ca hp r Ce SlotE H (proj1 Re))as Query.
pose proof(pinned_frame cacheTag s en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Entry Seed)
as(_ & item & address & inner & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
split.
2:{ refine(account_snapshot_frame s fin t bs tx Exit(account_snapshot_trans s en fin bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _)).
exact(nonblock_mutation_snapshot en fin bs pl rows n bo arr tx log builder msg fence first true
(Build_record_table 152 20 24 4) (table_address r) rv Rm (or_introl eq_refl) SlotE Me Tab
(or_introl(ex_intro _ ca(ex_intro _ (n2w 1)(conj Key(conj V SetCall)))))). }
apply(pinned_frame cacheTag fin t bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Exit).
split.
- exact(owning_state_frame t fin _ _ _ _ _ sel (eq_sym Exit)(proj1(Pass sel(proj1 Seed)))).
- exists item,address,inner;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+ destruct(cache_slot_below_block en ws bs item (proj1 Prefix) Placed)as(Low & Top).
destruct(resident_warm_owned en fin bs tx msg fence first r hp ca (n2w 1) rv
(message_table_regions bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto) ltac:(left;right;auto) ltac:(right;auto)
Me Rm (or_introl SlotE) Re H Query Tab Key V SetCall)as(_ & Keep & _).
apply(cache_placed_slab en fin ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Bound End;apply(Keep (n2w 88)(w2n bs+80-88)q ltac:(left;left;do 5 right;auto));unfold Qam.contained_word;change(w2n(n2w 88:word 64))with 88;lia.
+ exact(cache_resident_set en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4) r hp ca(n2w 1)rv
Prefix (or_introl eq_refl) SlotE Re H Al Lim Query Me Tab Key V SetCall).
+ exact(warm_query_rows en fin bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) inner r hp ca(n2w 1)rv
Me After Rows (or_introl SlotE) Re H (or_intror Query) Tab Key V SetCall).
Qed.

Lemma creation_warm_registered sel ws kb (a e o s:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "warm_address")args.
Proof.
intros builder Before After M Fr Gap Link Tr K Created Here x p ls rt r z Route (L & Seed & Snap) Enter Body Fl.
split;[exact(creation_warm_live a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
M Fr Gap Link Tr K Created Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(Ix & Quiet & Words & Idx & Pack).
assert(E:x=s /\args=Q1M.warm_args).
{ change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(u & _ & L)]];[contradiction Here| |].
- destruct(lreach_call_inv _ _ _ _ _ _ L)as[[-> ->]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
exact(warm_address_no_evm(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(creation_warm_run s z p ls rt rv M Enter Body)as(t & Run & Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(creation_warm_bundle sel ws kb s t ev bs pl rows n bo arr tx log buf msg fence first ca Before After M Fr Ev Link Tr K Created Idx Run Seed)as(Pin & Step).
exact(conj(pinned_frame cacheTag t z bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After (eq_sym Exit) Pin)
(account_snapshot_frame a t z bs tx (eq_sym Exit)(account_snapshot_trans a s t bs tx Snap Step))).
Qed.
End TrackCache.
End Qa9e.

Module Qai9.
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
Import Qiq Q1j Qahn QVz Qu2 QakR Qazz QEV Qas QT Qah QU QLH Qee Qfd Qcn QpG QaU QbL Qaq QaK QaE Qa4 QQ QbO Qab QaO Qcu Qan QJ QaY Qac Qlj QmR QN Qar QEz Qank Qa9 QaF Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (ws:word 64)(item:table_instance)(L:list table_instance).
Definition destruction_state (x:state 64 F):=
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Abbreviation Step:=destruction_state.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma destruction_move (x y:state 64 F):operand_heap x y ->Step x ->Step y.
Proof.
intros (G & D & B & W) (Rows & Place & Cache).
split.
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _ _ Before After).
+ constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;change(w2n hp<=scratchStart)in Max;lia.
+ intros;now rewrite G.
- split.
2:refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B W Cache);
intros;now rewrite G.
refine(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max;intros;apply W;lia.
Qed.

Lemma destruction_same (x y:state 64 F):state_frame y=state_frame x ->Step x ->Step y.
Proof.
intros Eq;apply destruction_move;apply(operand_heap_frame x x y Eq);repeat split;intros;reflexivity.
Qed.






End Layout.
End Qai9.

Module Qbeh.
Import QaZJ QgM QakZ Qaw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbP Qbp Q1M QjH Qdd QaMG Qas QT QU Qnp QaoK QaAs QaBn QaFU QavH QpB QtD Qap QaU Qaq Qbu Qak QaE Qja Qa4 QPq QxD QQ QcZ Qab Qai QlQ Qan QJ Qde Qac QaYm Qa3r Qald Qa7w Qa9e Qai9 QYe Qwa Qmg QkW Qaa QN Qqc Qa9 QG.
Open Scope N_scope.
Import QH5 QzG Qar.
Section TrackCache.
Context (cacheTag:storage_pin).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem created_alive_rows_placed input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->created_key en bs tx msg fence first target ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z /\account_snapshot en z bs tx.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Child:reached(function_body guestFn_is_account_alive)en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(created_key_reads x bs tx msg fence first target
(created_key_keep en x _ _ _ _ _ _ (preserve_reservations_frame en x _ _ _ _ _ eq_refl) Mode)(proj2(proj2 I)))as(Kp & Kb).
destruct(read_optional_snapshot input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge (proj1 I) target (or_intror(conj Kp Kb)) eq_refl)as(Ry & Sxy).
assert(Mid:C y).
{ destruct(destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows & Place & Cache).
split.
- exact(resident_rows input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge Before After target Kp Kb eq_refl Rows).
- exact(dispatch_optional_cache input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia) Layout Sponge target (or_intror(conj Kp Kb)) eq_refl Cache Place). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ refine(account_snapshot_trans en x _ bs tx
(account_snapshot_frame en en x bs tx eq_refl(account_snapshot_start en bs tx)) _).
refine(account_snapshot_trans x y _ bs tx Sxy _).
lazymatch goal with |- account_snapshot y ?st bs tx=>refine(account_snapshot_frame y last st bs tx eq_refl _) end.
refine(interval_accounts y _ bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) Ry (fun _ _ W=>W) Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data). }
apply(destruction_move bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Lemma creation_alive_registered sel ws kb input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "is_account_alive")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Bundle & Snap) Enter Body Fl.
split;[exact(creation_alive_live input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Q1M.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names & Created & _).
assert(K:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Names;exact K0).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock w)) z ex (proj1 Mx) Body). }
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Q1M.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(lookup_indexes_frame w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep w en bs tx msg fence first ca (preserve_reservations_frame w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr w ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
destruct(creation_alive_packet (fun _ _=>True) input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp
D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass & High).
destruct(pinned_frame cacheTag w en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Bundle)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
destruct(created_alive_rows_placed input ctxt s0 k a en z e rv lower kb bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) ca ws item items
D Site Rp U P Lz Floor Before After Work Index Addr Cx (conj Rows Place) Body)as((Next & Post) & Step).
split;[|exact(account_snapshot_trans a w z bs tx Snap
(account_snapshot_trans w en z bs tx (account_snapshot_frame w w en bs tx eq_refl(account_snapshot_start w bs tx)) Step))].
split;[exact(proj1(Pass sel RT))|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma registered_to_deploy_sites sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_named_reads m ev bs tx msg fence first ca ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->
forall site args,calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _ & _ & _ & Target & Floor & Order & _).
refine(creation_registered_to_nonce cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(named_reads_from_sender input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1 & rows1 & n1 & bo1 & arr1 & log1 & b1 & _ & _ & Link & T & Arg & C & _).
exact(creation_warm_registered cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
Before After Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_registered sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End TrackCache.
End Qbeh.

Module QaTg.
Import Qaqo QTT QgM Qa9d.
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
Import QbP QaMF QaO8 Q1M QjH QaTU Qdd Qas QT QU Qnp QbpS QaR9 QaAs QaBn QaFU QavH QtD Qap QdT QaU Qaq Q3M Qbu QaK Qak QaE Qja Qa4 QPq QxD QQ QcZ Qa7 QeK Qab Qai QbA QlQ Qaf Qan QJ Qde Qac QbXt QbDx QbDz Qald Qbeh QatB QaNy Qwa Qsq QbE Qmg Qeu Qpr QkW Qaa QN Qqc Qa9 QG.
Import QcJ Qcb QZN.
Open Scope N_scope.
Import QH5 QzG Qar.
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
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\QgM.account_snapshot en z bs tx.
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
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Q1M.warm_args after_alive_cut)w site x)in L.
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
cbn[Q1M.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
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
End QaTg.

Module QaYn.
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
Import QjH Qatk QbQP Qahq Qcmi Qu2 QaCi Q5G QEZ Qas QT QU QbaT QalX QaU Qak QaE QQ Qab QJ Qsq Qaa QN Qam Qhr QG Qaz.
Open Scope N_scope.
Import QH5 QzG Qar.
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
End QaYn.

Module QNl.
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
Import QjH Qjm Qas QT QU Qap Qbb QaE Qja QcJ QiL QQ Qa7 Qcb Qai QJ Qde QaRb QaTg QaYn QzG Qsq QGz QN Qhr QG Qad Qae.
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
End QNl.

Module QaoL.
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
Import Q19 QT Qdm QaE QiL QQ QdL QJq QfC Qac Qwa QaOp QH2 Qqu Qsq QGz QBp QeS QN Qbk.
Import QNl.
Import QzG.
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
End QaoL.

Module QZZ.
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

Import Qaw QkC QcA QkH QhR Qh6 Qas Qq6 QbGD QaE QaS QdL Qai QagI Qjz QjI QhK QJ QUE QkB Qb4p QKX QqY Qqu Qcod QaH Q3I Qam Qar QG Qad Qdn.
Import QaoL Qsq.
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
End QZZ.

Module QcDt.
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
Import QMf QaRR QbmC Qiq Qaeb QmJ QEZ Qas QY Qah QnM QaU Qaq Qts QaE Qdi QQ Qab Qcu QJ Qqu QaDx Qhl QiZ QaQ QN Qam QG Qad.
Import QyY.
Import QcA.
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
End QcDt.

Module QcDu.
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
Import Q5q QcA QmJ Qh6 Qas QY QcOP QaHm QvM Qa0D QnM Qq6 QoH QaE QiL QjV QbK Qqu Qhl QiZ Qni Qbi QaH QaQ Qar Qad Qae.
Import QyY.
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
End QcDu.

Module QcDv.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaZr Qiq QcA Qaeb QbCA Qh6 QsK QtH QY Qah Qav Qij Qdo QnM QaU Qaq Qct Qaso QHc QQ QbO QJ QbMq Qqu QN Qkd QeP QG Qad Qax Qae.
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
(forall key,List.In key Qaeb.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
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
End QcDv.

Module Q74.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qrp QkC QsK QtH Qas Qav QhB Qi0 Qij QiN Qap QaU QZ Qfs Qbf QbM Qc5 Qip Qaj Qdm QaK Qct Qak QeE QaE QiL Qb4 QbB QQ QaS QcW Qab Qte Qai Qdy QaO QeI QGx Qjz QjI QhK QJ Qac Qag QUE Qalt QcDt QaH8 Q3N QKX QTK QF7 Qum QqY QZZ Qqu QcDu QcDv Qhl QiZ Qaa QaQ QN QG QaF QbD Ql3 Qax.
Import Qm0.
Import Qaga QyY.
Import QcA.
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
forall x y j,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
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
End Q74.

Module QSL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkC QsK QnJ Qas Qap QaU Qfs Qbf QbM Qc5 Qaj QaK Qct Qak QaP QeE QaE Qb4 QbB QQ QaS QdL Qab Qai QaO QeI Qjz QjI QhK QrG QJ Qac QUE QDd Qm0 QKX QTK QqY QZZ Q74 QdE QN QG QaF.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=protected_driver start bs pl rows n bo arr tx log buf msg fence first.
Definition storage_writer_steps (Live:state 64 F->Prop):=
forall x y j,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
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
forall x,Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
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
destruct(QdL.frame_loop_enter x On)as(w & Guard & NZ & Cl).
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




 
End QSL.
