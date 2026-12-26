From Candidate Require Import ProofBatch0084 ProofBatch0103 ProofBatch0102 ProofBatch0018 ProofBatch0016 ProofBatch0066 ProofBatch0057 ProofBatch0003 ProofBatch0000 ProofBatch0023 ProofBatch0124 ProofBatch0043 ProofBatch0047 ProofBatch0013 ProofBatch0128 ProofBatch0120 ProofBatch0005 ProofBatch0022 ProofBatch0068 ProofBatch0054 ProofBatch0079 ProofBatch0053 ProofBatch0073 ProofBatch0077 ProofBatch0070 ProofBatch0020 ProofBatch0087 ProofBatch0080 ProofBatch0076 ProofBatch0055 ProofBatch0072 ProofBatch0069 ProofBatch0114 ProofBatch0051 ProofBatch0078 ProofBatch0067 ProofBatch0004 ProofBatch0094 ProofBatch0038 ProofBatch0024 ProofBatch0039 ProofBatch0014 ProofBatch0125 ProofBatch0033 ProofBatch0026 ProofBatch0015 ProofBatch0009 ProofBatch0036 ProofBatch0027 ProofBatch0056 ProofBatch0071 ProofBatch0123 ProofBatch0052 ProofBatch0021 ProofBatch0042 ProofBatch0060 ProofBatch0089 ProofBatch0061 ProofBatch0126 ProofBatch0034 ProofBatch0045 ProofBatch0001 ProofBatch0046 ProofBatch0029 ProofBatch0065 ProofBatch0025 ProofBatch0006 ProofBatch0007 ProofBatch0104 ProofBatch0119 ProofBatch0074 ProofBatch0118 ProofBatch0112 ProofBatch0041 ProofBatch0063 ProofBatch0011 ProofBatch0012 ProofBatch0049 ProofBatch0037 ProofBatch0010 ProofBatch0116 ProofBatch0035 ProofBatch0050 ProofBatch0040 ProofBatch0044 ProofBatch0048 ProofBatch0062 ProofBatch0058 ProofBatch0019 ProofBatch0030 ProofBatch0059 ProofBatch0064 ProofBatch0008 ProofBatch0093 ProofBatch0028 ProofBatch0031 ProofBatch0032 ProofBatch0092 ProofBatch0088 ProofBatch0075 ProofBatch0105 ProofBatch0097 ProofBatch0091 ProofBatch0108 ProofBatch0083 ProofBatch0127 ProofBatch0086 ProofBatch0099 ProofBatch0081 ProofBatch0082 ProofBatch0109 ProofBatch0100 ProofBatch0101 ProofBatch0095 ProofBatch0098 ProofBatch0106 ProofBatch0122 ProofBatch0096 ProofBatch0121 ProofBatch0090 ProofBatch0107.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.

Module Qz3300.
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
Import Qz1cd1 Qz1cd5 Qz2607 Qz25e9 Qz257 Qz206 Qz207 Qz13d6 Qzf58 Qz70 Qz1e Qz2ef Qz30e3 Qzf Qz819 Qza12 Qz1a0.
Import Qz32ff Qz32fb Qz2ea6 Qz2ea5 Qz30e2 Qza0 Qz2df.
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
End Qz3300.

Module Qz3301.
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
Import Qz2b8d Qzc42 Qz14ff Qz2e80 Qz19b9 Qzd81 Qz1457 Qz190f Qza01 Qz9b.
Import Qz1565 Qz21dd Qzd6c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Give the existing reservation calculus one region containing the actual
   reads. A directory can have additional records, so select its witness
   before adding the region to the live table group. *)
Section Reserve.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).

Lemma history_reservation_seed:
registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
history_read_limit s dir (w2n tx) ->message_warm_order s msg ->w2n arr+128<=floor ->
exists hp parts records zones index,
let read:=fun b len=>directory_read_piece s hp dir parts records zones b len \/instance_segments index b len in
heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\
history_frozen s dir (w2n tx) parts records zones index /\
runtime_tables_owning s bs tx msg fence first (fun b len=>owns b len \/read b len) /\
forall b len,read b len ->w2n arr+128<=w2n b /\w2n b+len<=w2n tx.
Proof.
intros (Rt & Reg) Limit (Aa & Ak) Low.
destruct(history_catalog_meet s bs pl rows n bo arr tx log buf cell dir floor packet bytes _ _
Reg Limit (N.le_refl _))
as(hp & parts & records & zones & old & fresh & index & Hp & Dir & Block & Tx & Rows & _ & Safe &
Name & _ & Start & Ready & Apart & _ & _ & Floor & _ & _ & (_ & Reads) & _).
destruct Rt as(h & os & fs & ws & H & Al & Max & BT & TF & FM & MF & FH & B & T & Bo & To & Warm & Group & ND & Bounds).
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H).
subst h.
assert(Ob:old=os).
{ apply(bound_reusable_rows_unique s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(bound_reusable_rows_unique s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
set(read:=fun b len=>directory_read_piece s hp dir parts records zones b len \/instance_segments index b len).
pose proof Dir as(_ & _ & _ & _ & _ & Lists).
assert(Span:forall b len,read b len ->w2n arr+128<=w2n b /\w2n b+len<=w2n tx).
{ intros b len [P|I];split.
- exact(N.le_trans _ _ _ Low (catalog_read_piece_floor s hp dir _ _ _ floor Lists Floor b len P)).
- exact(proj1 Reads b len P).
- pose proof(instance_span s hp index b len Ready I);lia.
- exact(proj2 Reads index Name Ready b len I). }
exists hp,parts,records,zones,index.
refine(conj Hp(conj Max(conj (ex_intro _ hp (conj Dir(conj Reads(conj Name Ready))))(conj _ Span)))).
exists hp,old,fresh,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R & Away);split;[exact R|].
intros b len c k [Owner|Piece] Seg;[exact(Away b len c k Owner Seg)|].
apply in_app_or in I as[Peer|Hot].
+ destruct Piece as[P|Idx].
* destruct(Safe r Peer c k Seg)as(Cover & Records & Zones).
exact(catalog_pieces_apart s hp dir parts records zones c k Lists Cover Records Zones b len P).
* destruct(Apart c k b len (or_intror(or_intror(ex_intro _ r(conj Peer Seg)))) Idx);unfold segment_apart;auto.
+ pose proof(warm_header_after_message s msg ws Warm Aa Ak r Hot).
pose proof(reusable_table_start s hp r c k R Seg).
pose proof(Span b len Piece);left;lia.
- intros b len [Owner|[P|I]].
+ exact(Bounds b len Owner).
+ exact(directory_piece_bounds s hp dir parts records zones Dir b len P).
+ destruct Ready as(Base & _ & Wide & Table);exact(table_contents_segments _ _ _ _ _ _ Table Base Wide b len I).
Qed.
End Reserve.

Section Carried.
Context {F:Type}(bs arr tx log msg fence first dir:word 64).
Definition reserved_history_reads (x:state 64 F):=
exists hp parts records zones index,
let read:=fun b len=>directory_read_piece x hp dir parts records zones b len \/instance_segments index b len in
heap_ptr_at x hp /\w2n hp<=w2n heap_limit /\
history_frozen x dir (w2n tx) parts records zones index /\
runtime_tables_owning x bs tx msg fence first read /\
forall b len,read b len ->w2n arr+128<=w2n b /\w2n b+len<=w2n tx.




(* Older reservations survive even when a setter relocates its own arrays.
   Narrow the next witness to the pieces still read through that directory. *)


End Carried.
End Qz3301.

Module Qz3302.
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
Import Qz2b8d Qzc42 Qz14ff Qz2e80 Qz19b9 Qzd81 Qz1457 Qz190f Qza01 Qz9b.
Import Qz1565 Qz21dd Qzd6c.
Import Qzf0f Qz145a Qz14f9 Qz3301.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The driver carries a fixed reservation predicate. Intersect the live
   witness with each writer's witness to drop any unused account records
   that the writer did not promise to preserve. *)
Section Fixed.
Context {F:Type}(dir:word 64)(lo ceiling:N)(owns:word 64->N->Prop).
Definition covered_reads (s:state 64 F):=
exists hp parts records zones index,heap_ptr_at s hp /\
history_frozen s dir ceiling parts records zones index /\
forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
owns b len /\lo<=w2n b /\w2n b+len<=ceiling.

Lemma covered_limit s:covered_reads s ->history_read_limit s dir ceiling.
Proof.
intros(hp & parts & records & zones & index & H & Seed & _).
exact(history_frozen_limit s dir ceiling parts records zones index Seed).
Qed.

Lemma covered_same s t:state_frame t=state_frame s ->covered_reads s ->covered_reads t.
Proof.
intros E (hp & parts & records & zones & index & H & (h & Dir & Reads & Name & Ready) & Sub).
exists hp,parts,records,zones,index.
split;[change(heap_ptr_at(state_frame t)hp);now rewrite E|split].
- exists h;split;[exact(catalog_directory_same_frame s t h dir parts records zones E Dir)|].
change(catalog_reads_before(state_frame t)h dir parts records zones ceiling /\
FLOOKUP(globals(state_frame t))(builder_index_name false)=Some(ValWord(table_address index)) /\
instance_ready(state_frame t)h index).
rewrite E;auto.
- intros b len P;apply Sub.
change(directory_read_piece(state_frame s)hp dir parts records zones b len \/instance_segments index b len).
now rewrite <-E.
Qed.

Lemma covered_step (s t:state 64 F) hp top parts records zones index:
covered_reads s ->
history_frozen s dir ceiling parts records zones index ->mapped s ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
covered_reads t.
Proof.
intros(h & ps & rs & zs & ix & Ptr & (m & Old & Limit & Id & Live) & Span)
(n & Dir & Reads & Name & Ready) M H P Grow Dom Byte A I Keep.
assert(U:forall u,heap_ptr_at s u ->u=hp)by(intros u Hu;unfold heap_ptr_at in Hu,H;rewrite H in Hu;now injection Hu).

pose proof(U h Ptr)as ->;pose proof(U m (proj1 Old))as ->;pose proof(U n (proj1 Dir))as ->.
assert(ix=index).
{ refine(reusable_address_unique s hp hp ix index (fresh_instance_is_reusable _ _ _ Live)
(fresh_instance_is_reusable _ _ _ Ready) _);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v /\records v).
pose proof(history_directory_meet s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,directory_read_piece s hp dir ps common zs b len ->
directory_read_piece s hp dir ps rs zs b len /\directory_read_piece s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] & N)|(v & k & [L _] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto.
- apply(directory_read_piece_origin s s hp hp dir parts ps records zones Dir (fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] & N)|(v & k & [_ L] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto. }
assert(Seen:history_frozen s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
assert(W:forall b len,directory_read_piece s hp dir ps common zs b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Q;exact(Keep b len(or_introl(proj2(Back b len Q)))). }
exists top,ps,common,zs,index;split;[exact P|split].
- refine(history_frozen_step s t dir ceiling ps common zs index hp top Seen M H P Grow Dom Byte A I _).
intros b len [Q|Q];[exact(W b len Q)|exact(Keep b len(or_intror Q))].
- intros b len [Q|Q];apply Span;[left|now right].
exact(proj1(Back b len(directory_read_piece_origin s t hp top dir ps ps common zs Both W b len Q))).
Qed.
End Fixed.

Lemma covered_reserved {F}(s:state 64 F)bs arr tx msg fence first dir owns:
runtime_tables_owning s bs tx msg fence first owns ->
covered_reads dir (w2n arr+128) (w2n tx) owns s ->
reserved_history_reads bs arr tx msg fence first dir s.
Proof.
intros R (hp & parts & records & zones & index & H & Frozen & Span).
pose proof R as(h & _ & _ & _ & Ptr & _ & Max & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen(conj (runtime_subset s bs tx msg fence first _ _ R _) _)))).
- intros b len I;exact(proj1(Span b len I)).
- intros b len I;exact(proj2(Span b len I)).
Qed.
End Qz3302.

Module Qz3303.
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
Import Qz14d4 Qz1cd5 Qz13fc Qz14fd Qz1565 Qzf0f Qz3300 Qz2b8d Qz3302 Qzf Qz819 Qza12 Qz1a0 Qz145a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz2ba5.

Definition selected_cache_reads (s:S) ceiling (owns:word 64->N->Prop) b len:=
owns b len /\w2n b+len<=ceiling /\
forall ws item,live_cache s ws item ->forall c k,instance_segments item c k ->segment_apart b len c k.

Lemma selected_cache_clear s ceiling owns:cache_clear_of (selected_cache_reads s ceiling owns) s.
Proof. intros ws item L b len (_ & _ & Clear);exact(Clear ws item L). Qed.

(* Directory witnesses may include additional records. Keep only the
   common records, so the separation witness need not know the owner. *)
Theorem select_cache_reads s dir lo ceiling owns:
covered_reads dir lo ceiling owns s ->cache_read_layout s dir ->
covered_reads dir lo ceiling (selected_cache_reads s ceiling owns) s.
Proof.
intros(h & ps & rs & zs & ix & Ptr & (m & Old & Limit & Id & Live) & Span)
(hp & parts & records & zones & index & Dir & Name & Ready & Clear).
pose proof(proj1 Dir)as H.
assert(U:forall u,heap_ptr_at s u ->u=hp)by(intros u Hu;unfold heap_ptr_at in Hu,H;rewrite H in Hu;now injection Hu).

pose proof(U h Ptr)as ->;pose proof(U m (proj1 Old))as ->;
assert(ix=index).
{ refine(reusable_address_unique s hp hp ix index (fresh_instance_is_reusable _ _ _ Live)
(fresh_instance_is_reusable _ _ _ Ready) _);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v /\records v).
pose proof(history_directory_meet s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,directory_read_piece s hp dir ps common zs b len ->
directory_read_piece s hp dir ps rs zs b len /\directory_read_piece s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] & N)|(v & k & [L _] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto.
- apply(directory_read_piece_origin s s hp hp dir parts ps records zones Dir (fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] & N)|(v & k & [_ L] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto. }
assert(Seen:history_frozen s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
exists hp,ps,common,zs,index;refine(conj H(conj Seen _)).
intros b len Q.
assert(Prev:directory_read_piece s hp dir ps rs zs b len \/instance_segments index b len).
{ destruct Q as[D|D];[left;exact(proj1(Back b len D))|now right]. }
destruct(Span b len Prev)as(Own & Lo & End).
split;[|auto];split;[exact Own|split;[exact End|]].
intros ws item L;apply(Clear ws item L b len).
destruct Q as[D|D];[left;exact(proj2(Back b len D))|now right].
Qed.
End Qz3303.

Module Qz3304.
Import Qz2ba5.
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
Import Qz14d4 Qz1cd5 Qz13fc Qz14fd Qz1565 Qzf0f Qz3300 Qz2b8d Qz3302 Qzf Qz819 Qza12 Qz1a0 Qz145a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3303 Qz21cc Qz1566 Qz1e Qzc42 Qzc46.

(* Transfer the spatial fact independently of the catalog's choice of
   unused records. The new state need only retain the common reads. *)
Lemma cache_read_layout_step (s t:S) dir hp top parts records zones index ws item:
cache_read_layout s dir ->live_cache s ws item ->live_cache t ws item ->
catalog_directory s hp dir parts records zones ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->mapped s ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
cache_read_layout t dir.
Proof.
intros Seed Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep.
pose proof(proj1 Dir)as H.
pose proof(catalog_reads_before_frontier _ _ _ _ _ _ _ Dir (N.le_refl _))as Limit.
assert(Fz:history_frozen s dir (w2n hp) parts records zones index).
{ exists hp;auto. }
assert(Any:covered_reads dir 0 (w2n hp) (fun _ _=>True) s).
{ exists hp,parts,records,zones,index;refine(conj H(conj Fz _)).
intros b len P;split;[exact Logic.I|split;[lia|]].
destruct P as[D|D];[exact(proj1 Limit b len D)|exact(proj2 Limit index Name Ready b len D)]. }
pose proof(select_cache_reads s dir _ _ _ Any Seed)as Sel.
destruct(covered_step dir _ _ _ s t hp top parts records zones index Sel Fz M H Ptr Grow Dom Byte A I Keep)
as(h & ps & rs & zs & ix & P & (m & D & L & N & R) & Span).
pose proof(proj1 D)as Q;unfold heap_ptr_at in P,Q;rewrite P in Q;injection Q as <-.
exists h,ps,rs,zs,ix;refine(conj D(conj N(conj R _))).
intros w q Live b len Piece.
destruct(live_cache_unique t ws item w q After Live)as(-> & ->).
exact(selected_cache_clear s (w2n hp) (fun _ _=>True) ws item Before b len (proj1(Span b len Piece))).
Qed.
End Qz3304.

Module Qz3305.
Import Qz2bb2.
Import Qza0.
Import Qz2ba5.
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
Import Qz14d4 Qz1cd5 Qz13fc Qz14fd Qz1565 Qzf0f Qz3300 Qz2b8d Qz3302 Qzf Qz819 Qza12 Qz1a0 Qz145a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3303 Qz21cc Qz1566 Qz1e Qzc42 Qzc46.

Import Qz3304.
Import Qz2bb1.

Lemma builder_cache_layout_step (s t:S) dir hp top parts records zones index ws item:
builder_cache_layout s dir ->live_cache s ws item ->live_cache t ws item ->
catalog_directory s hp dir parts records zones ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->mapped s ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
builder_cache_layout t dir.
Proof.
intros (Layout & Zones) Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep;split.
- exact(cache_read_layout_step s t dir hp top parts records zones index ws item Layout Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep).
- exact(zone_layout_step s t dir hp top parts records zones ws item Zones Before After Dir M Dom Byte Ptr Grow A
(fun p len J=>Keep p len(or_introl J))).
Qed.
End Qz3305.

Module Qz3306.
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

Import Qz3302.
Section Prefix.
Context {F:Type}(Live:state 64 F->Prop)(s:state 64 F)(dir:word 64)(ceiling lower lo:N)(owns:word 64->N->Prop).

(* Select a directory witness at the incoming head. Only the words read
   through this witness and its index must survive an enabled iteration. *)
Definition history_read_writes:Prop:=
forall x y,Qzf58.driver_prefix s x ->live_history Live s x ->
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
End Qz3306.

Module Qz3307.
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

Import Qz1cd5 Qz13fc Qz13fa Qz14f9 Qz257 Qz14fd Qz206 Qz207 Qz13d6 Qz70 Qz1e Qz2df Qz2ef Qz2bb2 Qz3305 Qz2b8d Qz2bc2 Qz2b8e Qz3302 Qz2bc3 Qz3306 Qz2bb0 Qz2ea5 Qz819 Qza12 Qz19fb Qz1a0.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma history_zone_start (s:S) dir area tx:
history_reads_within s dir (bounded_reads area tx) ->
history_zone_gap s dir tx (dimword 64).
Proof.
intros(h & ps & rs & zs & D & _ & _ & Lists).
exists h,ps,rs,(common_list_zones zs (fun _ _=>bounded_reads area tx)).
split;[exact(resident_directory s h dir ps rs zs _ D Lists)|].
intros ad j b n Known [_ (p & len & (Bound & _) & Lo & Hi)].
left;lia.
Qed.

Theorem history_live_zone_limit (Live:S->Prop) head dir (tx:word 64) high lo owns:
mapped head ->covered_reads dir lo (w2n tx) owns head ->
history_zone_gap head dir tx (dimword 64) ->
history_read_writes Live head dir (w2n tx) high lo owns ->
forall x,live_history Live head x ->enters_loop frame_guard x=true ->high+1<clock x ->
history_zone_gap x dir tx (dimword 64).
Proof.
intros M Cover Seed Writes x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- destruct Seed as(h & ps & rs & zs & Dir & Gap).
exists h,ps,rs,zs;split;[exact(catalog_directory_same_frame head (initial_frames head) h dir ps rs zs eq_refl Dir)|exact Gap].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
pose proof(history_live_limit Live head dir (w2n tx) high lo owns M Cover Writes a P On ltac:(lia))as Reads.
destruct(Writes a b Prefix P On Run Again ltac:(lia) La (Lb Again) Reads)
as(hp & parts & records & zones & index & H & Cap & (h & Dir & _) & Keep).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head a Prefix))as Ma.
destruct(history_next_heap a b hp (proj1 Ma) H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(history_zone_step a b dir tx (dimword 64) hp top parts records zones (IH On ltac:(lia))
Dir Ma D B Pt Grow _ (fun p len J=>Keep p len(or_introl J))).
refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (frame_iteration,dec_clock a)(proj1 Ma) _ _ _ Run);
vm_compute;reflexivity.
Qed.

Definition history_scan_limits (s:S) dir (tx:word 64) :=
history_read_limit s dir (w2n tx) /\history_zone_gap s dir tx (dimword 64).

Lemma history_layout_limits_step (s t:S) dir hp top parts records zones index ws item (tx:word 64):
history_zone_gap s dir tx (dimword 64) ->
history_frozen s dir (w2n tx) parts records zones index ->
builder_cache_layout s dir ->live_cache s ws item ->live_cache t ws item ->
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
builder_cache_layout t dir /\history_scan_limits t dir tx.
Proof.
intros Gap Frozen Layout Old New M H Pt Grow Dom Byte A I Keep.
pose proof Frozen as(h & Dir & _ & Name & Ready).
pose proof(proj1 Dir)as Ph;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
split;[exact(builder_cache_layout_step s t dir hp top parts records zones index ws item Layout Old New Dir Name Ready M Pt Grow Dom Byte A I Keep)|].
split.
- exact(history_frozen_limit t dir (w2n tx) parts records zones index
(history_frozen_step s t dir (w2n tx) parts records zones index hp top Frozen M H Pt Grow Dom Byte A I Keep)).
- exact(history_zone_step s t dir tx (dimword 64) hp top parts records zones Gap Dir M Dom Byte Pt Grow A
(fun p len J=>Keep p len(or_introl J))).
Qed.
End Qz3307.

Module Qz3308.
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
Import Parameters.
Import Qz2c1 Qz2e3 Qz12c Qzd Qz4f8 Qzb Qz2e8 Qz361 Qzf0d Qz96 Qz2d0 Qz136 Qzda1 Qzd9f Qz1d1 Qz1e Qz2c4 Qz36b Qzf0e Qzda3 Qza0 Qza1 Qz312 Qz340 Qzf Qz376 Qz374 Qzee5 Qzb4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section StartupFields.
Variable offset:N.
Hypothesis Slot:offset=112 \/offset=168 \/offset=176.
Lemma exception_stack_pointer {F}(s t:state 64 F)ev rec err rv:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
gas_cell t ev offset=gas_cell s ev offset.
Proof.
intros M Empty Ev Fr Cur Gap Err Run.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i [112;168;176] ->active_cell t ev rec (ev+n2w i)%w (gas_cell s ev i)).
{ intros i In;apply(mapped_handler_cell s t ev rec err rv _ _ M Empty (conj Ev(conj Cur eq_refl)) Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia. }
exact(proj2(proj2(Keep offset ltac:(cbn;intuition)))).
Qed.
Lemma pointer_same_data {F}(s t:state 64 F) ev:memory_globals t=memory_globals s ->gas_cell t ev offset=gas_cell s ev offset.
Proof. intro E;unfold gas_cell;now rewrite(f_equal fst E:memory t=memory s). Qed.
Theorem quiet_start_pointer {F}(s t:state 64 F) ev rec ret:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->quiet_system_message s ev ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->gas_cell t ev offset=gas_cell s ev offset.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev & Cur & Empty & St).
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:gas_cell before ev offset=gas_cell s ev offset /\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq (quiet_prologue_data s en z ev (Some(panSem.Return v)) M Ev Q Entry ltac:(discriminate) Body))as Same.
split;[exact(pointer_same_data s before ev Same)|rewrite(f_equal snd Same:globals before=globals s);exact Cur].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal (@memory_globals F) Hst)(quiet_prologue_data s en z ev (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Q Entry ltac:(discriminate) Body))as Same.
destruct(startup_stack_data s st ev rec Same Live)as(V & R & B & P).
pose proof(exception_stack_pointer st u ev rec err rv Mst B V Fr R Gap Loc Hand)as Height.
pose proof(exception_stack_placement st u ev rec err rv Mst B V Fr R Gap P Loc Hand)as(_ & Cu & _).
split;[rewrite(pointer_same_data u before ev(f_equal (@memory_globals F) Res)),Height;exact(pointer_same_data s st ev Same)|change(FLOOKUP(globals(state_frame before))(strlit "cur_cont")=Some(ValWord rec));now rewrite Res]. }
destruct Pre as(H & CurB);rewrite(pointer_same_data last t ev End),<-H.
destruct(startup_tail_writes _ _ _ _ CurB Tail)as(_ & [Same|(_ & Safe)]);unfold gas_cell;[now rewrite Same|apply Safe].
assert(Max:offset<=176)by lia.
intro E;apply(f_equal w2n)in E;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma snapshot_pointer {F}(s u:state 64 F)ev rec:
code s=guest_table ->frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->gas_cell u ev offset=gas_cell s ev offset.
Proof.
intros C Fr Gap R Path;destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
assert(Max:offset<=176)by lia.
destruct(snapshot_effect s last rec C R Snap)as(_ & Keep);rewrite(pointer_same_data last u ev(eq_sym Same));unfold gas_cell;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End StartupFields.
End Qz3308.

Module Qz3309.
Import Qz317b Qz166b Qza12.
Import Qz316b Qz3169.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3073 Qzcf0 Qz2be Qzd77 Qzd Qzb Qz150d Qzcfa Qz7ca Qz1589 Qz1dd Qz2659 Qz1d0 Qz10f8 Qz1e33 Qz34c Qz1e3 Qzf Qz15 Qz1f70 Qz32ed Qz1a0 Qz1159 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation builder:=Qzd77.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
End Qz3309.

Module Qz330a.
Import Qz3186 Qz317d Qz3183.
Import Qz3169 Qz3184.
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
Import Qzd80 Qz18b7 Qz80b Qz2be Qze8c Qzd77 Qz12c Qzd Qz257 Qze9e Qzb Qzebd Qze93 Qz79c Qz37d Qzea4 Qz45e Qz96 Qz136 Qz956 Qz26 Qz1bd Qz1e Qzecc Qze13 Qz9f8 Qz1485 Qz2ef Qz7ca Qz36b Qze8f Qz79a Qz1d0 Qza14 Qza0 Qz3183 Qz3189 Qzd8c Qz1e3 Qzf Qz819 Qz876 Qz15 Qza01 Qz1594 Qz1593 Qzd7b Qz209 Qz18b3 Qz1567.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Theorem history_dispatch_links input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome false rv,t) ->lower<=clock t ->
(forall ptr,gas_cell s msg 24=Word ptr ->aligned 3 ptr /\w2n sponge_frontier<=w2n ptr /\
forall nib,FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
caller_table_links s ->caller_table_links t /\target_step sys s t bs tx arr.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time Geometry Live.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site false _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome false rv,end_))in R.
destruct(unary_finished_with_continuation false dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
destruct(Geometry ptr Word)as(Al & Sp & Low).
destruct(output_nibble_order input ctxt s0 k out dispatch_body s D Out Site)as(owner & nib & B & Nib & Above).
assert(NibE:FLOOKUP(globals ent)nibble_key=Some(ValWord nib)).
{ change(FLOOKUP(globals(state_frame ent))nibble_key=Some(ValWord nib));rewrite En,Same;exact Nib. }
pose proof(history_ext_links input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE (Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P (caller_table_links_frame s ent (eq_trans En Same) Live) Call Cut)as Held.
pose proof(history_ext_snapshot input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE (Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P (caller_table_links_frame s ent (eq_trans En Same) Live) Call Cut)as ReadSnap.
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
enough(Suffix:caller_table_links t /\target_step sys post t bs tx arr).
{ split;[exact(proj1 Suffix)|].
refine(target_step_trans sys s post t bs tx arr _ (proj2 Suffix)).
refine(target_step_frame sys s ef post bs tx arr Frame _).
split.
- exact(account_snapshot_trans s ent ef bs tx
(account_snapshot_frame s s ent bs tx (eq_trans En Same)(account_snapshot_start s bs tx)) ReadSnap).
- intros Seed q Clear b len x Seg Cell.
pose proof Operand as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BsE & TsE & _).
pose proof(target_ext_code sys q input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(history_recipient_layout ent bs pl rows n bo arr tx log buf ptr
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand) Lo Hi)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE ltac:(pose proof(Low nib Nib);lia) Front
(Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Clear
(account_snapshot_frame sys s ent bs tx (eq_trans En Same) Seed)
(proj1(caller_table_links_frame s ent (eq_trans En Same) Live bs tx BsE TsE)) Call Cut b len x Seg Cell)as Hold.
rewrite Hold;change(memory(state_frame ent)x=memory s x);now rewrite En,Same. }
refine(history_suffix_links input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Next U P SystemTime Time Fr Ev Link Run
ltac:(now rewrite Exit) Cover Message _
(message_group_block_rows post bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover FinalTables)
(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)
_ FinalTables (caller_table_links_frame ef post Frame Held) Tail).
all: assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a)
by(intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same).
2:{ destruct First as[Domain Value];split.
- now rewrite(reached_domain _ _ _ _ Next).
- unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & FrameLow);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qz330a.

Module Qz330b.
Import Qz3186 Qz317d Qz3183.
Import Qz3169 Qz3184.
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
Import Qzd80 Qz18b7 Qz80b Qz2be Qze8c Qzd77 Qz12c Qzd Qz257 Qze9e Qzb Qzebd Qze93 Qz79c Qz37d Qzea4 Qz45e Qz96 Qz136 Qz956 Qz26 Qz1bd Qz1e Qzecc Qze13 Qz9f8 Qz1485 Qz2ef Qz7ca Qz36b Qze8f Qz79a Qz1d0 Qza14 Qza0 Qz3183 Qz3189 Qzd8c Qz1e3 Qzf Qz819 Qz876 Qz15 Qza01 Qz1594 Qz1593 Qzd7b Qz209 Qz18b3 Qz1567.
Import Qz330a Qz318a Qz318c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
(* As in ReceiptHistoryDispatchCaller, but only the dispatch itself has to finish by the cut.
   The enclosing system call may still be running. *)
Theorem history_dispatch_links_local input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(dispatch_body,s))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome false rv,t) ->lower<=clock t ->
(forall ptr,gas_cell s msg 24=Word ptr ->aligned 3 ptr /\w2n sponge_frontier<=w2n ptr /\
forall nib,FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
caller_table_links s ->caller_table_links t /\target_step sys s t bs tx arr.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time Geometry Live.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site false _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome false rv,end_))in R.
destruct(unary_finished_with_continuation false dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
destruct(Geometry ptr Word)as(Al & Sp & Low).
destruct(output_nibble_order input ctxt s0 k out dispatch_body s D Out Site)as(owner & nib & B & Nib & Above).
assert(NibE:FLOOKUP(globals ent)nibble_key=Some(ValWord nib)).
{ change(FLOOKUP(globals(state_frame ent))nibble_key=Some(ValWord nib));rewrite En,Same;exact Nib. }
pose proof(history_ext_links input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE (Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P (caller_table_links_frame s ent (eq_trans En Same) Live) Call Cut)as Held.
pose proof(history_ext_snapshot input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE (Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P (caller_table_links_frame s ent (eq_trans En Same) Live) Call Cut)as ReadSnap.
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before_local input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
enough(Suffix:caller_table_links t /\target_step sys post t bs tx arr).
{ split;[exact(proj1 Suffix)|].
refine(target_step_trans sys s post t bs tx arr _ (proj2 Suffix)).
refine(target_step_frame sys s ef post bs tx arr Frame _).
split.
- exact(account_snapshot_trans s ent ef bs tx
(account_snapshot_frame s s ent bs tx (eq_trans En Same)(account_snapshot_start s bs tx)) ReadSnap).
- intros Seed q Clear b len x Seg Cell.
pose proof Operand as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BsE & TsE & _).
pose proof(target_ext_code sys q input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(history_recipient_layout ent bs pl rows n bo arr tx log buf ptr
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand) Lo Hi)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE ltac:(pose proof(Low nib Nib);lia) Front
(Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Clear
(account_snapshot_frame sys s ent bs tx (eq_trans En Same) Seed)
(proj1(caller_table_links_frame s ent (eq_trans En Same) Live bs tx BsE TsE)) Call Cut b len x Seg Cell)as Hold.
rewrite Hold;change(memory(state_frame ent)x=memory s x);now rewrite En,Same. }
refine(history_suffix_links_local input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Next U P SystemTime Time Fr Ev Link Run
ltac:(now rewrite Exit) Cover Message _
(message_group_block_rows post bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover FinalTables)
(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)
_ FinalTables (caller_table_links_frame ef post Frame Held) Tail).
all: assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a)
by(intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same).
2:{ destruct First as[Domain Value];split.
- now rewrite(reached_domain _ _ _ _ Next).
- unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & FrameLow);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qz330b.

Module Qz330c.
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
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Qzd80 Qz1f0b Qz1cdf Qz1f5c Qze8c Qz12c Qze9e Qzea3 Qze0d Qzed1 Qz1bd Qz1e Qz2c4 Qz3ba Qz9f5 Qzdde Qz2ef Qz36b Qze8f Qz79a Qz1d0 Qza0 Qza1 Qz3124 Qz3126 Qzd8c Qz34c Qz1e3 Qzf Qz1a0 Qzdfe Qzc46.
Import Base.
Import words.
Import Qz3126 Qz312e.
Import Qz1cdf Qz2e3 Qzdaa Qze9e Qze0d Qz5dd Qz324 Qz9f5 Qz130e Qz9b.
Import Qz9c Qzc4 Qz9d Qzeb Qz6f Qz3bb Qz3124 Qz3ba Qzea3 Qze8f Qz340 Qzedd Qz312f Qz3130 Qz3131 Qz3137.

Import Qzee6 Qzdfd Qz2657 Qz3127 Qz264b.
Import Qz1f0b Qz1f5c Qz1990 Qz1f73 Qz36a Qzd6c Qz2df Qz2e75 Qz30e2 Qz313b Qz782 Qz1966 Qzc46.
Import Qz822 Qz341 Qzc41 Qz3138 Qz313c.
Import Qz2b82 Qz314b Qz2bc2 Qz16f6 Qz26ef Qz194c Qz1962 Qz194e Qz313e Qz3150.
Import Qz13fc Qz4f8 Qz17e2 Qz2d0 Qzede Qz36b Qz198e Qzdfe Qz3143.
Import Qz19b9.
Import Qz316f Qz819.
Import Qzf20 Qz31d3.
Import Qzd7f Qze8c Qzedc Qz45e Qzd9f Qz1bd Qze13 Qzdde Qz348 Qz15c6 Qzd8c Qz1583 Qz7b0 Qz1567.
Import Qz32ef Qz32f2 Qz30f0 Qza01 Qz2ddd Qz32f4 Qz15cb Qz15ca Qz2c1 Qz787 Qz1e33 Qz14ff Qz1d1 Qz7af.
Import Qz32f9 Qz315a Qz3158 Qz3307 Qz18bb Qz2aca.
Import Qzee5 Qz3073 Qzecc.
Import Qzf1f Qz769 Qz3308 Qz15c2 Qzeb1 Qz15c3 Qz2ac6 Qz175f Qz21f9 Qz377 Qz1237 Qz352.
Import Qz3186 Qz317b Qz166b.
Import Qz3169 Qz315f Qz315e Qzd8d Qza12 Qz1a0.
Import Qzd80 Qz18b7 Qz3075 Qzcf0 Qz2be Qzd77 Qz12c Qzd Qzb Qz150d Qz45f Qzd7d Qz96 Qz956 Qz26 Qzcfa Qz315d Qz63c Qzed1 Qz1e Qz2c4 Qzed0 Qz2ef Qz7ca Qz79a Qz158a Qz1dd Qz2659 Qz1d0 Qza14 Qz15c8 Qza0 Qza1 Qz10f8 Qz3309 Qz34c Qz1e3 Qzf Qz876 Qz15 Qz1f70 Qz15ab Qz158b Qz32ed Qz209 Qz1159 Qz18b3.
Import Qz136 Qzf0e Qz21f5 Qzda3 Qz1928 Qz1e2 Qzc7 Qz312 Qz9f8 Qz330a Qz330b Qz32ea Qz3151.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The caller tables stay linked through the preparation of a system child.
   The system call may still be running. *)
Theorem prepared_links input ctxt s0 k out sys s post lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
evaluate(preparation,s)=(None,post) ->lower<=clock post ->
opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->leaf_table_slot s msg 152 first ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell dir floor(bounded_reads area tx) ->
(forall ptr,gas_cell s msg 24=panSem.Word ptr ->aligned 3 ptr /\w2n sponge_frontier<=w2n ptr /\
forall nib,FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
caller_table_links s ->caller_table_links post.
Proof.
intros D start Out Sub Visit Prior Saved Prep Cut Layout Link Empty Input Warm Slot0 Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Group Scan Geometry Live.
pose proof(reached_trans _ _ _ _ _ _ Out Sub)as Sys.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(PrepSite:reached process_child_tail s preparation s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(RootPrep:reached Qz15.entry_call start preparation s)by exact(reached_trans _ _ _ _ _ _ Root PrepSite).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
assert(U:unpaired_releases_from Qz15.entry_call start(lower+1))
by(intros p x0 f args b ls sh C0 S A E B;exact(Prior p x0 f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words Qz15.entry_call start(lower+1))
by(intros tag x0 sp fp S B;exact(Saved tag x0 sp fp S ltac:(lia))).
assert(Step:forall finish:state 64 HostMemory.HostMemory,memaddrs finish=memaddrs s ->be finish=be s ->memory_globals post=memory_globals finish ->
caller_table_links finish ->caller_table_links post).
{ intros finish Domain Byte Eq L;destruct(evaluate_invariants _ _ _ _ Prep)as(Dp & _ & Bp & _).
exact(caller_table_links_data finish post Eq ltac:(now rewrite Dp,Domain) ltac:(now rewrite Bp,Byte) L). }
destruct(source_work_total statement_steps preparation s)as(work & W).
destruct(normal_preparation_mapped_trace s post work (proj1 Ms) Prep W)as[(Data & _)|(depth & finish & v & j & _ & Entry & Call & _ & Data & _ & _ & At)].
- exact(Step s eq_refl eq_refl Data Live).
- pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ PrepSite At))as Md.
pose proof(f_equal fst Entry:memory depth=memory s)as Mem.
pose proof(f_equal snd Entry:globals depth=globals s)as Gl.
pose proof Layout as(Record & Active & _).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:gas_cell depth child 112=panSem.Word msg)by(unfold gas_cell;now rewrite Mem).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
destruct Env as(_ & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(scalar_frame_access depth child 112 Md Record);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch false depth finish child msg te v (proj1 Md) Ev Dom K Te Zero Call)
as(dispatch & ended & val & Here & Frame & Eval & End).
pose proof(reached_trans _ _ _ _ _ _ At Here)as PrepDispatch.
pose proof(reached_trans _ _ _ _ _ _ PrepSite PrepDispatch)as Route.
pose proof(reached_trans _ _ _ _ _ _ Visit Route)as Site.
pose proof(path_mapped _ _ _ _ Ms Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Dt:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D1:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & BT & TF & FM & MF & FH & _).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold heap_ptr_at;rewrite G;exact Ptr.
- intros;now rewrite Dt. }
destruct(owned_catalog_heap_frame_within s dispatch hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first
(bounded_reads area tx) owns Cover Ms Group Scan Fr ltac:(now rewrite G) ltac:(now rewrite G))as(Own & Bound).
assert(Slot1:leaf_table_slot dispatch msg 152 first)
by(destruct Slot0 as(Dm & Cm);split;[now rewrite D1|unfold gas_cell in *;now rewrite Dt]).
assert(Args:system_recipient_inputs dispatch msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Dt).
assert(Handle:message_warm_handle dispatch child msg)by(unfold message_warm_handle,gas_cell in *;now rewrite G,Dt).
assert(Slot:leaf_table_slot dispatch child 112 msg)
by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Mc);apply(scalar_frame_access dispatch child _ Mc Record);
[lia|reflexivity|lia|reflexivity]. }
assert(Ord:dispatch_order dispatch(child+n2w 168)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M
(declaration_base _ _ _ D) U P RootPrep ltac:(lia) Layout At Entry Here).
rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
assert(Done:lower<=clock(snd(evaluate(dispatch_body,dispatch)))).
{ pose proof(reached_return_time _ _ _ _ PrepDispatch)as T;rewrite Prep in T;cbn[snd]in T;lia. }
assert(EvD:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(rewrite G;exact Active).
assert(KD:gas_cell dispatch child 112=panSem.Word msg)by exact(proj2 Slot).
assert(EndCut:lower<=clock ended)by(rewrite Eval in Done;exact Done).
assert(Before:withdrawal_catalog_before dispatch bs pl rows n bo arr tx log buf cell dir floor(w2n fence)).
{ destruct(read_ceiling dispatch bs pl rows n bo arr tx log buf cell dir floor _ Bound)
as(h1 & p1 & r1 & z1 & X1 & A1 & A2 & A3 & A4 & A5 & Rd & Ix).
exists h1,p1,r1,z1;do 6(split;[assumption|]);split.
- intros b k0 Q;pose proof(Rd b k0 Q);lia.
- intros it N1 R1 b k0 Q;pose proof(Ix it N1 R1 b k0 Q);lia. }
assert(DataD:memory_globals dispatch=memory_globals s)by(unfold memory_globals;now rewrite Dt,G).
destruct(history_dispatch_links_local input ctxt s0 k out sys dispatch ended val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first owns
D Out (reached_trans _ _ _ _ _ _ Sub Site) Sub Site Done Record EvD KD Args Handle Ord Order Base Front CellFit BufFit KeyEarly ArrEnd
Cover Own Before Slot1 Prior Saved Eval EndCut
ltac:(intros ptr Rd;unfold gas_cell in Rd;rewrite Dt in Rd;rewrite G;exact(Geometry ptr Rd))
(caller_table_links_data s dispatch DataD D1 Byte Live))as(Le & _).
destruct(evaluate_invariants _ _ _ _ Eval)as(De & _ & Be & _).
refine(Step ended _ _ _ Le).
+ now rewrite De,D1.
+ now rewrite Be,Byte.
+ rewrite Data;exact(f_equal memory_globals End:memory_globals(state_frame finish)=memory_globals(state_frame ended)).
Qed.

(* Starting a quiet system child keeps its message, its access tables, its
   operand height and its placed stack. *)
Theorem started_head_fields (x y head:state 64 HostMemory.HostMemory) child rec:
mapped x ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->startup_stack x child rec ->quiet_system_message x child ->
evaluate(start_call,x)=(None,y) ->state_frame head=state_frame y ->
driver_stack_placed head /\active_child head child /\
(forall i,i=16 \/i=112 \/i=168 \/i=176 ->gas_cell head child i=gas_cell x child i).
Proof.
intros Mx Fr Bottom Gap St Quiet Call Head.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Me:mapped en)by exact Mx.
pose proof(quiet_start_stack en z child rec ret Me Fr Gap St Quiet Body)as Sz.
assert(Eq:memory_globals head=memory_globals z).
{ change(memory_globals(state_frame head)=memory_globals z);rewrite Head,Ey;reflexivity. }
pose proof(startup_stack_data z head child rec Eq Sz)as Sh.
split;[exists child,rec;exact(conj Fr(conj Bottom(conj Gap Sh)))|split;[exact(proj1 Sh)|]].
intros i Slot;transitivity(gas_cell z child i);[unfold gas_cell;now rewrite(f_equal fst Eq:memory head=memory z)|].
change(gas_cell x child i)with(gas_cell en child i).
destruct Slot as[->|Slot];[exact(quiet_start_height en z child rec ret Me Fr Gap St Quiet Body)|].
exact(quiet_start_pointer i Slot en z child rec ret Me Fr Gap St Quiet Body).
Qed.
End Qz330c.

Module Qz330d.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz36b Qz352.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz4bb.
Import Qzb04 Qz3b0 Qz2bf Qz554.
Import Qzb03 Qza2.
Import option.
Import Qz92 Qz94.
Import Qzb9 Qz14a Qzc Qz175.
Import Qz174 Qz8b Qz135 Qza1 Qza2.
Import Qzb02 Qz177 Qz176 Qzba.
Import Qz200.
Import Qz374 Qz2e8.
Import Qzb04.
Import Qzda2.

Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Import Qz312 Qz99 Qz375 Qz376 Qzf7a Qzb05 Qzb03 Qzda3.
Import panSem panProps.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma returned_not_timeout (x:panSem.v 64):Some(panSem.Return x)<>Some(TimeOut:panSem.result 64).
Proof. discriminate. Qed.

(* Two returning runs that differ only in their clock return the same value. *)
Lemma same_run_value {F}(p:prog 64)(a b u v:state 64 F) x y:
b=set_clock(clock b)a ->
evaluate(p,a)=(Some(panSem.Return x),u) ->evaluate(p,b)=(Some(panSem.Return y),v) ->
x=y /\state_frame u=state_frame v /\locals u=locals v.
Proof.
intros Eq A B.
pose proof(evaluate_add_clock_eq p a (Some(panSem.Return x)) u (clock b) (conj A (returned_not_timeout x)))as A1.
pose proof(evaluate_add_clock_eq p b (Some(panSem.Return y)) v (clock a) (conj B (returned_not_timeout y)))as B1.
assert(Same:set_clock(clock b+clock a)b=set_clock(clock a+clock b)a)
by(rewrite Eq at 2;rewrite N.add_comm;destruct a;reflexivity).
rewrite Same,A1 in B1.
pose proof(f_equal fst B1)as Ex;pose proof(f_equal snd B1)as Est;cbn[fst snd]in Ex,Est;clear B1.
split;[injection Ex as Ex;exact Ex|].
split;[exact(f_equal state_frame Est)|exact(f_equal (@locals _ _) Est)].
Qed.

Lemma same_frame_entry {F}(s t:state 64 F) ls:
state_frame t=state_frame s ->
set_locals ls(dec_clock t)=set_clock(clock(set_locals ls(dec_clock t)))(set_locals ls(dec_clock s)).
Proof. intro E;destruct s,t;cbn in E |- *;injection E;intros;subst;reflexivity. Qed.

Definition index_tail:prog 64:=match function_body guestFn_precompile_index with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.

Definition index_reads:prog 64:=match index_tail with Seq _ p=>p|_=>panLang.Skip end.
Definition index_choice:prog 64:=match index_reads with Dec _ _ _ (Dec _ _ _ p)=>p|_=>panLang.Skip end.

Lemma index_first_guard {F}(s u:state 64 F)x:
evaluate(index_tail,s)=(Some(panSem.Return x),u) ->
(FLOOKUP(locals s)(strlit "z")=Some(ValWord(n2w 0)) /\x=ValWord(n2w 0)) \/
(FLOOKUP(locals s)(strlit "z")<>Some(ValWord(n2w 0)) /\evaluate(index_reads,s)=(Some(panSem.Return x),u)).
Proof.
intro E;change index_tail with(Seq(If(Cmp Equal(Var Local(strlit "z"))(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)index_reads)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;destruct(FLOOKUP(locals s)(strlit "z"))as[[[w]| | ]|]eqn:Z;try discriminate E.
cbn[word_cmp ValWord]in E.
destruct(classical_dec(w=n2w 0))as[->|Nz].
- left;split;[reflexivity|].
assert(T:bool_decide(n2w 0=n2w 0:>word 64)=true)by(apply bool_decide_spec;reflexivity).
rewrite T in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[|discriminate E].
pose proof(f_equal fst E)as Q;cbn[fst]in Q;injection Q as <-;reflexivity.
- right;split;[intro Q;injection Q as Q;exact(Nz Q)|].
assert(T:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
rewrite T in E;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E.
rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;exact E.
Qed.

Ltac index_step Hi Lo A:=
match type of A with
|context[evaluate(_,_)]=>first [rewrite fix_clock_evaluate in A|rewrite evaluate_eqn in A];cbn[evaluate_body eval extra.OPT_MMAP fst]in A
|context[FLOOKUP(locals _)(strlit "hi")]=>rewrite Hi in A;cbn[ValWord word_cmp negb fst]in A
|context[FLOOKUP(locals _)(strlit "lo")]=>rewrite Lo in A;cbn[ValWord word_cmp negb fst]in A
|context[bool_decide ?P]=>first
[match goal with Q:bool_decide P=_|-_=>rewrite Q in A end
|let Q:=fresh "Q" in destruct(bool_decide P)eqn:Q in A];cbn[negb fst]in A
|context[N.leb ?m ?n]=>let Q:=fresh "Q" in destruct(N.leb m n)eqn:Q in A;cbn[fst]in A
|context[option.OPTION_BIND]=>cbn[option.OPTION_BIND option.OPTION_MAP list.EVERY List.map List.fold_right wordLang.word_op Basics.compose ValWord andb]in A
end.
(* The final choice looks only at the two bytes. *)
Lemma index_choice_same {F}(s t u v:state 64 F) hi lo x y:
FLOOKUP(locals s)(strlit "hi")=Some hi ->FLOOKUP(locals s)(strlit "lo")=Some lo ->
FLOOKUP(locals t)(strlit "hi")=Some hi ->FLOOKUP(locals t)(strlit "lo")=Some lo ->
evaluate(index_choice,s)=(Some(panSem.Return x),u) ->evaluate(index_choice,t)=(Some(panSem.Return y),v) ->x=y.
Proof.
intros Hs Ls Ht Lt Rs Rt.
cbv [index_choice index_reads index_tail function_body guestFn_precompile_index body]in Rs,Rt.
pose proof(f_equal fst Rs)as A;pose proof(f_equal fst Rt)as B;clear Rs Rt.
destruct hi as[[hi]| | ];[|repeat index_step Hs Ls A;discriminate A ..].
destruct lo as[[lo]| | ].
all:repeat index_step Hs Ls A;try discriminate A.
all:repeat index_step Ht Lt B;try discriminate B.
all:cbv [ValWord]in A,B;try congruence.
Qed.

Lemma index_tail_value {F}(s t u v:state 64 F) addr z x y:
state_frame t=state_frame s ->
has_word s(strlit "addr")addr ->has_word t(strlit "addr")addr ->
FLOOKUP(locals s)(strlit "z")=Some z ->FLOOKUP(locals t)(strlit "z")=Some z ->
evaluate(index_tail,s)=(Some(panSem.Return x),u) ->evaluate(index_tail,t)=(Some(panSem.Return y),v) ->x=y.
Proof.
intros Eq As At Zs Zt Rs Rt.
assert(Me:memory t=memory s)by exact(f_equal (@memory _ _)Eq).
assert(Md:memaddrs t=memaddrs s)by exact(f_equal (@memaddrs _ _)Eq).
assert(Mb:be t=be s)by exact(f_equal (@be _ _)Eq).
unfold has_word in As,At.
cbv [index_tail function_body guestFn_precompile_index body]in Rs,Rt.
(* Both runs read the same bytes and take the same branches. *)
assert(ByteSame:forall c (s1 t1:state 64 F),state_frame s1=state_frame s ->state_frame t1=state_frame s ->
FLOOKUP(locals s1)(strlit "addr")=Some(ValWord addr) ->FLOOKUP(locals t1)(strlit "addr")=Some(ValWord addr) ->
eval t1(LoadByte(Op asm.Add[Var Local(strlit "addr");panLang.Const c]))=eval s1(LoadByte(Op asm.Add[Var Local(strlit "addr");panLang.Const c]))).
{ intros c s1 t1 E1 E2 L1 L2;cbn[eval extra.OPT_MMAP];rewrite L1,L2.
rewrite (eq_trans(f_equal (@memory _ _)E2)(eq_sym(f_equal (@memory _ _)E1)):memory t1=memory s1),
(eq_trans(f_equal (@memaddrs _ _)E2)(eq_sym(f_equal (@memaddrs _ _)E1)):memaddrs t1=memaddrs s1),
(eq_trans(f_equal (@be _ _)E2)(eq_sym(f_equal (@be _ _)E1)):be t1=be s1);reflexivity. }
destruct(index_first_guard s u x Rs)as[(Z0 & ->)|(Nz & Rs1)].
{ destruct(index_first_guard t v y Rt)as[(_ & ->)|(Nz & _)];[reflexivity|].
exfalso;apply Nz;rewrite Zt,<-Zs;exact Z0. }
destruct(index_first_guard t v y Rt)as[(Z0 & _)|(_ & Rt1)].
{ exfalso;apply Nz;rewrite Zs,<-Zt;exact Z0. }
destruct(returned_decl _ _ _ _ _ _ _ Rs1)as(hi & us & Hs & Rs2 & _).
destruct(returned_decl _ _ _ _ _ _ _ Rt1)as(hi' & ut & Ht & Rt2 & _).
rewrite(ByteSame _ s t eq_refl Eq As At),Hs in Ht;injection Ht as <-.
destruct(returned_decl _ _ _ _ _ _ _ Rs2)as(lo & ws & Ls & Rs3 & _).
destruct(returned_decl _ _ _ _ _ _ _ Rt2)as(lo' & wt & Lt & Rt3 & _).
rewrite(ByteSame _ (set_var(strlit "hi")hi s)(set_var(strlit "hi")hi t)eq_refl Eq
ltac:(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact As)
ltac:(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact At)),Ls in Lt;injection Lt as <-.
refine(index_choice_same _ _ _ _ hi lo x y _ _ _ _ Rs3 Rt3);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

(* The path of a returning start, keeping the value left in [done]. *)
Theorem frame_start_done {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists (entry z before last:state 64 F),state_frame entry=state_frame s /\code entry=guest_table /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\memory_globals before=memory_globals z /\FLOOKUP(locals before)(strlit "done")=Some v) \/
(exists err (handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception (strlit "EvmErr") err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err /\state_frame handler=state_frame z /\code handler=guest_table /\evaluate(startup_catch,handler)=(None,before))) /\
evaluate(startup_tail,before)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (err & z1 & V & B1 & ->);injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (done & last & V & B2 & ->);injection V as <-.
rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st) in B2 end.
cbn [evaluate_body extra.OPT_MMAP] in B2;unfold lookup_code in B2;cbn [set_var set_locals code] in B2.
assert(Fn:FLOOKUP guest_table(strlit "frame_prologue")=Some([],(prologue,One))) by (vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_ && _)%bool in B2;[|discriminate B2].
destruct(clock _=?0) in B2;[discriminate B2|].
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st) in B2 end.
destruct(evaluate(prologue,entry)) as [r z] eqn:Run in B2.
destruct r as [res|];[destruct res|];try discriminate B2.
all:try (lazymatch type of B2 with context[if bool_decide (?tag=strlit "EvmErr") then _ else _] => destruct(bool_decide(tag=strlit "EvmErr")) eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2] end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k) in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[left;exists v;split;[assumption|split;[reflexivity|cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]|auto]] ] end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st) in B2;change p with startup_catch in B2 end.
destruct(evaluate(startup_catch,handler)) as [[o|] before] eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _ (falls_through_sound startup_catch eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[right|auto]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
Qed.

(* One run answering zero settles every run on the same memory. *)
Lemma zero_index_miss {F}(s en u:state 64 F) addr:
state_frame en=state_frame s ->has_word en(strlit "addr")addr ->
evaluate(function_body guestFn_precompile_index,en)=(Some(panSem.Return(ValWord(n2w 0))),u) ->installed_index_miss s addr.
Proof.
intros Eq A Run entry last rv Eq1 A1 Run1.
pose proof(eq_trans Eq1(eq_sym Eq):state_frame entry=state_frame en)as Same.
destruct(scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ _ eq_refl)) Run)
as(args & pc & ls & sh & ret & w & fin & Args & Look & Call & Tail & _).
destruct(scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ _ eq_refl)) Run1)
as(args1 & pc1 & ls1 & sh1 & ret1 & w1 & fin1 & Args1 & Look1 & Call1 & Tail1 & _).
unfold has_word in A,A1.
cbn[extra.OPT_MMAP eval]in Args,Args1;rewrite A in Args;rewrite A1 in Args1.
cbn in Args,Args1;injection Args as <-;injection Args1 as <-.
assert(Ce:code entry=code en)by exact(f_equal (@code _ _)Same).
rewrite Ce,Look in Look1;injection Look1 as <- <- <-.
destruct(same_run_value pc _ _ _ _ _ _ (same_frame_entry en entry ls Same)Call Call1)as(<- & Post & _).
change(evaluate(index_tail,set_var(strlit "z")ret(set_locals(locals en)w))=(Some(panSem.Return(ValWord(n2w 0))),fin))in Tail.
change(evaluate(index_tail,set_var(strlit "z")ret(set_locals(locals entry)w1))=(Some(panSem.Return rv),fin1))in Tail1.
symmetry;refine(index_tail_value _ _ _ _ addr ret _ _ _ _ _ _ _ Tail Tail1).
- exact(eq_sym Post).
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A1.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

(* The selected precompile always makes the prologue answer one. *)
Lemma lookup_zero_miss {F}(s t:state 64 F) addr r:
mapped s ->has_word s(strlit "ca")addr ->evaluate(lookup_branch,s)=(r,t) ->
r=None \/r=Some(panSem.Return(ValWord(n2w 0))) ->installed_index_miss s addr.
Proof.
intros M Ca E Ok;unfold has_word in Ca.
destruct(scoped_call _ _ _ _ _ _ _ _ (match Ok with or_introl A=>or_introl A|or_intror B=>or_intror(ex_intro _ _ B)end) E)
as(args & pc & ls & sh & ret & w & fin & Args & Look & Call & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ca in Args;cbn in Args;injection Args as <-.
pose proof Look as Body;unfold lookup_code in Look;rewrite(proj1 M),index_declaration in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(evaluate(selected_index,set_var(strlit "pi")ret(set_locals(locals s)w))=(r,fin))in Tail.
change(evaluate(If(Cmp NotEqual(Var Local(strlit "pi"))(panLang.Const(n2w 0)))(Seq disabled_arm(panLang.Return(panLang.Const(n2w 1))))panLang.Skip,
set_var(strlit "pi")ret(set_locals(locals s)w))=(r,fin))in Tail.
assert(Pi:FLOOKUP(locals(set_var(strlit "pi")ret(set_locals(locals s)w)))(strlit "pi")=Some ret)
by(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=set_var(strlit "pi")ret(set_locals(locals s)w))in *.
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;rewrite Pi in Tail.
destruct ret as[[pi]| | ];try solve[injection Tail as <- _;destruct Ok as[Bad|Bad];discriminate Bad].
cbn[word_cmp ValWord]in Tail.
destruct(classical_dec(pi=n2w 0))as[->|Nz].
- refine(zero_index_miss s _ w addr _ _ Call);[reflexivity|].
exact eq_refl.
- exfalso.
assert(T:bool_decide(pi=n2w 0)=false)by(destruct(bool_decide(pi=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
rewrite T in Tail;change(negb(bool_decide((if negb false then n2w 1 else n2w 0)=n2w 0:>word 64)))with true in Tail;cbn iota in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(disabled_arm,next))as[[o|]q]eqn:Arm in Tail.
+ injection Tail as <- _;destruct Ok as[Bad|Bad];[discriminate Bad|injection Bad as ->].
exact(falls_through_sound disabled_arm eq_refl _ _ _ Arm).
+ rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail.
destruct(_<=?_)in Tail;injection Tail as <- _;destruct Ok as[Bad|Bad];discriminate Bad.
Qed.

Lemma dispatch_zero_miss {F}(s t:state 64 F) msg addr:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word addr ->
evaluate(prologue_dispatch,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->addr=n2w 0 \/installed_index_miss s addr.
Proof.
intros M Msg Ca E;destruct(classical_dec(addr=n2w 0))as[->|Nz];[now left|right].
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg)as Addr.
rewrite evaluate_eqn in E;cbn[prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out)as Bad;unfold Qzb.increment in Bad;rewrite Bad in E;discriminate E. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Ca)as Read;unfold Qzb.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with lookup_suffix in E;rewrite(evaluate_eqn(Seq a lookup_suffix))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with lookup_branch in E end.
destruct(evaluate(lookup_branch,entry))as[o u]eqn:P in E.
change(installed_index_miss entry addr).
refine(lookup_zero_miss entry u addr o M eq_refl P _).
destruct o as[o|];[right|now left].
pose proof(f_equal fst E)as Q;cbn[fst]in Q;exact Q.
Qed.

(* A system frame that has not been stopped by its own start is quiet. *)
Theorem open_start_quiet {F}(x y:state 64 F) child msg:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->
gas_cell x child 112=panSem.Word msg ->gas_cell x msg 136=panSem.Word(n2w 0) ->
evaluate(start_call,x)=(None,y) ->~done_word y ->quiet_system_message x child.
Proof.
intros Mx Ev Link Zero Call Open.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
assert(OpenZ:~done_word z)by(intro Dz;apply Open;exact(done_word_frame z y(f_equal (@memory_globals _)(f_equal state_frame Ey))Dz)).
destruct(frame_start_done _ _ _ (proj1 Mx:code(set_locals ls(dec_clock x))=guest_table) Body)
as(en & w & before & last & Same & Ce & Path & Tail & End).
destruct(startup_tail_choice _ _ _ Tail)as[Dl|(Done0 & Ml)].
{ exfalso;apply OpenZ;exact(done_word_frame last z End Dl). }
assert(OpenB:~done_word before)by(intro Db;apply OpenZ;exact(done_word_frame before z(eq_trans End Ml)Db)).
destruct Path as[(v & Pro & Mb & Dv)|(exn & handler & _ & Err & _ & Ch & Catch)].
2:{ exfalso;apply OpenB.
destruct(caught_handler_body handler before exn Ch Err Catch)as(err & l & u & rv & _ & _ & Hand & Res).
exact(done_word_frame u before(f_equal (@memory_globals F)Res)(stopped_has_done_word u(exception_marks_done _ _ _ Hand))). }
unfold has_word in Done0;rewrite Dv in Done0;injection Done0 as ->.
assert(Se:state_frame en=state_frame x)by exact Same.
assert(Me:memory en=memory x)by exact(f_equal (@memory _ _)Se).
assert(Ge:globals en=globals x)by exact(f_equal (@globals _ _)Se).
assert(V:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child))by(rewrite Ge;exact Ev).
assert(P:gas_cell en child 112=panSem.Word msg)by(unfold gas_cell;rewrite Me;exact Link).
destruct(prologue_domains en w child msg _ V P Pro ltac:(discriminate))as(D & A).
assert(T:gas_cell en msg 136=panSem.Word(n2w 0))by(unfold gas_cell;rewrite Me;exact Zero).
destruct(ordinary_prologue_dispatch en w child msg _ V D P A T Pro)as(q & Dispatch & _).
destruct(gas_cell x msg 104)as[addr]eqn:Ca.
exists msg,addr;split;[exact Link|split;[exact Zero|split;[exact Ca|]]].
assert(Map:mapped(prologue_entry en msg))by(change(mapped(state_frame en));rewrite Se;exact Mx).
assert(Z:gas_cell(prologue_entry en msg)msg 104=panSem.Word addr)by(change(memory en(msg+n2w 104)%w=panSem.Word addr);rewrite Me;exact Ca).
destruct(dispatch_zero_miss _ _ msg addr Map eq_refl Z Dispatch)as[->|Miss];[now left|right;left].
intros e l rv Fe Ae Re;exact(Miss e l rv(eq_trans Fe(eq_sym Se))Ae Re).
Qed.
End Qz330d.

Module Qz330e.
Import Qz14d4 Qzd6e Qz257 Qz4f8 Qz2d0 Qz9af Qzede Qz377 Qzecc Qz36b Qz198e Qz1966 Qz3147.
Import Qz2b82 Qz2b8e Qz2bc2 Qz194c Qz1962 Qz194e Qz19b9 Qz17e1 Qz2c8a Qzd8c Qz314a Qz3151 Qz315b.
Import Qze8c.
Import Qzdfe Qzd80.
Import Qz9f4.
Import Qz197.
Import Qz2c4 Qz34d.
Import Qza01.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz15 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz459 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb0 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1 Qzc81.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qz208.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze7d Qze7e Qze80 Qze81 Qze85 Qz350.
Import Qzdde Qzde0 Qze86 Qze89 Qze8a Qzd9b Qz349.
Import Qze9f Qzea2 Qz34c Qz9f5 Qz9f6 Qzddf.
Import Qzea3 Qzea4 Qzde7 Qze8f Qz3ba Qzde9 Qz79a Qz36b.
Import Qze92.
Import Qzece Qze9e Qzed0 Qz4f8 Qz876 Qze13.
Import Qzed1 Qzed2 Qz3bb Qze0d Qz258 Qzd9f.
Import Qzedb.
Import Qz1160 Qz175b Qz11ad Qzfc5.
Import Qz115f Qz115c Qz115d Qzef0 Qz873 Qz788.
Import Qz175a.
Import Qz15a0.
Import Qzedc.
Import Qz175c.
Import Qz1230 Qzf0e.
Import Qz175d Qz11be.
Import Qz175e.
Import Qz136 Qz324.
Import Qze8d.

Import Qzdea Qze94.

Import Qzede Qzedf Qzedd Qz312 Qzdaa Qzb05 Qzda3 Qzee6.
Import Qzf1e.
Import Qzf55 Qz175f Qzf15 Qz2d0 Qz377.
Import Qz1760 Qz11c1.
Import Qz1761 Qzfc2.
Import Qz1762.
Import extra.
Import option.
Import Qz6f Qzeb Qzec Qz27c Qz1d5.
Import Qz3c6 Qz255 Qz256.
Import Qz1579 Qzd8c Qzd7d Qz1585 Qz156e Qz150d Qz1564 Qzd77 Qz4b2 Qzc41 Qz1567.
Import Qz1583.
Import Qz1777 Qz1779 Qz1789.
Import Qz178a Qzd7c Qz19f.
Import Qz178b.
Import Qz1029 Qz9d Qz340 Qzd9e Qz12e4 Qz9c.
Import asm.
Import list.
Import alist.
Import Qzc46 Qz125c Qz12dc Qz376 Qzee5 Qz2e8 Qzda1 Qz362 Qz374 Qz361 Qzf7b Qz27d.
Import Qz1790 Qza0f.
Import Qze32 Qze6a Qze6d Qz1607 Qz17d9 Qz17da.
Import Qz17db Qz17dc Qz17e0.

Import Qz17e1.
Import Qz1153.
Import Qz5e2 Qz9d6.
Import Qz1154.
Import Qz114c.
Import Qz310 Qz33e.
Import Qz33f.
Import Qz341 Qz2e4.
Import Qz34f.
Import Qz8e Qz352 Qzb4 Qz353 Qzd7 Qz355 Qz4b0 Qzd5 Qz2e2.
Import Qz4b1 Qzd9 Qz1d9 Qz128.
Import Qzc0 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b8.
Import Qz4c7.
Import Qzb15.
Import Qzb16 Qz820 Qz7da.
Import Qzb17.

Import Qz13c7 Qz87e Qz87a.
Import Qz17e2.

Import Qz8a Qzb1 Qz99 Qzbf Qz2c0 Qzd6.
Import Qz344.
Import Qz345 Qz25e.
Import Qz137 Qz346.
Import Qz347 Qza2.
Import Qz311 Qz112.
Import Qz34a Qz171.
Import Qz86e.
Import Qz5dd Qz9ea Qz9eb Qz373 Qz4ae Qz86f Qz375.
Import Qz2d2.
Import Qz769 Qzddd Qzda6.
Import Qze0b.
Import Qz191.
Import Qz209 Qz2d3.
Import Qzf66 Qzea0.

Import Qz1da.
Import Qz17e3.
Import Qzd9c.
Import Qza8 Qzf9.
Import Qz1eb Qzfc Qz116.
Import Qz4b7.
Import Qz9cf Qz9d1.
Import Qz9dc Qz9e3 Qz5dc.
Import Qze8b Qz9d7 Qzde5 Qzde6.
Import Qzb12 Qz9e7.
Import Qzde4.
Import Qzf1f Qz9e9.

Import Qzcfc.
Import Qza03 Qzcf4.
Import Qzafd Qzd03.
Import Qz9e8.
Import Qzd07 Qzd04.
Import Qz17e4 Qzd19 Qzd20 Qz17e5 Qz17e6 Qz17e7 Qzd13.
Import Qzcbc Qz7a6.
Import Qzcff Qzcfe Qz5d1 Qzcac.
Import Qzd01 Qz9f8 Qz8a5 Qzaff.
Import Qzd1b.
Import Qz2115 Qzb05 Qz96 Qz9d Qz9c Qzc4 Qz2c8a Qz3145 Qz3bb Qzedd Qz17e8.
Import Qz17e9.
Import Qzea1.
Import Qz50d Qz22 Qzd2.
Import Qz86b Qz86d Qz86c.
Import Qz7d6 Qz5ed Qz7d9.
Import Qz5ec.
Import ffi.
Import Qz33b.
Import Qzd9d Qze87.
Import Qze88.
Import Qz89f Qz9ab Qz9ad Qz9ae.
Import Qz818.
Import Qzaf9.
Import Qzafa.
Import Qzafc.
Import Qz9cd Qz989.
Import Qzb01 Qz9db.
Import Qzb13 Qzb14 Qz5f7.
Import Qz508 Qz641 Qz1df Qzb00.
Import Qz795 Qz5ca.
Import Qzb1a.
Import Qzd05 Qzcf3.
Import Qze7f.
Import Qz8e7.
Import Qz381 Qzff Qz9a Qz2e9 Qz382 Qzed.

Import Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6.
Import Qz343 Qz250.
Import Qz3de.
Import Qz3ab Qz3b2 Qzb2 Qzc.
Import Qz3df.
Import Qz3e0 Qz3e1.
Import Qz163 Qz76 Qz3e3 Qz3d6 Qz32d.
Import Qz3e4 Qzf0.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz45d Qz428 Qz45c Qz45a.
Import Qz307 Qz308.
Import Qz463 Qz309 Qz30a.
Import Qz465 Qz464.
Import Qz30b Qz30d Qz30e.
Import Qz5ce Qz5da Qz5d8 Qz5cf Qz5cc.
Import Qz5ef.
Import Qz79e Qz7a0.

Import Qz506 Qz1ee Qz3d4.
Import Qz507 Qz1f2 Qzc1 Qzc8.
Import Qz1f0 Qz1f4 Qz3cd.
Import Qz50b Qz50c Qz423.
Import Qz50e.

Import Qzd14.
Import Qzcf7.
Import Qzd15.
Import Qz19b Qz7b2.
Import Qz7d8.

Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz1c0 Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz51e.
Import Qz5bf Qz55b.
Import Qz7f4 Qz7f5.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b.
Import Qz81c Qz19a.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c.


Import Qz9a7.
Import Qzd76.
Import Qzd7e.
Import Qzdfb Qzd22 Qzd2e Qzd2d.
Import Qzcf2 Qzcf5.
Import Qzcf6.

Import Qz30c Qz17ed Qz17ec.
Import words alignment.
Import SourceSemantics Parameters.
Import Qzd80 Qz1cdf Qz20f7 Qz1f5c Qzd77 Qz12c Qz1ef8 Qze7e Qz150d Qz50f Qz248 Qze0d Qzd6c Qz1314 Qz1813 Qz130e Qz2e75 Qz311a Qz30f0 Qz3122 Qze7d Qz819 Qza12 Qz9c3 Qza01 Qze80 Qze81 Qzdfe Qz145a Qzd7c Qzc46.
Import Qz1cd5.
Import Qz7ca.
Import Qzf Qzd Qz1d0 Qz257 Qzb.
Import Qz15 Qz1e.
Import Qz1e3 Qz509 Qz351 Qz1a0.
Import Qz2ef Qz26 Qz848.
Import Qz45f Qz45e Qz9fa.
Import Qza0.
Import Qzd02.
Import Qz89e.
Import Qzd78.
Import Qzd7f.
Import Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qzafb Qzd0e Qz9cc.
Import Qzdfc Qze7b.
Import Qze85 Qz350.
Import finite_map alist.
Import panSem.
Import Qzf Qzd Qz1d0.
Import panProps.
Import Qz15.
Import Qz1d6 Qzb.
Import Qz351.

Import Qz509.
Import Qzd14 Qza01.
Import Qz350.
Import Qz9cb Qz9ab.
Import Qzd7f Qzd02 Qza14 Qzcf7 Qzafb.
Import Qz9cc.
Import Qzdfc.
Import Qze0f.
Import Qz822.
Import Qz9aa.
Import Qze79 Qzd0f.
Import Qz30c Qz17ed Qz3121 Qz3123.
Import Qz17f0 Qz1f0d Qz17ee Qz3125.
Import Qzd80 Qz1f0b Qz1cdf Qz1f5c Qze8c Qz12c Qze9e Qzea3 Qze0d Qzed1 Qz1bd Qz1e Qz2c4 Qz3ba Qz9f5 Qzdde Qz2ef Qz36b Qze8f Qz79a Qz1d0 Qza0 Qza1 Qz3124 Qz3126 Qzd8c Qz34c Qz1e3 Qzf Qz1a0 Qzdfe Qzc46.
Import Base.
Import Qz45f Qz3126 Qz312e Qz876.
Import Qz1cdf Qz2e3 Qze8c Qzd77 Qzdaa Qz12c Qze9e Qz45e Qze0d Qzed1 Qz1d1 Qz5dd Qze13 Qz324 Qz9f5 Qzdde Qz1dd Qz130e Qz34c Qza12 Qza01 Qz209 Qz9b.
Import Qzb Qz9c Qzc4 Qz9d Qzeb Qz6f Qz3bb Qzed0 Qz4f8 Qz36b Qza14 Qz3124 Qzdfe Qz341 Qz3ba Qzea3 Qze8f Qz340 Qzedd Qz312f Qz3130 Qz3131 Qz3137.
Import Qzd80 Qz1f0b Qz1f5c Qzd Qz96 Qz2d0 Qzd9f Qz26 Qzede Qz377 Qzee6 Qz1e Qz2c4 Qzdfd Qz2ef Qz7ca Qz2657 Qzda3 Qzeb1 Qz1d0 Qza0 Qz3127 Qzd8c Qz264b Qz312 Qz1e3 Qzf Qz15 Qzee5 Qz1a0 Qzc46.
Import HostMemory.
Import pan_commonProps.
Import Qz1f0b Qz1f5c Qz1990 Qz1f73 Qzd77 Qz12c Qz36a Qzd9f Qzd6c Qze13 Qz2df Qz7ca Qzda3 Qz2e75 Qz30e2 Qz313b Qzd8c Qz782 Qz1966 Qz819 Qza12 Qzc46.
Import Qz822 Qz1e Qz341 Qzc41 Qz3138 Qz313c.
Import Qza0 Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Import Qz3141 Qz3142 Qz3143.
Import Qz2115 Qzb05 Qz96 Qz9d Qz9c Qzc4 Qz3145 Qz3bb Qzedd Qz17e8 Qz17ed.
Import Qzcf0 Qzf1f Qz17e9 Qz136 Qz2c8a Qz1928 Qzf0e Qz18b3 Qz3075 Qz3073 Qz17e2 Qz116e Qz1230 Qz315d Qz2c87 Qz15ab Qzecc Qz318c Qz32e4 Qz32ea Qz330c.
Import Qzf7a Qz330d.
Import panSem.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* What a system call needs at its entry: the decoded payload catalog and
   the witness cache left by the earlier work. *)
Definition system_entry_ready (start sys:state 64 HostMemory.HostMemory):=
exists bo arr pl rows n bs cell,prior_withdrawal_catalog sys bo arr pl rows n bs cell /\entry_cache start sys bs arr /\
w2n bs+80<=w2n(block_key_address bs) /\w2n cell+8<=w2n bs /\
(forall b pl0,reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl0 ->pl0=pl).

(* As in RootDriverStartFrame, with the clock of the launch. *)
Theorem driver_startup_clock_exact {F}(start en:state 64 F):code start=guest_table ->
reached Qz15.entry_call start driver_body en ->
exists x y,reached Qz15.entry_call start process_launch_tail x /\evaluate(start_call,x)=(None,y) /\
state_frame en=state_frame y /\clock en<=clock x /\clock en<=clock y.
Proof.
intros Code R;destruct driver_origins_checked as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P Qz15.entry_call start en driver_body Code eq_refl eq_refl R eq_refl) as(p & u & At & Edge & [Bad|(f & args & ls & rt & N & Call & Enter & ->)]);[discriminate Bad|].
unfold driver_named in N;apply bool_decide_spec in N;subst f.
assert(I:invokes_driver p=true).
{ destruct p;cbn [calls_here] in Call;try contradiction;destruct Call as[-> _];reflexivity. }
destruct(reached_incoming _ _ _ D1 P1 Qz15.entry_call start u p Code eq_refl eq_refl At I) as(q & v & Prev & Link & [T|(f & a & l & sh & Bad & _) ]);[|discriminate Bad].
apply driver_tail_exact in T;subst q.
assert(S:u=v).
{ unfold driver_tail in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(reached_incoming _ _ _ D2 P2 Qz15.entry_call start v driver_tail Code eq_refl eq_refl Prev eq_refl) as(q & x & Init & Before & [T|(f & a & l & sh & Bad & _) ]);[|discriminate Bad].
apply start_tail_exact in T;subst q;unfold process_launch_tail in Before;inversion Before;subst.
exists x,v;split;[exact Init|split;[assumption|split;[reflexivity|]]].
match goal with E:evaluate(start_call,x)=(None,v) |- _=>pose proof(evaluate_clock _ _ _ _ E) end.
change(clock v-1<=clock x /\clock v-1<=clock v);lia.
Qed.

Theorem driver_startup_clock {F}(start en:state 64 F):code start=guest_table ->
reached Qz15.entry_call start driver_body en ->
exists x y,reached Qz15.entry_call start process_launch_tail x /\evaluate(start_call,x)=(None,y) /\
state_frame en=state_frame y /\clock en<=clock x.
Proof.
intros Code R;destruct(driver_startup_clock_exact start en Code R)as(x & y & A & B & E & T & _).
exists x,y;exact(conj A(conj B(conj E T))).
Qed.

(* The owned tables with a reserved packet, and the bound on the catalog reads,
   at a driver head started by a system call. *)
Definition system_head_scan (p head:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell msg fence first area:=
exists dir floor packet stop,
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n(block_key_address bs)+64<=w2n arr+128 /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
message_tables_owning head bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
withdrawal_catalog_within head bs pl rows n bo arr tx log buf cell dir floor(bounded_reads area tx) /\txh_keep p head tx.

Lemma unbounded_read_seed (s:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->history_read_seed s(bounded_reads(fun _ _=>True)).
Proof.
intros Cat hp dir Ptr Name;destruct(heap_read_seed s bo arr pl rows n bs cell Cat hp dir Ptr Name)as(h & ps & rs & zs & D & Read & Idx & Lists).
assert(Ext:forall p k,heap_reads hp p k ->bounded_reads(fun _ _=>True)hp p k)by(intros b k H;split;[exact H|exact Logic.I]).
exists h,ps,rs,zs;refine(conj D(conj _ (conj _ _))).
- intros b k J;exact(Ext b k(Read b k J)).
- intros ix N R b k J;exact(Ext b k(Idx ix N R b k J)).
- intros ad J k;exact(resident_list_enlarge s _ _ ad _ _ Ext (Lists ad J k)).
Qed.

(* The whole layout of a driver head started by a system call. *)
(* The fields of a started system child and of its message. The caller tables
   are linked once the block lookup index is linked at the system entry. *)
Definition system_head_fields (start sys head:state 64 HostMemory.HostMemory) child msg bs:=
driver_stack_placed head /\active_child head child /\gas_cell head child 112=Word msg /\gas_cell head child 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell head msg 32=Word ptr) /\child_message_links head child msg /\
(linked_block_index sys bs ->
(exists b pl0,reached Qz15.entry_call start beacon_call_site b /\has_word b(strlit "pl")pl0) ->caller_table_links head).
Definition system_head_layout (start sys p head:state 64 HostMemory.HostMemory) child msg:=
exists bo arr pl rows n bs cell tx log buf fence first world item te tab ak,
let owns:=cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
prior_withdrawal_catalog sys bo arr pl rows n bs cell /\
(forall b pl0,reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl0 ->pl0=pl) /\
storage_key_order bs tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
sys_child_facts p msg bs te tab ak /\opened_child_layout p child /\gas_cell p child 112=Word msg /\
child_message_links p child msg /\
witness_cache_after_workspaces start world /\live_cache sys world item /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\cache_record_gaps bs tx msg item /\
message_tables_owning head bs tx msg fence first owns /\witness_storage_cache head tx world item /\cache_placed head world bs /\
message_warm_order head msg /\
(forall area,history_read_seed sys(bounded_reads area) ->system_head_scan p head bs pl rows n bo arr tx log buf cell msg fence first area) /\
system_head_fields start sys head child msg bs /\
exists address,launch_rollback_seed head tx log address /\
(root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head)ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head)((ev,rec)::tail)).

(* Every driver head is started by a creation, an invocation, or a system
   call; in the last case its whole layout follows from the facts at the
   entry of that call. Nothing here has to return. *)
Theorem system_head_prefix_exact input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->lower<=clock head ->
exists x y p child msg,reached Qz15.entry_call start process_launch_tail x /\evaluate(start_call,x)=(None,y) /\
state_frame head=state_frame y /\reached Qz15.entry_call start process_child_tail p /\lower<=clock x /\lower<=clock y /\
(created_launch start x p msg \/
ordinary_launch start x p msg \/
(exists sys sc,reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys /\
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route sc /\has_word sc(strlit "m")msg /\
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail p /\lower<=clock sys /\
(system_entry_ready start sys ->~done_word head ->active_child x child /\quiet_system_message x child /\
system_head_layout start sys p head child msg))).
Proof.
intros D start U P At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(driver_startup_clock_exact start head(proj1 M)At)as(x & y & Rx & Run & Eq & Tx & Ty).
destruct(prefix_cache_open_exact input ctxt s0 k x lower D U P Rx)
as(p & s & o & child & t & msg & Rp & Prep & Txs & (z & Store & Same & (snap & Snap)) & Ro & Msg & Ep & Cases).
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
exists x,y,p,child,msg;split;[exact Rx|split;[exact Run|split;[exact Eq|split;[exact Rp|split;[lia|split;[lia|]]]]]].
destruct Cases as[C|[I|(sc & Rc & Mc & Tpc & ScP & Lay)]];[now left|now(right;left)|right;right].
destruct(initialized_system_three_rows input ctxt s0 k sc lower D Rc ltac:(lia) U P)as(sys & ready & Rs & Rr & Fr & _).
pose proof(reached_trans _ _ _ _ _ _ Rr(route_reaches _ _ _ _ _ Fr))as Rsc.
pose proof(reached_trans _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(path_clock_bound _ _ _ _ Child)as Tps.
exists sys,sc;split;[exact Rs|split;[exact Rsc|split;[exact Mc|split;[exact Child|split;[lia|]]]]].
intros(bo & arr & pl & rows & n & bs & cell & Cat & Cache & Lo & CellFit & Paid)Open.
assert(Tt:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia) Tt bs pl rows n bo arr cell Cat Cache Lo)
as(fence & first & te & tab & ak & Facts & TabLow & TabGap & Layout & _ & Link & Handle & Links & tx & log & buf & EndTx & J & KB &
world & item & Work & Origin & Cached & Pl & Gap & Group & Gaps & Prefix & KeepP & To24 & Packet & FirstEq & TsSc & Rollback & LinksOpen).
pose proof(proj1(proj1 Cat))as Bs.
pose proof(proj1 Work)as Low.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab0 & _ & _ & _ & _ & Eq0 & End & _).
unfold gas_cell in Slot;rewrite Eq0 in Slot;injection Slot as ->.
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n sponge_frontier)_ ltac:(vm_compute;discriminate) Low).
destruct(prepared_launch_cache input ctxt s0 k sys p s z x snap lower child bs pl rows n bo arr tx log buf msg te fence first world item (n2w 0)
D Rs Child U P Prep ltac:(lia) Store Same Snap Rx Layout Link (proj1 Facts)
(proj2(proj2(proj2(proj2(proj2 Facts))))) Handle Group (conj Lo EndTx) ltac:(lia) Bs Work Cached Pl
(fun b len Seg=>proj1(Gap b len Seg))
(Prefix (n2w 0) ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia)))as(Own & Cx & Px).
assert(U1:unpaired_releases_from Qz15.entry_call start(lower+1))
by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P1:saved_pair_words Qz15.entry_call start(lower+1))
by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
assert(ActiveQuiet:active_child x child /\quiet_system_message x child).
{ destruct(system_output_ancestor start sys (function_body guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out & Out & To).
destruct(prefix_system_wrapper_target input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg
D Out To U P Rsc ltac:(lia) Mc Cat CellFit)as(target & Name & TLow & THigh & Field & Word).
destruct(prefix_system_startup_fields_lt input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first
D Rs Child U P ltac:(lia) Layout Link (proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts))))) Group (conj Lo EndTx) ltac:(lia) Handle Prep)
as(Ks & Flag & Choice & Preserve).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Layout as(Rec & Ev & rec & Cur & RecGap).
assert(PrepSite:reached Qz15.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(preparation_record_bounds input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1 & Cur1 & Bottom & Top).
rewrite Cur in Cur1;injection Cur1 as <-.
pose proof(normal_preparation_keys p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(normal_preparation_keys p s(proj1 Mp)Prep(strlit "ev")(or_introl eq_refl))as KeyEv;rewrite Ev in KeyEv.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(gas_addr(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply gas_address_eval;rewrite Gz;exact Key).
destruct(stored_word _ _ _ _ _ _ Ea (Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap)) Store)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Gs).
pose proof Rec as(_ & RTop & _);change scratchEnd with 2965299200 in RTop.
pose proof(proj1(proj1 Facts))as MsgFit.
change scratchStart with 2952790016 in *.
split;[unfold active_child;rewrite Gs,Gz;exact KeyEv|].
apply(open_start_quiet x y child msg(path_mapped _ _ _ _ M Rx)).
- rewrite Gs,Gz;exact KeyEv.
- transitivity(gas_cell s child 112);[|exact Ks].
unfold gas_cell;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- transitivity(gas_cell s msg 136);[|exact Flag].
unfold gas_cell;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- exact Run.
- intro Dy;apply Open;refine(done_word_frame y head _ Dy);change(memory_globals(state_frame head)=memory_globals y);rewrite Eq;reflexivity. }
destruct ActiveQuiet as(Active & Quiet);split;[exact Active|split;[exact Quiet|]].
destruct(quiet_head_storage input ctxt s0 k lower x y head child bs pl rows n bo arr tx log buf msg fence first world item
D U1 P1 Rx ltac:(lia) Active Own Quiet Px Cx Run Eq Base (conj Lo EndTx) Gaps
(fun b len Seg=>proj1(proj2(Gap b len Seg))))as(Gh & Ch & Ph & Storage).
pose proof Group as(hpG & ? & ? & ? & HpG & _ & MaxG & BTG & TFG & FMG & MFG & FHG & _).
change(w2n hpG<=scratchStart)in MaxG.
pose proof(started_head_low input ctxt s0 k lower x y head child D U1 P1 Rx ltac:(lia)Active Quiet Run Eq)as HeadLow.
assert(StoreLow:forall a,w2n a+8<=scratchStart ->memory x a=memory s a).
{ assert(PrepSite:reached Qz15.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(preparation_record_bounds input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec & Cur & Bottom & Top).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof(normal_preparation_keys p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(gas_addr(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply gas_address_eval;rewrite Gz;exact Key).
destruct(stored_word _ _ _ _ _ _ Ea (Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap)) Store)as(_ & _ & Keep).
intros a L;rewrite Keep,Mz;[reflexivity|intro Bad;subst a;rewrite frame_slot_offset in L by lia;lia]. }
assert(WarmHead:message_warm_order head msg).
{ pose proof Facts as(Env & (_ & S152) & (_ & S160) & E1 & E2 & Inputs).
destruct(aa_truncate_at p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tab Group S152 E1)as(h1 & a1 & H1 & Ta & A1 & Small).
destruct(ak_truncate_at p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ak Group S160 E2)as(h2 & a2 & H2 & Tz & A2).
destruct(prep_prefix_access_tables_lt 152(or_introl eq_refl)input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first h1 a1
D Rs Child U P ltac:(lia) Layout Link Env Inputs Group (conj Lo EndTx) ltac:(lia) Handle Ta ltac:(rewrite A1;exact S152) H1 (fun _=>Small) Prep)
as(_ & _ & _ & _ & _ & _ & _ & Keep1 & _).
destruct(prep_prefix_access_tables_lt 160(or_intror eq_refl)input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first h2 a2
D Rs Child U P ltac:(lia) Layout Link Env Inputs Group (conj Lo EndTx) ltac:(lia) Handle Tz ltac:(rewrite A2;exact S160) H2 ltac:(intros F;discriminate F) Prep)
as(_ & _ & _ & _ & _ & _ & _ & Keep2 & _).
rewrite A1 in Keep1;rewrite A2 in Keep2.
assert(Cell:forall i,i<=168 ->memory head(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Fit;assert(B:w2n(msg+n2w i)%w+8<=scratchStart)
by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in MaxG;lia);lia).
rewrite HeadLow,StoreLow by exact B;reflexivity. }
unfold message_warm_order,load_table;rewrite !Cell by lia;unfold gas_cell in Keep1,Keep2;rewrite Keep1,Keep2.
exact(conj TabLow TabGap). }
assert(ScanHead:forall area,history_read_seed sys(bounded_reads area) ->system_head_scan p head bs pl rows n bo arr tx log buf cell msg fence first area).
{ intros area Seed;subst first.
destruct(system_output_ancestor start sys (function_body guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out & Out & To).
destruct(prefix_reads_wrapper input ctxt s0 k out sys sc lower bs pl rows n bo arr cell(bounded_reads area)Seed
D Out To U P Rsc ltac:(lia) Cat CellFit)
as(tx1 & log1 & buf1 & dir & floor & J1 & KB1 & Front & _ & ArrFloor & ArrBuf & _ & BufFit & KeyEarly & (? & ? & ? & _ & _ & _ & _ & _ & _ & Ts1 & _) & Scan).
rewrite J in J1;injection J1 as <-;rewrite KB in KB1;injection KB1 as <-;rewrite TsSc in Ts1;injection Ts1 as <-.
destruct(Packet dir floor(bounded_reads area tx)Scan)as(packet & stop & PLow & PSpan & Gp & Sp).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab b len ->owns b len)by(intros b len O;now left).
destruct(prepared_launch_reads input ctxt s0 k out sys p s z x snap lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence tab area owns
D Out To Child U P Prep ltac:(lia) Store Same Snap Rx Layout Link (proj1 Facts)
(proj2(proj2(proj2(proj2(proj2 Facts))))) Handle (proj1(proj2 Facts)) (conj Lo EndTx) ltac:(lia) Front CellFit BufFit KeyEarly ltac:(lia)
Cover Gp Sp)as(Gx & Sx & Tx0).
destruct(started_head_reads input ctxt s0 k lower x y head child bs pl rows n bo arr tx log buf cell dir floor msg fence tab(bounded_reads area tx)owns
D U1 P1 Rx ltac:(lia) Active Quiet Run Eq Cover Gx Sx)as(Gy & Sy & _).
exists dir,floor,packet,stop;split;[exact ArrFloor|split;[exact ArrBuf|split;[exact BufFit|split;[exact KeyEarly|split;[exact PLow|split;[exact PSpan|]]]]]].
split;[exact Gy|split;[exact Sy|]].
intros a Ha;rewrite <-(Tx0 a Ha);apply HeadLow.
destruct Ha as[In|Hd].
- destruct In as(_ & In);lia.
- exact(proj1(header_msg_layout p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab owns a Cover Gp Hd)). }
assert(SeedHead:exists address,launch_rollback_seed head tx log address).
{ destruct(system_output_ancestor start sys (function_body guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out & Out & To).
destruct(prefix_rollback_wrapper input ctxt s0 k out sys sc lower bs pl rows n bo arr cell D Out To U P Rsc ltac:(lia) Cat CellFit)
as(tx1 & log1 & address & J1 & Ts1 & Old).
rewrite J in J1;injection J1 as <-;rewrite TsSc in Ts1;injection Ts1 as <-.
pose proof(Rollback address Old)as Fields0;pose proof Fields0 as(_ & _ & Z0 & J0 & C0 & _).
destruct(ScanHead _ (unbounded_read_seed sys bo arr pl rows n bs cell Cat))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TxKeep).
exists address.
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
refine(seed_from_after p p head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ address (fun _ _ O=>O) Group
(message_group_block_rows p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ (fun _ _ O=>O) Group)
Fields0 (fun _ _=>eq_refl) TxKeep _ _).
- rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2 Mp);reflexivity.
- pose proof(path_mapped _ _ _ _ M Rx)as Mx.
destruct(initialized_launch_record input ctxt s0 k lower x child D U1 P1 Rx ltac:(lia)Active)as(rec & Fr1 & Cur & Floor & Bound).
assert(Empty:empty_word x)by exact(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty")D Rx ltac:(cbn;auto)).
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite<-(proj2 Mx);apply(scalar_frame_access x child _ Mx Fr1);[lia|reflexivity|lia|reflexivity]).
assert(GlX:globals x=globals s)by(destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Gs);rewrite Gs;exact(f_equal snd Same)).
assert(Key:forall key,start_key_check key=true ->FLOOKUP(globals head)key=FLOOKUP(globals s)key).
{ intros key Ok;change(FLOOKUP(globals(state_frame head))key=FLOOKUP(globals s)key);rewrite Eq,<-GlX.
exact(launch_start_key x y child rec key Mx Active Cur Floor Bound Cells Empty Quiet Ok Run). }
destruct journal_globals_fixed as((_ & Fj) & (_ & Fc)).
split;[|split].
+ rewrite Key by(vm_compute;reflexivity);rewrite(preparation_keeps_count p s child msg te Mp Layout Link (proj1 Facts) Prep);exact Z0.
+ rewrite Key by(vm_compute;reflexivity).
rewrite(run_keeps_key _ _ Fj (_,p)(proj1 Mp)(eq_refl:keeps_key(strlit "journal")after_init_name preparation=true) _ _ Prep);exact J0.
+ rewrite Key by(vm_compute;reflexivity).
rewrite(run_keeps_key _ _ Fc (_,p)(proj1 Mp)(eq_refl:keeps_key(strlit "journal_cap")after_init_name preparation=true) _ _ Prep);exact C0. }
assert(Fields:system_head_fields start sys head child msg bs).
{ pose proof Facts as(Env & (_ & S152) & (_ & S160) & E1 & E2 & Inputs).
pose proof Layout as(Fr1 & _ & rec & Cur & Top).
pose proof(path_mapped _ _ _ _ M Rp)as Mp;pose proof(path_mapped _ _ _ _ M Rx)as Mx;pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(PrepSite:reached Qz15.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(preparation_record_bounds input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1 & Cur1 & Bottom & RecFit).
rewrite Cur in Cur1;injection Cur1 as <-.
pose proof(normal_preparation_keys p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
assert(GlX:globals x=globals s)by(destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Gs);rewrite Gs;exact(f_equal snd Same)).
assert(KeepX:forall addr,addr<>(rec+n2w 24)%w ->memory x addr=memory s addr).
{ pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(gas_addr(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply gas_address_eval;rewrite Gz;exact Key).
destruct(stored_word _ _ _ _ _ _ Ea (Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap)) Store)as(_ & _ & Keep).
intros a L;rewrite Keep,Mz;[reflexivity|exact L]. }
subst first.
destruct(opened_empty_child_rows p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab ak child Group Fr1 Links
S152 S160 E1 E2 TabGap)as(hopen & a & storage & RowsP & La & Lb).
destruct(prefix_child_access_rows_lt input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab hopen a storage
D Rs Child U P ltac:(lia) Layout Link Env Inputs Group (conj Lo EndTx) ltac:(lia) Handle RowsP Links La Lb Prep)as(PStack & _).
destruct(initialized_preparation_stack input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))
as(ev0 & rec0 & _ & _ & _ & E0p & _ & _ & PlacedP).
unfold active_child in E0p;rewrite(proj1(proj2 Layout))in E0p;injection E0p as <-.
pose proof(snapshot_placed_stack s x child rec (PStack PlacedP) Fr1 Top GlX KeepX)as PlacedX.
assert(EmptyX:empty_word x)by exact(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty")D Rx ltac:(cbn;auto)).
assert(CurX:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by(rewrite GlX;exact Key).
assert(StackX:startup_stack x child rec)by exact(conj Active(conj CurX(conj EmptyX PlacedX))).
destruct(started_head_fields x y head child rec Mx Fr1 Bottom Top StackX Quiet Run Eq)as(PlacedH & ActiveH & ChildKeep).
destruct(prefix_system_message_words input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab
D Rs Child U P ltac:(lia) Layout Link Env Inputs Group (conj Lo EndTx) ltac:(lia) Handle Prep Links)as(HeightS & To32 & LinksS).
destruct(prefix_system_startup_fields_lt input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence tab
D Rs Child U P ltac:(lia) Layout Link Env Inputs Group (conj Lo EndTx) ltac:(lia) Handle Prep)as(MsgS & _).
pose proof(proj1(proj2 Fr1))as RTop;change scratchEnd with 2965299200 in RTop.
change scratchStart with 2952790016 in *.
assert(ChildCell:forall i,i=16 \/i=112 \/i=168 \/i=176 ->gas_cell head child i=gas_cell s child i).
{ intros i Slot;rewrite(ChildKeep i Slot);unfold gas_cell;apply KeepX;intro Bad;apply(f_equal w2n)in Bad.
rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(MsgCell:forall i,i<=168 ->gas_cell head msg i=gas_cell s msg i).
{ intros i Fit;assert(B:w2n(msg+n2w i)%w+8<=2952790016)
by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold gas_cell;rewrite HeadLow,StoreLow by exact B;reflexivity. }
split;[exact PlacedH|split;[exact ActiveH|split;[rewrite ChildCell by lia;exact MsgS|split;[rewrite ChildCell by lia;exact HeightS|split]]]].
{ destruct Inputs as(ptr & Low32 & High32 & _ & Field & _);exists ptr;split;[exact Low32|split;[exact High32|]].
rewrite MsgCell,To32 by lia;exact Field. }
split.
{ unfold gas_cell in ChildCell,MsgCell;unfold child_message_links,load_table in LinksS|-*.
rewrite !ChildCell by lia;rewrite !MsgCell by lia;exact LinksS. }
intros Index (b & pl0 & Beacon & Pl0).
destruct(system_output_ancestor start sys (function_body guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out & Out & To).
pose proof(LinksOpen(prefix_links_wrapper input ctxt s0 k out sys sc lower bs pl rows n bo arr cell
D Out To U P Rsc ltac:(lia) Cat CellFit Index (ex_intro _ b (ex_intro _ pl0 (conj Beacon Pl0)))))as LinksP.
destruct(prefix_system_wrapper_target input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg
D Out To U P Rsc ltac:(lia) Mc Cat CellFit)as(target & Name & _ & _ & Field & _).
destruct(prefix_reads_wrapper input ctxt s0 k out sys sc lower bs pl rows n bo arr cell(bounded_reads(fun _ _=>True))(unbounded_read_seed sys bo arr pl rows n bs cell Cat)
D Out To U P Rsc ltac:(lia) Cat CellFit)
as(tx1 & log1 & buf1 & dir & floor & J1 & KB1 & Front & _ & ArrFloor & ArrBuf & _ & BufFit & KeyEarly & (? & ? & ? & _ & _ & _ & _ & _ & _ & Ts1 & _) & Scan).
rewrite J in J1;injection J1 as <-;rewrite KB in KB1;injection KB1 as <-;rewrite TsSc in Ts1;injection Ts1 as <-.
destruct(Packet dir floor _ Scan)as(packet & stop & _ & _ & Gp & Sp).
assert(LinksPost:caller_table_links s).
{ refine(prepared_links input ctxt s0 k out sys p s lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence tab(fun _ _=>True)_
D Out To Child U P Prep ltac:(lia) Layout Link Env Inputs Handle (proj1(proj2 Facts)) (conj Lo EndTx) ltac:(lia) Front CellFit BufFit KeyEarly ltac:(lia)
(fun b0 len O=>or_introl O) Gp Sp _ LinksP).
intros ptr Rd;rewrite To24,Field in Rd;injection Rd as <-.
split;[exact(system_target_aligned start sys target M(declaration_base _ _ _ D)Rs Name)|].
destruct(system_payload_witness_geometry input ctxt s0 k b sys process_child_tail p pl0 target lower D Beacon Pl0 Rs Name ltac:(lia) U P Child)
as(nib & Nib & Below & Above & _).
split;[exact Above|intros other Other;rewrite Nib in Other;injection Other as <-;exact Below]. }
destruct(aa_truncate_at p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab tab Group S152 E1)as(h1 & a1 & H1 & Ta & A1 & Small).
destruct(prep_prefix_access_tables_lt 152(or_introl eq_refl)input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab h1 a1
D Rs Child U P ltac:(lia) Layout Link Env Inputs Group (conj Lo EndTx) ltac:(lia) Handle Ta ltac:(rewrite A1;exact S152) H1 (fun _=>Small) Prep)as(Gs & _).
pose proof Gs as(hs & ? & ? & ? & Hs & _ & Limit & _);change(w2n hs<=2952790016)in Limit.
assert(CellsF:handler_frame_cells child)by(apply constructor_cells;rewrite<-(proj2 Mx);apply(scalar_frame_access x child _ Mx Fr1);[lia|reflexivity|lia|reflexivity]).
destruct(launch_start_low x y child rec Mx Active CurX Bottom Top CellsF EmptyX (or_introl Quiet) Run)as(_ & HeapY & _).
assert(Hh:heap_ptr_at head hs).
{ change(FLOOKUP(globals(state_frame head))(strlit "heap_ptr")=Some(ValWord hs));rewrite Eq.
change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord hs));rewrite HeapY,GlX;exact Hs. }
assert(ByteH:be head=be s).
{ destruct(evaluate_invariants _ _ _ _ Prep)as(_ & _ & Byte & _).
rewrite Byte,(reached_be _ _ _ _ At),(reached_be _ _ _ _ Rp);reflexivity. }
assert(DomH:memaddrs head=memaddrs s)by(rewrite(proj2 Mh),(proj2(mapped_preserved _ _ _ _ Prep Mp));reflexivity).
refine(older_caller_links s head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab _ (fun _ _ O=>O) Gs)
(message_group_block_rows head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab _ (fun _ _ O=>or_introl O) Gh)
hs hs Hs Hh (N.le_refl _) DomH ByteH _ LinksPost).
intros h a0 H0 _ Fit;unfold heap_ptr_at in H0,Hs;rewrite Hs in H0;injection H0 as <-.
rewrite HeadLow,StoreLow by lia;reflexivity. }
destruct SeedHead as(address & SeedHead).
exists bo,arr,pl,rows,n,bs,cell,tx,log,buf,fence,first,world,item,te,tab,ak.
split;[exact Cat|split;[exact Paid|split;[exact(conj Lo EndTx)|split;[exact J|split;[exact KB|split;[exact Facts|split;[exact Layout|split;[exact Link|split;[exact Links|]]]]]]]]].
split;[exact Work|split;[exact Origin|split;[exact Gap|split;[exact Gaps|split;[exact Gh|split;[exact Ch|split;[exact Ph|split;[exact WarmHead|split;[exact ScanHead|split;[exact Fields|exists address;exact(conj SeedHead(Storage address SeedHead))]]]]]]]]]].
Qed.
End Qz330e.

Module Qz330f.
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

Import Qz26ad Qz270d Qz2b80 Qz14ff Qzc42 Qzc46.

Import Qz2ba5 Qz2bb0 Qz2baf Qz2b81 Qz14fe Qz1e Qz21cc.

Import Qz2bb1 Qz30e3 Qz1446 Qz1445 Qz10c4.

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
End Qz330f.

Module Qz3310.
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

Import Qz3306 Qz3302 Qz330f Qz2bb1 Qz1cd1 Qz2607.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma history_linked (Live:S->Prop) (s x:S):live_history Live s x ->Qzf58.driver_prefix s x.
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
End Qz3310.

Module Qz3311.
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
Import Qzd80 Qz1f0b Qz1cd5 Qz20f7 Qz193b Qz1a70 Qz1a82 Qz2312 Qzd77 Qz12c Qz47d Qz257 Qz1e Qz2e75 Qz30e3 Qz30e2 Qzf Qz819 Qza12 Qz9c3 Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* A segment left by an earlier call can be between the block and the
   current transaction. Compare it to the registry floor, not the message. *)
Theorem storage_head_epilogue {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
mapped x ->w2n bs+80<=w2n log ->88<=w2n log ->
evaluate(epilogue_call,x)=(None,y) ->epilogue_protected x y ->group_pass x y log ->
preserves_reservations x y bs tx msg fence first ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
receipt_cache_owner y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
exists ws item,live_cache x ws item /\live_cache y ws item.
Proof.
intros M Before Low Run (_ & _ & Dom & Mono) Pass Preserve
((ws & item & Gaps & Placed & Live & Rt) & _ & _ & address & lo & prior & Lower & Rx & Floor & Gap).
pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & BT & _).
pose (builder:=BuilderKeyBuffer buf).
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof Live as(hp & H & Al & Lim & Base & Cache).
pose proof Cache as(_ & (_ & Slot) & _ & Earlier & _).
pose proof Placed as(l & u & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len,(b=early /\len=span) \/cache_regions ws item b len ->
forall a,contained_word b len a ->memory y a=memory x a).
{ intros b len O.
refine(proj1(replay_protected_region x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _)).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
pose proof(proj1(inner_segment_span x top r c k Ready Seg))as Above.
pose proof(Floor _ Registered)as Bottom.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+ left;unfold early,span;change(w2n(n2w 88:word 64))with 88;lia.
+ left;lia.
+ destruct(N.le_gt_cases (w2n b+len) lo)as[Small|Large];[left;lia|].
apply(Gap top r P Ready Registered b len c k);[right;split;[exact Large|exists ws,item;auto]|exact Seg]. }
pose proof(Preserve owns Rt)as Next.
assert(New:live_cache y ws item).
{ pose proof Next as(stop & os & fs & wm & Ptr & Align & Bound & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p & P & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
refine(cache_regions_frame x y hp stop ws item Cache Grow _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (epilogue_call,x)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run).
+ intros b len a S;exact(Replay b len(or_intror S)a). }
split;[|exists ws,item;auto].
exists ws,item;refine(conj Gaps(conj _(conj New Next))).
exists l,u;split;[exact Min|].
apply(cache_bounded_frame x y ws bs l u (table_address item) Forest Id Earlier).
intros a A B;apply(Replay early span(or_introl(conj eq_refl eq_refl))).
unfold contained_word,span,early;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz3311.

Module Qz3312.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import lemmas.
Import list.
Import extra.
Import Qz1cd5 Qz20f7 Qz257 Qz280 Qz1314 Qz1e Qz17aa Qza0 Qz2e75 Qz2de Qzf Qze74 Qz1a0.
Import Qz1a70.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma receipt_root_owner {F}(s t last:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped s ->evaluate(root_finish,s)=(None,t) ->state_frame last=state_frame t ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
receipt_cache_owner last bs pl rows n bo arr tx log builder msg fence first /\
preserves_reservations s last bs tx msg fence first /\
exists ws item,live_cache s ws item /\live_cache last ws item.
Proof.
intros M Run E (ws & item & Gap & Placed & Live & Tables).
pose proof(eq_trans(f_equal (@memory 64 F) E)(root_restore_memory s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k table_global_keys \/k=strlit "ws" ->
FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal (@globals 64 F) E:globals last=globals t).
refine(run_keeps_key k(fun _=>false)_ (root_finish,s)(proj1 M) _ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)root_finish=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Dom:memaddrs last=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F) E)D).
assert(Byte:be last=be s)by exact(eq_trans(f_equal (@be 64 F) E)B).
pose proof Live as(h & H & A & Cap & Low & Cache).
assert(Ptr:heap_ptr_at last h)by(unfold heap_ptr_at;rewrite Key by(cbn;tauto);exact H).
assert(New:live_cache last ws item).
{ exists h;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
refine(witness_cache_word_frame s last h h ws item Cache (N.le_refl _) Dom Byte (Key _(or_intror eq_refl)) _).
intros;now rewrite Mem. }
assert(Pass:preserves_reservations s last bs tx msg fence first).
{ intros owns RT.
refine(reserved_tables_across_older_frame s last bs tx msg fence first h h _ RT H Ptr A
(conj(N.le_refl _)Cap) (Key (strlit "bs") ltac:(cbn;tauto)) (Key (strlit "ts") ltac:(cbn;tauto)) Dom Byte _).
intros;now rewrite Mem.
}
split;[|split;[exact Pass|exists ws,item;auto]].
exists ws,item;refine(conj Gap(conj _(conj New _))).
- destruct Placed as(lo & hi & L & Forest).
destruct Cache as(_ & (_ & Slot) & _ & Older & _).
exists lo,hi;split;[exact L|].
refine(cache_bounded_frame s last ws bs lo hi _ Forest Slot Older _).
intros a _ _;now rewrite Mem.
- exact(Pass _ Tables).
Qed.
End Qz3312.

Module Qz3313.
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
Import Qz47d Qz1a9a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma history_epilogue_links {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->caller_table_links x ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Qz47d.epilogue_call,x)=(None,ep) ->
caller_table_links ep /\epilogue_protected x ep /\preserves_reservations x ep bs tx msg fence first.
Proof.
intros M Bounds Links H Run.
destruct(epilogue_exit x ep (proj1 M) Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ exact(conj(caller_table_links_frame x ep Eq Links)(conj (epilogue_frame x ep Eq) (preserve_reservations_frame x ep _ _ _ _ _ Eq))). }
destruct H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Fe Links) Bounds
(rollback_live_frame x e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State)))) W)as(_ & End & High & Move & _).
split;[exact(caller_table_links_frame last ep Fl End)|].
split.
- exact(epilogue_trans x e ep (epilogue_frame x e Fe)(epilogue_trans e last ep High(epilogue_frame last ep Fl))).
- exact(preserve_reservations_trans x e ep _ _ _ _ _ (preserve_reservations_frame x e _ _ _ _ _ Fe)
(preserve_reservations_trans e last ep _ _ _ _ _ Move (preserve_reservations_frame last ep _ _ _ _ _ Fl))).
Qed.
End Qz3313.

Module Qz3314.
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
Import Qz18b7 Qz47c Qzd Qz2064 Qz2e8 Qzf0d Qz33d Qz483 Qz1e Qz2ef Qz8a Qz1928 Qz1d0 Qza0 Qz2ea6 Qz303f Qz13fd Qz18bb Qz18c0 Qzf Qz480 Qzc7 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma history_catch_word {F}(s t:state 64 F) p:
mapped s ->w2n p<scratchStart ->evaluate(child_catch,s)=(None,t) ->
driver_stack_placed s ->memory t p=memory s p.
Proof.
intros Ms Below Run (ev & rec & Fr & Low & Gap & Ez & Cz & Bz & Sz).
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
exact(proj2(exception_catalog_footprint en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)p Below).
Qed.

Theorem history_child_word {F}(ep t:state 64 F) p lower:
mapped ep ->w2n p<scratchStart ->evaluate(child_arm,ep)=(None,t) ->lower<=clock t ->
(forall en r z,reached child_arm ep finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) finish_body en ->state_frame en=state_frame ep ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
memory z p=memory en p /\driver_stack_placed z) ->
memory t p=memory ep p.
Proof.
intros M Below Arm Cut Body.
destruct(step_decl_path _ _ _ _ _ _ _ _ (reached_root child_arm ep) Arm)as(v & u & [= <-] & Invoke & Run & ->).
destruct(normal_finish_invocation_timed _ _ _ _ (proj1 (path_mapped _ _ _ _ M Invoke)) Invoke Run)as(en & Here & Edge & Entry & Out).
change(state_frame en=state_frame ep)in Entry.
change(lower<=clock u)in Cut.
destruct Out as[(rv & z & Ret & Exit & Time)|(exn & z & Throw & (h & last & Caught & H & Err & Hand & End) & Time)].
- exact(eq_trans(f_equal(fun x=>memory x p)Exit)
(eq_trans(proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)))(f_equal(fun x=>memory x p)Entry))).
- destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia))as(Keep & Stack).
assert(Sh:driver_stack_placed h)by(change(driver_stack_placed(state_frame h));now rewrite H).
change(memory u p=memory ep p).
exact(eq_trans(f_equal(fun x=>memory x p)End)
(eq_trans(history_catch_word h last p (path_mapped _ _ _ _ M Caught) Below Hand Sh)
(eq_trans(f_equal(fun x=>memory x p)H)(eq_trans Keep(f_equal(fun x=>memory x p)Entry))))).
Qed.
End Qz3314.

Module Qz3315.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd80 Qz193b Qz1a94 Qz1a6d Qz12c Qzd Qz1935 Qzdec Qz1934 Qz18ca Qz18b3.
Open Scope N_scope.
Import alignment.

Lemma journal_before_transaction {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior b len:
rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
pointer_floor (w2n tx) prior ->caller_table_links x ->w2n b+len<=w2n tx ->
journal_group x log b len.
Proof.
intros Live Floor Links End.
pose proof Live as(count & inner & Name & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist & Rt & _).
pose proof Rt as(top & os & fs & ws & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
assert(Above:forall i tab,w2n i<w2n count ->gas_cell x(journal_slot log i)0=Word tab ->w2n tx<=w2n tab).
{ intros i tab Lt T.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
assert(Field:forall off,List.In off [16;32;48;64] ->gas_cell x tx off=Word tab ->w2n tx<=w2n tab).
{ intros off I E;destruct(journal_mutable_spec off I)as(spec & Tin & _ & Eq);subst off.
pose proof(proj1(Links bs tx Bs Ts)spec tab Tin E);lia. }
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- apply(Field off);[cbn in Io|-*;tauto|exact S].
- apply(Field 32);[cbn;auto|congruence].
- exact(Floor tab Reg). }
assert(Base:journal_group x log bs 80).
{ refine(group_from_live x bs pl rows n bo arr tx log address builder msg fence first (w2n tx)
(message_table_regions bs pl rows n bo arr tx log builder fence first) bs 80
(ex_intro _ prior(conj Live Floor)) Rt _ _).
- left;left;left;auto.
- intros rn i h r N Lt T H Ready No c k Seg.
rewrite Name in N;injection N as <-;left.
pose proof(Above i _ Lt T);pose proof(reusable_table_start x h r c k Ready Seg);lia. }
destruct Base as(hp & allrows & rn & H & Al & Lim & N & Gr & _ & Targets & _).
rewrite Name in N;injection N as <-.
set(P:=fun tab=>exists i,w2n i<w2n count /\gas_cell x(journal_slot log i)0=Word tab).
destruct(select_journal_rows P allrows)as(items & ND & Sub & Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj Name(conj _ (conj ND _)))))).
- split.
+ intros r I;destruct(Sub r I)as(J & i & Lt & T).
destruct(proj1 Gr r J)as(R & Apart);split;[exact R|].
intros d l c k [[-> ->]|Log] Seg.
* left;pose proof(Above i _ Lt T);pose proof(reusable_table_start x hp r c k R Seg);lia.
* exact(Apart d l c k (or_intror Log) Seg).
+ intros r q Ir Iq;exact(proj2 Gr r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split;[intros i tab Lt T;apply Cover;[exists i;auto|exact(Targets i tab Lt T)]|intros t Bad;contradiction].
Qed.
End Qz3315.

Module Qz3316.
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
Import Qz18b7 Qz13fc Qzd77 Qz258 Qz190f Qz14fd Qz1935 Qz176e Qz281 Qz1e Qz1934 Qza0 Qz2b8d Qz32f7 Qz3315 Qz1a95 Qz169b Qzf Qz1a0 Qza0c Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Replay.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Frozen:=fun s:state 64 F=>exists parts records zones index,history_frozen s dir (w2n tx) parts records zones index.

Lemma frozen_journal_prefix e w address prior:
mapped e ->caller_table_links e ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p e bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor (w2n tx) prior ->Frozen e ->witer journal_guard journal_body e w ->Frozen w.
Proof.
intros M Links Bounds Live Floor (parts & records & zones & index & Seed) W.
destruct(payment_restore_iterations e w bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds (rollback_live_p_live e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & (_ & _ & Dom & Mono) & _ & Pass).
assert(Keys:forall k,k=strlit "bal_accounts" \/k=builder_index_name false ->
FLOOKUP(globals w)k=FLOOKUP(globals e)k).
{ clear Pass Dom Mono;intros k Cases;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
pose proof(payment_restore_iterations e x bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds (rollback_live_p_live e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first prior Live) Path)as(Mx & _).
transitivity(FLOOKUP(globals x)k);[|exact IH].
exact(full_globals_sound k _ (preserves_key_sound k 10)journal_body
ltac:(destruct Cases as[->| ->];vm_compute;reflexivity) (dec_clock x) u _ (proj1 Mx) B). }
assert(Byte:be w=be e).
{ clear Pass Dom Mono Keys;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ B)))) IH). }
pose proof Seed as(hp & Dir & (Pieces & Idx) & Name & Ready).
pose proof(proj1 Dir)as H.
pose proof Live as(_ & _ & _ & _ & _ & _ & (p & _ & _ & _ & Ptr & _ & Limit & _) & _).
assert(E:p=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst p.
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Limit))))as(top & Pt & Grow & _).
exists parts,records,zones,index.
refine(history_frozen_step e w dir _ _ _ _ _ hp top Seed M H Pt Grow Dom Byte
(Keys _ (or_introl eq_refl))(Keys _ (or_intror eq_refl)) _).
intros b len Part.
assert(Fit:88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n b+len<=w2n tx).
{ destruct Part as[P|S].
- destruct(directory_piece_bounds _ _ _ _ _ _ Dir b len P)as(L & Size & End).
exact(conj L(conj Size(conj End(Pieces b len P)))).
- destruct Ready as(L & Width & Wide & Content).
destruct(table_contents_segments _ _ _ _ _ _ Content L Wide b len S)as(U & Size & End).
exact(conj U(conj Size(conj End(Idx index Name (conj L(conj Width(conj Wide Content))) b len S)))). }
destruct Fit as(L & Size & End & Before).
refine(proj2(Pass b len (fun _=>False)L Size _
(journal_before_transaction e bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior b len Live Floor Links Before))).
intros q Q;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;exact End.
Qed.

Lemma frozen_same (a e:state 64 F):
mapped a ->Frozen a ->memory e=memory a ->memaddrs e=memaddrs a ->be e=be a ->
FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") ->
FLOOKUP(globals e)(strlit "bal_accounts")=FLOOKUP(globals a)(strlit "bal_accounts") ->
FLOOKUP(globals e)(builder_index_name false)=FLOOKUP(globals a)(builder_index_name false) ->
Frozen e.
Proof.
intros M (parts & records & zones & index & Seed) Mem Dom Byte Ptr Ac Key.
pose proof Seed as(hp & (H & _) & _).
assert(He:heap_ptr_at e hp)by(unfold heap_ptr_at;now rewrite Ptr).
exists parts,records,zones,index.
refine(history_frozen_step a e dir _ _ _ _ _ hp hp Seed M H He (N.le_refl _) Dom Byte Ac Key _).
intros;now rewrite Mem.
Qed.

Theorem frozen_replay_separation (a ep:state 64 F) address:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
floored_live a bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
runtime_registered_packet a bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) ->
history_read_limit a dir (w2n tx) ->
history_replay_separation bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns a ep.
Proof.
intros Ma Links Bounds (prior & State & TxFloor) Packet Limit e last Fe Fl Loop.
assert(Start:Frozen a).
{ destruct Packet as(hp & p & r & z & old & fresh & index & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
destruct Limit as(top & parts & records & zones & Dir & Reads).
pose proof(proj1 Dir)as A;unfold heap_ptr_at in A,H;rewrite H in A;injection A as <-.
exists parts,records,zones,index,hp;exact(conj Dir(conj Reads(conj Name Ready))). }
assert(M:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
pose proof(rollback_live_p_frame a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe State)as Live.
assert(Seed:Frozen e).
{ refine(frozen_same a e Ma Start (f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe) _ _ _);
rewrite (f_equal(@globals _ _)Fe:globals e=globals a);reflexivity. }
exists address,prior;split;[exact Live|].
intros w Path AtW count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo Men Init T K Run.
pose proof(caller_table_links_frame a e Fe Links)as L.
pose proof(frozen_journal_prefix e w address prior M L Bounds Live TxFloor Seed Path)as At.
pose proof(proj1(payment_restore_iterations e w bs pl rows n bo arr tx log buf address msg fence first floor
M L Bounds (rollback_live_p_live e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first prior Live) Path))as Mw.
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)Frame).
assert(En:Frozen en).
{ refine(frozen_same w en Mw At (f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame) _ _ _);
rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct En as(parts & records & zones & index & Found).
exact(history_catalog_meet en bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) (w2n tx) (w2n tab)
(proj2 Init) (history_frozen_limit en dir _ _ _ _ _ Found) (TxFloor tab Registered)).
Qed.
End Replay.
End Qz3316.

Module Qz3317.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz12dc Qz1972 Qz17d0 Qz33d Qz2d0 Qz28a7 Qz377 Qz483 Qz1975 Qz1c45 Qz1ebb Qz1e Qzef6 Qzee9 Qz2ef Qz30f Qz1d0 Qza14 Qza1 Qz2ea6 Qz3212 Qz2ea3 Qz1248 Qz18bb Qzf Qz196f Qz1252 Qz1029 Qz255 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Definition history_other_calls (en:state 64 F) lower (watch:word 64):=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz33d.finish_body en site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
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
evaluate(Qz33d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->memory z watch=memory en watch.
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
assert(Time:forall p x o y,reached Qz33d.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qz1248.preserves_lexical_phrase Qz33d.finish_body en P Qz33d.finish_body).
{ refine(lexical_finish_effects Qz33d.finish_body en P M Move _ _ _ _).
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
End Qz3317.

Module Qz3318.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz18b7 Qzd77 Qzd Qz190f Qzd7d Qz174c Qz17d2 Qz1935 Qz1e Qz2ef Qz95a Qz30f Qz1d0 Qz2b8d Qz3316 Qz32f6 Qz32f7 Qz3212 Qz1a95 Qz18bb Qz18c0 Qzf Qz1e2 Qzf53 Qz18b3.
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
Qz1d0.entry_call s(strlit "state_restore")args undo ls rt ->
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
End Qz3318.

Module Qz3319.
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
Qz1d0.entry_call s(strlit "state_restore")args body ls rt ->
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
End Qz3319.

Module Qz331a.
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
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Definition history_four_calls (en:state 64 F) lower (watch:word 64):=
forall site f args x body ls rt r z,
(f=strlit "create_finish" \/f=strlit "rollback_child_access" \/
f=strlit "incorporate_child_on_success" \/f=strlit "set_retdata") ->
lreach Qz33d.finish_body en site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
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
mapped initial ->reached Qz15.entry_call initial child_arm ep ->mapped ep ->
reached child_arm ep Qz33d.finish_body en ->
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
End Qz331a.

Module Qz331b.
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
Import Qzd80 Qz18b7 Qz1d8a Qzd77 Qz47d Qz190f Qz14fd Qz174c Qz1935 Qz1937 Qz176e Qzd6c Qz281 Qz1e Qza0 Qz2b8d Qz3316 Qz1a95 Qz30e2 Qz169b Qzf Qz819 Qz848 Qz1a0 Qza0c Qz18b3.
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
history_read_limit a dir (w2n tx) ->evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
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
End Qz331b.

Module Qz331c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e2 Qz1dd Qz248 Qz30f Qz1d0 Qz459 Qz1e Qz1d8a Qz247c Qz247f Qz136 Qzd9f Qz33d Qz47c Qz247d Qz1a86 Qz4a9 Qz477 Qzf Qzd Qza0.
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
match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _)end.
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

Lemma finish_restore_prefix:restore_prefix Qz33d.finish_body.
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
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) finish_decl L)as -> end.
exact(@finish_restore_prefix F (set_locals ls(dec_clock s)) child q u args M A R Rest Call).
- exfalso;refine(restore_free _ _ q u args _ _ Rest Call);[|reflexivity].
exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step)).
Qed.
End Qz331c.

Module Qz331d.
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

Lemma history_retdata_word(x z:state 64 F) args body ls rt r watch:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n tx ->empty_word x ->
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

Lemma history_access_word(x z:state 64 F) args body ls rt r base len watch:
mapped x ->owns base len ->contained_word base len watch ->w2n watch+8<=scratchStart ->
Qz1d0.entry_call x(strlit "rollback_child_access")args body ls rt ->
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
End Qz331d.

Module Qz331e.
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

Import Qzd80 Qz18b7 Qz1a70 Qzd77 Qz2d0 Qzef0 Qz2ec8 Qz307e Qz18d2 Qzd81 Qza01 Qz848.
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
Qz1d0.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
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
End Qz331e.

Module Qz331f.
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

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition history_success_packet (en:state 64 F) lower:=
forall site args x body ls rt r z,
lreach Qz33d.finish_body en site x ->calls_here site (strlit "incorporate_child_on_success") args ->
Qz1d0.entry_call x (strlit "incorporate_child_on_success") args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
G call ->forall parent,active_child x parent ->frame_record parent ->~empty_merge_input call parent ->
history_parent_packet bs tx msg fence first x parent.

Definition history_creation_word (en:state 64 F) lower (watch:word 64):=
forall site args x body ls rt r z,
lreach Qz33d.finish_body en site x ->calls_here site (strlit "create_finish") args ->
Qz1d0.entry_call x (strlit "create_finish") args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z (strlit "create_finish") args ->
G call ->memory call watch=memory en watch ->memory z watch=memory call watch.

Definition finish_body_words (s:state 64 F) lower (sel:word 64->N->Prop):=
forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a lower ->
L a ->
forall ep,evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->
forall en r z,reached child_arm ep Qz33d.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) Qz33d.finish_body en ->state_frame en=state_frame ep ->
evaluate(Qz33d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
payment_finish_frames en bs tx msg fence first ->history_success_packet en lower /\
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
contained_word base len p ->
history_creation_word en lower p.

(* The read induction supplies coverage at this iteration only. *)
Definition covered_finish_inputs (start s:state 64 F) lower sel :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<clock b ->payment_origin L s a lower ->L a ->forall ep,evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
covered_reads dir (w2n arr+128) (w2n tx) sel a ->
(exists pre,Qzf58.driver_prefix s pre /\enters_loop frame_guard pre=true /\
lower+1<=clock pre /\state_frame a=state_frame pre /\banked_buffer_head start pre /\
payment_created_head pre bs tx msg fence first) /\
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower).

Theorem finish_arm_words start s lower sel:
mapped start ->reached Qz15.entry_call start driver s ->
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
forall ep,evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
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
End Qz331f.

Module Qz3320.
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
Import Qz2947 Qzb Qz477 Qz33d Qz18f Qz136 Qz1b20 Qzd9f Qz2056 Qz497 Qz30f Qz1d0 Qza0 Qz331f Qz308b Qz308a Qz3089 Qz3072 Qz3090 Qz980 Qz1ebc Qzf Qz1029.
Import Qz12c Qz3088 Qz306a Qzef0 Qz1c6b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

(* Both lexical success sites use the same parent switch. The creation
   arm introduces one extra local and leaves the state frame intact. *)
Lemma history_success_frame (en s x:S) site args:
code en=guest_table ->reached Qz33d.finish_body en finish_dispatch s ->
lreach Qz33d.finish_body en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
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
code en=guest_table ->reached Qz33d.finish_body en finish_dispatch s ->
active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
frame_record child ->w2n child+280<=w2n parent ->
pop_switch_run en s child rec parent prev kind message ->
placed_stack en parent ->
full_packet en parent prev ->pop_resources en parent prev rest bs tx msg fence first ->
pop_roots en bs tx msg fence first ->
(kind=n2w 2 ->forall sn mid,lreach Qz33d.finish_body en creation_finish_prefix sn ->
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
End Qz3320.

Module Qz3321.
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
Import Qz2947 Qzb Qz477 Qz33d Qz18f Qz136 Qz1b20 Qzd9f Qz2056 Qz497 Qz30f Qz1d0 Qza0 Qz331f Qz308b Qz308a Qz3089 Qz3072 Qz3090 Qz980 Qz1ebc Qzf Qz1029.
Import Qz3320 Qz206e Qz247a Qz18e Qz1e Qz12c Qz1e3 Qz483 Qz37d Qz2d0 Qz2ef.
Import Qz1c6d Qz36a Qzd80 Qzd77 Qzf20.
Import Qzef0.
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
evaluate(Qz33d.finish_body,en)=(r,z) ->finish_or_error r ->
(forall message,frame_link en rec parent prev (n2w 2) message ->forall sn mid,reached Qz33d.finish_body en creation_finish_prefix sn ->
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
{ enough(Dispatch:exists s last,reached Qz33d.finish_body en finish_dispatch s /\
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
End Qz3321.

Module Qz3322.
Import Qz1a0.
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
Import Qz3075 Qz21dd Qz2482 Qz251e Qz2483 Qz1a70 Qz2521 Qz293d Qz12c Qzd Qzb Qz33d Qz96 Qz136 Qz1b23 Qzd9f Qz1e Qz1d0 Qza1 Qz1a8b Qz3084 Qz1ba7 Qz1b21 Qz1a68 Qzf Qz819 Qzdfe Qz18b3 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qz247e Qz2480 Qza14.
Import Qz2ea1 Qz2586.
Import ListNotations.

Definition history_deposit_frame (en mid:T) child (rec parent prev:word 64) rest bs tx msg fence first:=
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory en a) /\
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)k=FLOOKUP(globals en)k) /\
preserves_regions en mid bs tx msg fence first /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->parked_words en mid p).

Definition history_publication_frame (en mid:T) child (rec:word 64) message bs tx msg fence first (frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached Qz33d.finish_body en (function_body guestFn_set_code)x ->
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
End Qz3322.

Module Qz3323.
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
Import Qzd80 Qz1b7f Qz1c6d Qz276c Qz2947 Qz2948 Qz1f71 Qzd77 Qz12c Qz47d Qzb Qz190f Qz13eb Qz477 Qz33d Qz18e Qz136 Qz1b20 Qz36a Qzd9f Qz483 Qz1e Qz13b8 Qz1c6b Qz1d0 Qza0 Qz331f Qz3321 Qz31a2 Qz2ec5 Qz308b Qz3098 Qz308a Qz2ec7 Qz3072 Qz309f Qz3062 Qz30e2 Qz980 Qz1ba7 Qzf20 Qzf Qz352 Qz981 Qz1b1f Qz18b3 Qz9b.
Import Qz1c6e Qzef0.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qz21dd Qz96 Qz3087.

Import Qz3322.

Import Qz18b7 Qz2206 Qz193b Qz1a82 Qz477 Qz1935 Qz1a95 Qz3098 Qz1a96 Qz1a0.

Import Qzf20 Qz819.

Import Qz247f Qz247e Qz1a94 Qz2480 Qz2483 Qz1a70 Qz293d Qzd77 Qzf1f Qz12c Qzd Qzb Qz1a86 Qz190f Qz247d Qz4a9 Qz4a3 Qz174a Qz136 Qzd9f Qz314 Qz281 Qz1e Qza0 Qz3084 Qz3097 Qz3099 Qz1ba7 Qz1b21 Qz169b Qzf Qz18b3.
Import Qz309b Qz2481 Qz2482.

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

Import Qz2ea3 Qz2ea2.
Theorem history_success_from_head (start x mid ep en z:T) child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower result:
payment_finish_frames en bs tx msg fence first ->caller_table_links en ->mapped x ->banked_buffer_head start x ->current_chain x child rec ((parent,prev)::rest) ->
payment_packet start bs tx msg fence first x ->
caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first x ((child,rec)::(parent,prev)::rest) ->
state_frame mid=state_frame x ->evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->
state_frame en=state_frame ep ->mapped en ->
runtime_tables_owning en bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
evaluate(Qz33d.finish_body,en)=(result,z) ->finish_or_error result ->
(forall message,frame_link en rec parent prev (n2w 2) message ->forall sn mid,reached Qz33d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->
Qz2482.returned_deposit en en mid child message ->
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
destruct(deposit_frames Qz33d.finish_body en sn t child message Path (proj1 Me) Kind Kid Msg Z Pre)
as(d & done & At & Kid0 & Name & F & Branch).
destruct Branch as[(rv & Body & Last)|(err & h & last & Body & Hit & Err & Caught & Handler & Last)].
+ assert(Ret:Qz2482.returned_deposit en en t child message).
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
End Qz3323.

Module Qz3324.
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
Import Qz80b Qz251f Qz251e Qz2520 Qz2044 Qz12c Qzd Qzb Qz96 Qz136 Qze0d Qzd9f Qz483 Qz1e Qz17aa Qz2ef Qz81c Qz1d0 Qza14 Qza1 Qz1a8b Qz18bb Qz1e3 Qzf20 Qz819 Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import Qz2ea1 Qz2045.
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

Import Qz331f Qz3212 Qz12dc Qz1029 Qz30f Qz33d.

Lemma history_creation_from_code {F}(en:state 64 F) lower
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64):
mapped en ->owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n packet ->
history_code_publications en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Qz33d.finish_body ->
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
End Qz3324.

Module Qz3325.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qzd77 Qzd Qz1c13 Qzb Qzd7d Qz186a Qz45e Qz1e Qz2ef Qz1ea8 Qz81c Qz1d0 Qza14 Qz1ea9 Qz3324 Qz1a8a Qz18bb Qz2d9a Qz1e3 Qzf Qz1ea1 Qz15 Qz1a0 Qz18b3 Qz9b.
Import Qz819.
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
reached Qz15.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start root en ->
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
End Qz3325.

Module Qz3326.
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
Import Qzd80 Qz18b7 Qz1a7b Qz13fc Qzd77 Qz12c Qzd Qzb Qz190f Qzd7d Qz96 Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qza0 Qzf0f Qz1a8a Qz1a91 Qz18bb Qz1907 Qz18c0 Qz1a7c Qzdf4 Qz819 Qz848 Qz1a0 Qz89e Qz18b3.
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
End Qz3326.

Module Qz3327.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz18b7 Qzd77 Qzd Qzb Qz190f Qzd7d Qz186a Qz1e Qz2ef Qz1ea6 Qz81c Qz1d0 Qza14 Qz3325 Qz1a8b Qz3326 Qz2da4 Qz18bb Qz18c0 Qz1e3 Qzf Qz819 Qzdfe Qz89e Qz18b3.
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
End Qz3327.

Module Qz3328.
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
Import Qzd80 Qz18b7 Qz1a7b Qz13fc Qzd77 Qz12c Qzd Qzb Qz190f Qzd7d Qzd6c Qzdee Qz1e Qz2ef Qzd78 Qz1d0 Qzf0f Qz1a83 Qz1a8b Qz1a8a Qz18bb Qz1907 Qz18c0 Qz2d9e Qz18d2 Qz17ba Qzd81 Qz819 Qz848 Qz1a0 Qzdfe Qz89e Qz18b3.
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
End Qz3328.

Module Qz3329.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qze0e Qz80b Qzd77 Qzd Qz17c4 Qzb Qzd7d Qz310 Qz1e Qz2ef Qz1d0 Qz1ec6 Qz1a91 Qz18bb Qzf Qz819 Qza01 Qz848 Qz89e Qz18b3.
Open Scope N_scope.
Local Abbreviation destroy := (function_body guestFn_destroy_storage).
Local Abbreviation mark := (function_body guestFn_htab_set).

Lemma reached_mark_key {F}(en s:state 64 F) key:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+52<=dimword 64 ->reached destroy en mark s ->has_word s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.Qz17c4.storage_clear_set_checked as(Decl & Parents & Root & Off & Mark & _).
destruct(reached_incoming ProofBatch0074.Qz17c4.set_entry (fun _=>false) ProofBatch0074.Qz17c4.is_set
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
assert(Own:owns key 64)by(apply Cover;left;left;apply Qze0e.active_key_region).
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
End Qz3329.

Module Qz332a.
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
Import Qzd80 Qze0e Qz18b7 Qz1518 Qzd77 Qz12c Qzd Qz17be Qz190f Qzd7d Qz1b8 Qz96 Qz1e Qz2d9d Qz2ef Qza14 Qza0 Qz1a8b Qz3328 Qz1a8a Qz3329 Qz18bb Qz2da0 Qz18c0 Qz2da1 Qz819 Qza01 Qz848 Qz1a0 Qzdfe Qz89e Qz190b Qz18b3.
Import Qz1e8c Qz1ec1 Qzf20 Qz18d2 Qz9b.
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
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qze0e.active_key_region).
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
End Qz332a.

Module Qz332b.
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
Import Qzd80 Qz18b7 Qzd77 Qzd Qz1908 Qz1909 Qzb Qz190f Qzd7d Qz1e Qz2ef Qz81c Qz1d0 Qza14 Qz1a8b Qz3326 Qz18bb Qz18c0 Qz2cb2 Qz1e8d Qz1a0 Qzdfe Qz89e Qz190b Qz18b3.
Import Qz819 Qza0.
Import Qz1e8c Qz1ec1 Qzf20 Qz18d2 Qz9b.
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
End Qz332b.

Module Qz332c.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18e8 Qzd80 Qz9cc Qzff3 Qz2be Qzd77 Qzd Qz788 Qzb Qz2da8 Qz2d98 Qz1904 Qz2daa Qz248 Qzd7d Qz45e Qz136 Qz2da9 Qz342 Qzd9f Qz26 Qz9b0 Qz1e Qz9f8 Qz197c Qz348 Qz18e9 Qz1485 Qz2ef Qz7ca Qz81c Qz1b33 Qzf0e Qz1dd Qz1d0 Qz13d0 Qz18fe Qz18bb Qz18d5 Qz1e3 Qzf Qz15 Qz1e56 Qz1847 Qz9b.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Parameters.
Import Qz3206 Qz2465 Qz1ccf.
Theorem history_getter_protected input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start getter en ->reached Qz15.entry_call start getter en ->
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
End Qz332c.

Module Qz332d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qzd77 Qz1580 Qzd Qz258 Qzb Qz190f Qzd7d Qz45e Qz26 Qz1e Qz2ef Qz7ca Qz81c Qz1d0 Qz332a Qz332b Qz332c Qz3208 Qz3209 Qz3206 Qz18bb Qz1e3 Qzf Qz15 Qza01 Qz1847 Qz18b3.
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->under_output start root entry ->
reached Qz15.entry_call start root entry ->w2n msg+176<=w2n packet ->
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
End Qz332d.

Module Qz332e.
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
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz33d.finish_body en site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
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
forall en r z,reached child_arm ep Qz33d.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) Qz33d.finish_body en ->state_frame en=state_frame ep ->
epilogue_protected pre en ->mapped en ->
evaluate(Qz33d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
light_writers en lower /\driver_stack_placed z.

Lemma light_inputs_sound start s a ep lower:
mapped s ->reached driver s frame_finish_select a ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall u,payment_origin L s u lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first u frames) ->
payment_origin L s a lower ->L a ->evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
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
End Qz332e.

Module Qz332f.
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
Import Qz1eb9 Qz1ebb Qz1029 Qz1c9c Qz102a Qz1c9b Qz1038 Qz18f Qz477 Qz2d9 Qz49c Qz4a4 Qz2d7 Qz1223 Qz12c Qz12a Qz136 Qzd9f Qz30f Qzef0 Qzeec Qz1e Qzf0e Qz2d0 Qz1a0 Qzf Qzd Qz1d0 Qz314 Qzb Qz2ef Qz1e3 Qz2c0 Qz769 Qz11ad.
Import Qz1ebc Qz22 Qz1c6b Qz1ebd Qza0.

Import Qz1eba Qz2038 Qz4a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2039 Qz2052 Qz1af0.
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
End Qz332f.

Module Qz3330.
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

Import extra.
Import Qz1ebd Qz2054 Qz49b Qz49c Qze0d Qzf17 Qz2e9 Qzf11.
Local Opaque guestAst.
Lemma rollback_site_operand(fin x:state 64 HostMemory.HostMemory) child rec parent prev site args:
finish_entry_facts fin child rec parent prev ->
lreach Qz33d.finish_body fin site x ->calls_here site(strlit "rollback_child_access")args ->
extra.OPT_MMAP(eval x)args=Some[ValWord child] /\rollback_ready x child /\
active_child x parent /\(memory x=memory fin \/exists sn mid,
lreach Qz33d.finish_body fin creation_finish_prefix sn /\state_frame sn=state_frame fin /\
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
lreach Qz33d.finish_body fin site x ->calls_here site(strlit "rollback_child_access")args ->
Qz1d0.entry_call x(strlit "rollback_child_access")args body ls rt ->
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
End Qz3330.

Module Qz3331.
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
End Qz3331.

Module Qz3332.
Import Qzb Qz136 Qzf11 Qzf1f Qz9b.
Import Qz3302 Qz3331 Qzd6c.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz84d Qz12c Qzd Qz258 Qz96 Qz1210 Qz1e Qz1c49 Qzeb Qzf0f Qz2046 Qz18bb Qz1723 Qzf Qz819 Qza12 Qz6f Qz848 Qz1a0 Qz118b Qzd7b Qz89e Qze6a Qze32 Qz18b3.
Open Scope N_scope.

Import Qz316d.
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
End Qz3332.

Module Qz3333.
Import Qz12dc.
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

Import extra.
Import Qz1ebd Qz2054 Qz49b Qz49c Qze0d Qzf17 Qz2e9 Qzf11.
Local Opaque guestAst.

Import Qz3330 Qz3332 Qzf1f Qzf11.
Section Rollback.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Theorem history_rollback_changed(fin x:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt r z:
finish_entry_facts fin child rec parent prev ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
child_message_links fin child msg ->
lreach Qz33d.finish_body fin site x ->calls_here site(strlit "rollback_child_access")args ->
Qz1d0.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->G call ->
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
(forall sn mid,lreach Qz33d.finish_body fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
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
End Qz3333.

Module Qz3334.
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
Import Qz1eb9 Qz1ebb Qz1029 Qz1c9c Qz102a Qz1c9b Qz1038 Qz18f Qz477 Qz2d9 Qz4a4 Qz2d7 Qz1223 Qz12c Qz12a Qz136 Qzd9f Qz30f Qzef0 Qzeec Qz1e Qzf0e Qz2d0 Qz1a0 Qzf Qzd Qz1d0 Qz314 Qzb Qz2ef Qz1e3 Qz2c0 Qz769 Qz11ad.
Import Qz1ebc Qz22 Qz1c6b Qz1ebd Qza0.


Import Qz2039 Qz1eba Qz2038 Qz4a2 Qz49c.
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
pose proof(Qz1029.lr0(function_body guestFn_finish_child)e)as P.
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
pose proof(read_cell_word _ _ _ _ (Qzb.increment_eval y _ _ (n2w 160) K) E)as W
end.
intro Zero;unfold gas_cell in Zero;rewrite Zero in W;injection W as <-.
injection ATest as <-;vm_compute in Failed;discriminate.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
End Qz3334.

Module Qz3335.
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
Import Qz276d Qz276e Qz2478 Qz250f Qz2487 Qz250d Qzd77 Qzf1f Qz49b Qz12c Qzd Qz4a2 Qz1adf Qzb Qz1223 Qz96 Qz136 Qzd9f Qzfc5 Qz120e Qz1ae7 Qz1e Qz49c Qzeb Qzf Qz6f Qz352 Qz35c Qz496 Qz1aeb Qz122c.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Import Qze32 Qz1724 Qz1212 Qzf11 Qza0.
Theorem debit_rollback {F}(s u z:state 64 F) child parent previous k bs pl rows n bo arr tx log builder msg fence first:
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(rollback_child_call,u)=(None,z) ->source_work statement_steps rollback_child_call u=Some k ->
indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\
forall a,scratchStart<=w2n a ->memory z a=memory s a.
Proof.
intros (_ & (ev & rec & a & b & Fc & _ & _ & (Ev & _) & _ & (floor & Rows) & Links) & _)
Ch Fp Low Gap M Name Active Buf Valid View Call W.
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Mem:memory u=memory s)by exact(f_equal (fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
assert(Ru:child_access_rows u floor child a b).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u floor a Mem Dom Byte Ra)(conj(truncate_row_data s u floor b Mem Dom Byte Rb)Sep)))))). }
pose proof(child_message_links_frame s u child msg Mem Links)as Lu.
destruct(changed_rollback_valid_index u z child floor a b parent previous bs pl rows n bo arr tx log builder msg fence first
M Name Fc Fp Ru Lu Active Valid Call)as(Post & Vz).
split;[exact Post|split;[exact Vz|]].
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Active))as(hp & old & fresh & warm & L).
destruct(changed_rollback_indexed_layout u z child floor a b k bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
M Name Fc Ru Lu L Call W)as(_ & _ & Keep).
pose proof(proj1 L)as(_ & _ & Limit & _);change(w2n hp<=scratchStart)in Limit.
intros addr Hi;rewrite Keep by lia;now rewrite Mem.
Qed.

Theorem history_failed_debit (s u t:state 64 HostMemory.HostMemory) child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
w2n child+280<=w2n parent ->
spendable t parent<=spendable u parent+spendable u child.
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf Bank Zero View Run Flow Above.
assert(Valid:valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(debit_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap M Name Active Buf Valid View Roll W)as(Ia & Va & High).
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
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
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

destruct(result_meter bs pl rows n bo arr tx log builder msg fence first c t failed_message_result parent previous r
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC End Flow)as(Len & Pay).
rewrite Pay.
assert(Na:has_word a(strlit "child")child).
{ assert(Fn:FLOOKUP(code u)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return u a _ _ (Var Local(strlit "child")) child _ Fn Name Roll)as(ret & last & Body & ->);exact Name. }
assert(Keep:forall p,frame_record p -> spendable a p=spendable u p).
{ intros p (Lo & Hi & _);change(w2n p+280<=2965299200)in Hi.
unfold spendable,cell_nat,gas_cell;rewrite !High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
now rewrite Mem. }
pose proof(failed_repayment_meter a b c parent child Ma Fr Act Na Above Merge Refund)as H.
now rewrite (Keep parent Fr),(Keep child Fc)in H.
Qed.
End Qz3335.

Module Qz3336.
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
Import Qzd77 Qzf1f Qz12c Qzb Qz2d7 Qz96 Qz136 Qzd9f Qz314 Qzfc5 Qz3c6 Qz120e Qz1ae7 Qz1212 Qz1e Qz1aec Qz4a4 Qz49c Qz1aff Qzeb Qz1c6b Qz1d0 Qz769 Qz1c6c Qzf Qz1207 Qz6f Qz11ad Qz1af0 Qz122e Qz1aeb Qz206b Qz122c.
Import Qz3335.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem history_output_range {F}(s u v:state 64 F) child parent previous rec p bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n child+280<=w2n parent ->
owned_success_layouts u parent bs pl rows n bo arr tx log builder msg fence first ->
has_word u(strlit "out_start")(load_table(memory s)rec 72) ->has_word u(strlit "out_size")(load_table(memory s)rec 80) ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(None,v) ->
w2n child+280<=w2n previous ->placed_frame_buffer s parent ->
selected_output_range v scratchStart(w2n previous).
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf SO View Above Sites Hoff Hsize Which Arm Ahead Original.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero & _ & Win).
assert(Valid:valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first)
by(left;unfold gas_cell;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=rollback_child_call \/f=incorporate_success_call) ->evaluate(f,u)=(None,z) ->
indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\parent_memory_preserved u z parent).
{ intros f z Case Run.
assert(Post:indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\
(forall i,buffer_offset i ->gas_cell z parent i=gas_cell u parent i)).
{ destruct Case as[->| ->].
- destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(debit_rollback s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap M Name Active Buf Valid View Run W)as(Iz & Vz & High).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold gas_cell;rewrite Mem;apply High;destruct Off as[->|[->| ->]];
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Active))as(hp & old & fresh & warm & L).
destruct(owned_success_indexed_layout u z child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
M Fr Above Name (proj1 Active) L (Sites _ _ _ _ L) Run)as(top & _ & New & St & Fields & _).
pose proof(conj St (proj2 New))as Iz.
split;[exact Iz|split].
+ left;rewrite Fields by(unfold success_parent_fields;cbn;tauto);unfold gas_cell;rewrite Mem;exact Zero.
+ intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold success_parent_fields;cbn;tauto. }
destruct Post as(Iz & Vz & B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(buffer_fields_transfer u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M) ltac:(destruct Case as[->| ->];cbn;tauto) Run _ (or_introl eq_refl)). }
destruct(message_arm_parent_memory u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm (or_introl eq_refl))as(Fields & Transfer).
assert(Pair:indexed_stack_state v parent previous bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(valid_message_arm p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name (reached_root _ _) Active Valid _ Arm (or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto) Run)as(A & B & _);auto. }
destruct Pair as(((Ev & Cur & Emp & StackP) & Handles) & Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(frame_slot_sound key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
refine(arm_exit_copy_range v parent previous (load_table(memory s)rec 80) (load_table(memory s)rec 72)
(mapped_preserved _ _ _ _ Arm M) Fr Ev _ _ _ _).
- unfold buffer_below_rec,load_table;unfold gas_cell in Fields.
rewrite !Fields by(unfold buffer_offset;auto);rewrite Mem.
destruct Original as(fp & Fp & Lo & Room & End).
destruct Joint as(_ & (e & rr & aa & ak & _ & _ & _ & (Ac & _ & _ & Stack0) & _) & _).
unfold active_child in Ac,Ch;rewrite Ch in Ac;injection Ac as <-.
destruct Stack0 as(base & sp & cap & cursor & top & _ & _ & _ & _ & _ & _ & _ & _ & Fc & _ & Ct & Bound).
rewrite Fp in Fc;injection Fc as <-.
exact(conj Lo(conj Room(N.le_trans _ _ (w2n previous) End ltac:(lia)))).
- unfold has_word;rewrite Words by auto;exact Hsize.
- unfold has_word;rewrite Words by auto;exact Hoff.
- destruct Win as[Z|Fit];[now left|right;right].
unfold load_table;unfold gas_cell in Fields;rewrite Fields by(unfold buffer_offset;auto);rewrite Mem;exact Fit.
Qed.
End Qz3336.

Module Qz3337.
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
Import Qz277a Qz276e Qz2487 Qz250d Qz1f6a Qzd77 Qz12c Qz4a2 Qzb Qz1223 Qz2d9 Qz2d7 Qz136 Qz1b20 Qz120e Qz1212 Qz1e Qz4a4 Qz1aff Qz1b0f Qz1ba7 Qzf Qz35c Qz1af0.
Import Qz277d Qz2343 Qz4a5 Qz352.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_returned_debit (u v:state 64 HostMemory.HostMemory) child parent previous o tail
bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->
((tail=cleanup_result /\gas_cell u parent 216=Word(n2w 0)) \/tail=create_success_tail) ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
owned_success_layouts u parent bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Seq incorporate_success_call tail,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Cases Cu Pu Logs Fu Site Arm Ok.
destruct(cleanup_step_then incorporate_success_call tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L).
destruct(owned_success_indexed_layout u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
Mu Fr Above Ch (proj1 Iu) L (Site _ _ _ _ L) Succ)as(top & _ & New & St & Fields & _).
assert(Ic:indexed_stack_state c parent previous bs pl rows n bo arr tx log builder msg fence first)
by exact(conj St (proj2 New)).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
pose proof(successful_repayment_meter u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)as Pay.
destruct Cases as[(-> & Zero)| ->].
- assert(ZeroC:gas_cell c parent 216=Word(n2w 0))by(rewrite Fields by(unfold success_parent_fields;cbn;tauto);exact Zero).
destruct(result_meter bs pl rows n bo arr tx log builder msg fence first c v cleanup_result parent previous o
(or_intror eq_refl) (mapped_preserved _ _ _ _ Succ Mu) Fr Low Gap Bc Ic ZeroC Tail Ok)as(_ & Same).
now rewrite Same.
- pose proof(creation_result_slots c v parent previous o (mapped_preserved _ _ _ _ Succ Mu)
Fr St Low Gap Bc Tail Ok)as Slots.
unfold spendable,cell_nat in Pay|-*;rewrite !Slots by(cbn;tauto);exact Pay.
Qed.
End Qz3337.

Module Qz3338.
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
Import Qzf Qz136 Qzf1f Qz1ae7 Qzfc5 Qzf0e.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzd81 Qz1a7f Qzf11 Qz12c Qz1724 Qz19b9 Qz769 Qzf0f Qz1a0 Qzd80 Qza12 Qz11b9.
Import Qz2ec8.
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
End Qz3338.

Module Qz3339.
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
Import Qzd80 Qz18b7 Qz1a81 Qz1a82 Qzd77 Qz12c Qz47d Qzb Qz190f Qz174c Qz174a Qz1935 Qz1937 Qzd6c Qz5cd Qzdec Qz281 Qz1e Qza0 Qz30e2 Qz1634 Qz169b Qzf Qz848 Qz18b3.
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
evaluate(Qz47d.epilogue_call,x)=(None,ep) ->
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
End Qz3339.

Module Qz333a.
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
Import Qz193b Qz1a94 Qz206a Qz202f Qz1a70 Qz1f6b Qz1a82 Qz1f6a Qz1a6e Qzf1f Qz2069 Qz474 Qz96 Qzc4 Qzfc5 Qz3c6 Qz1ae7 Qz121e Qz19b9 Qz1b0f Qzf0e Qz1cb4 Qz1b21 Qzd81 Qz204d Qz122e.
Import Qzd80 Qz1b7f Qz1c6d Qz276c Qz2947 Qz2948 Qz1f71 Qzd77 Qz12c Qz47d Qzb Qz190f Qz13eb Qz477 Qz33d Qz18e Qz136 Qz1b20 Qz36a Qzd9f Qz483 Qz1e Qz13b8 Qz1c6b Qz1d0 Qza0 Qz331f Qz3321 Qz31a2 Qz2ec5 Qz308b Qz3098 Qz308a Qz2ec7 Qz3072 Qz309f Qz3062 Qz30e2 Qz980 Qz1ba7 Qzf20 Qzf Qz352 Qz981 Qz1b1f Qz18b3 Qz9b.
Import Qz1c6e Qzef0.
Import Qz18b7 Qz2479 Qz305f Qz2ec8 Qz3338 Qz3339 Qz3313 Qz231f.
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
state_frame mid=state_frame x ->evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->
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
End Qz333a.

Module Qz333b.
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
Import Qz276f Qz2770 Qz2479 Qz2487 Qz250d Qz231f Qz1f6a Qz13fc Qzd77 Qz12c Qz33d Qz1b20 Qzd9f Qzfc5 Qz120e Qz1e Qz121e Qz206e Qz497 Qz1aff Qz1b0f Qza0 Qz3336 Qz3337 Qz13fd Qz1ba7 Qzf Qze74 Qz352 Qz35c Qz11ad.
Import Qz3335 Qz333a.
Import Qz2d7 Qz2d9.
Import Qz49c Qz4a4 Qz136 Qz18f Qzb Qz769 Qz1207 Qz1ae7 Qzf0e Qz3c6 Qz122e Qz4a5 Qz2343 Qz277e Qz2771.
Import Qz11e9.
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
assert(Site:Qz1aff.owned_success_layouts u parent bs pl rows n bo arr tx log builder msg fence first).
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
End Qz333b.

Module Qz333c.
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
Import Qz276f Qz2770 Qz2479 Qz2487 Qz250d Qz231f Qz1f6a Qz13fc Qzd77 Qz12c Qz33d Qz1b20 Qzd9f Qzfc5 Qz120e Qz1e Qz121e Qz206e Qz497 Qz1aff Qz1b0f Qza0 Qz3336 Qz3337 Qz13fd Qz1ba7 Qzf Qze74 Qz352 Qz35c Qz11ad.
Import Qz3335 Qz333a.
Import Qz2d7 Qz2d9.
Import Qz49c Qz4a4 Qz136 Qz18f Qzb Qz769 Qz1207 Qz1ae7 Qzf0e Qz3c6 Qz122e Qz4a5 Qz2343 Qz277e Qz2771.
Import Qz1d0 Qz333b Qz247a Qz477 Qz3090 Qz95b Qz2ef.
Import Qz202f Qz2483 Qz2480 Qz1a70 Qz1f6b Qz1a82 Qzf1f Qz96 Qzd80 Qz18e Qz3338 Qz3069 Qz1b21.
Import Qz3322 Qz3084 Qz3087 Qz23b2 Qz306a Qz247e.
Import Qza01 Qz18b3 Qz11e9 Qz307e Qz2ec8 Qz848.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition deposit_reads (s mid:S) bs tx msg child :=
replay_extension s mid bs tx msg \/
(gas_cell mid child 160=panSem.Word(n2w 0) /\caller_table_links mid /\w2n(block_key_address bs)+59<=w2n tx).

Definition history_deposit_effect (s:S) bs tx msg fence first child rec parent prev message cut :=
forall sn mid,reached Qz33d.finish_body s creation_finish_prefix sn ->
state_frame sn=state_frame s ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->cut<=clock mid ->
history_deposit_frame s mid child rec parent prev [] bs tx msg fence first /\
deposit_reads s mid bs tx msg child /\
spendable mid parent+spendable mid child<=spendable s parent+spendable s child.

Definition history_deposit_credit (s:S) bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut :=
forall sn mid,reached Qz33d.finish_body s creation_finish_prefix sn ->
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
evaluate(Qz33d.finish_body,s)=(Some result,t) ->cut<=clock t ->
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
End Qz333c.

Module Qz333d.
Import Qz769.
Import Qz96.
Import Qz12dc.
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

Import extra.
Import Qz1ebd Qz2054 Qz49b Qz49c Qze0d Qzf17 Qz2e9 Qzf11.
Local Opaque guestAst.

Import Qz3330 Qz3332 Qzf1f Qzf11.

Import Qz3333 Qz3334 Qz333c Qz1a7f Qz247e Qz3322.
Section Rollback.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Theorem history_rollback_replay(fin x:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt r z:
finish_entry_facts fin child rec parent prev ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
child_message_links fin child msg ->
lreach Qz33d.finish_body fin site x ->calls_here site(strlit "rollback_child_access")args ->
Qz1d0.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->G call ->
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
w2n rec<=w2n child ->beacon_reads fin bs tx msg ->
(forall sn mid,lreach Qz33d.finish_body fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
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
End Qz333d.

Module Qz333e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzef6 Qzc4 Qz2ef Qz30f Qzf Qzd Qze14 Qze15 Qz17cf Qz47c Qz489 Qz785 Qz505 Qza1 Qza0 Qz483 Qz487 Qz1e3 Qz15 Qz1e Qz1d0.
Open Scope N_scope.
Import Qz17d0 Qz1248 Qz1974 Qz1029 Qze0d Qz2ef Qz1e3 Qz1dd.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.
Import Qz1975 Qz477.
Definition creation_writer f:=bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt") ||bool_decide(f=strlit "state_restore") ||bool_decide(f=strlit "create_finish").
Definition creation_leaf(p:prog 64):bool:=match p with
|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&
invariant_check return_handler(writes_or_reads creation_writer)h
|_=>base_leaf p end.
Example creation_checked:invariant_check creation_leaf(writes_or_reads creation_writer)creation_finish_prefix=true.
Proof. vm_compute;reflexivity. Qed.

Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,state_frame y=state_frame x ->P x ->P y.
Hypothesis store:forall de dv,return_store(panLang.Store de dv)=true ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,creation_writer f=true ->calls_here site f args ->preserves_lexical_invocation root start P site f args.
Local Lemma checked_finish_phrase leaf q:
(forall p,leaf p=true ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P p) ->
invariant_check leaf(writes_or_reads creation_writer)q=true ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Route))as Ms.
refine(mapped_lexical_check q s P leaf (writes_or_reads creation_writer) Ms (fun x y _=>transfer x y) _ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(join_lexical_paths _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(join_lexical_paths _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Path)))as C.
destruct En as(vs & _ & Lookup & _);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D & _ & B & _).
exact(transfer x t(arithmetic_reader_sound 5 f Read vs body ls rt Lookup (set_locals ls(dec_clock x))t o C R) D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(transfer x z);[|exact D|exact B|exact L].
exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Read x z r(proj1(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)))E).
Qed.
Theorem lexical_creation_effects:ProofBatch0063.Qz1248.preserves_lexical_phrase root start P creation_finish_prefix.
Proof.
refine(checked_finish_phrase creation_leaf _ _ creation_checked).
intros p Test.
assert(Cases:base_leaf p=true \/exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args /\
tag=strlit "EvmErr" /\f=strlit "create_finish" /\invariant_check return_handler(writes_or_reads creation_writer)h=true).
{ destruct p;try (left;exact Test).
destruct o as[[[a|] [[tag [key h]]|]]|];try (left;exact Test).
cbn[creation_leaf]in Test;apply andb_true_iff in Test as[T H];apply andb_true_iff in T as[T F0].
apply bool_decide_spec in T,F0;right;exists tag,key,h,m,l;auto. }
destruct Cases as[B|(tag & key & h & f & args & -> & Tg & -> & H)].
- exact(lexical_read p B).
- subst tag;apply ProofBatch0077.Qz1975.lexical_handled_call;[exact framed|reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase return_handler h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[return_store]in S;try discriminate S;now apply store.
Qed.
End Effects.
End Qz333e.

Module Qz333f.
Import Qza0.
Import Qz333e Qz477 Qzb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz12dc Qz1972 Qz17d0 Qz33d Qz2d0 Qz28a7 Qz377 Qz483 Qz1975 Qz1c45 Qz1ebb Qz1e Qzef6 Qzee9 Qz2ef Qz30f Qz1d0 Qza14 Qza1 Qz2ea6 Qz3212 Qz2ea3 Qz1248 Qz18bb Qzf Qz196f Qz1252 Qz1029 Qz255 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Definition creation_mutators (en:state 64 F) lower (watch:word 64):=
forall site f args x body ls rt r z,(f=strlit "state_restore" \/f=strlit "create_finish") ->
lreach Qz33d.finish_body en site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
G call ->memory call watch=memory en watch ->G z /\memory z watch=memory call watch.

Theorem creation_prefix_word (en z sn mid:state 64 F) r lower watch:
mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n watch+8<=scratchStart ->payment_finish_frames en bs tx msg fence first ->
creation_mutators en lower watch ->
evaluate(Qz33d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
lreach Qz33d.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->memory mid watch=memory en watch.
Proof.
intros M EmptyAtEntry Owned Room BelowWatch (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation) Other Run Flow Cut Init Path Same0 Prefix.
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
assert(Time:forall p x o y,reached Qz33d.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qz1248.preserves_lexical_phrase Qz33d.finish_body en P creation_finish_prefix).
{ refine(lexical_creation_effects Qz33d.finish_body en P M Move _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals F) E)|exact(f_equal (@memaddrs 64 F) E)|exact(f_equal (@be 64 F) E)].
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
intros R;assert(Choice:finish_layout x f args \/step (set_locals ls(dec_clock x)) y).
{ assert(Cases:classify_finish f=finish_local \/f=strlit "state_restore" \/f=strlit "create_finish").
{ unfold creation_writer in Pick;repeat rewrite orb_true_iff in Pick.
destruct Pick as[[[H|H]|H]|H];apply bool_decide_spec in H;subst f;auto;left;reflexivity. }
destruct Cases as[Local|Mut].
- left;unfold finish_layout;rewrite Local;exact(finish_frame_lexical en x site kid rec parent(proj1 M) Active Cur Par Fk Fp Lex).
- right;intros (Rg & Same).
destruct(Other site f args x body ls rt o y Mut Lex Here Enter Body End (Time _ _ _ _ Inside Body) Rg Same)as(Gy & W).
exact(conj Gy(eq_trans W Same)). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Scratch body (set_locals ls(dec_clock x)) y o Mx
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
assert(Ps:P sn).
{ apply(Move en sn);[exact(f_equal (@memory_globals F) Same0)|exact(f_equal (@memaddrs 64 F) Same0)|exact(f_equal (@be 64 F) Same0)|exact(Intro en M(conj Init eq_refl))]. }
exact(proj2(Get mid(Plan sn None mid Path Ps Prefix I))).
Qed.
End Body.
End Qz333f.

Module Qz3340.
Import Qz333f Qz331f.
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
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.

Theorem creation_prefix_mutators initial (ep en:state 64 F) lower base len watch:
mapped initial ->reached Qz15.entry_call initial child_arm ep ->mapped ep ->
reached child_arm ep Qz33d.finish_body en ->
empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm ->
payment_publications ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ->
payment_finish_frames en bs tx msg fence first ->
88<=w2n base ->24<=len ->w2n base+len<=w2n tx ->contained_word base len watch ->
history_creation_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower watch ->
creation_mutators bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)
Low Size High Cell Create site f args x body ls rt o y Pick Lex Here Enter call Body End Time R Same.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct Pick as[->| ->].
- split.
+ exact(history_child_restores ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+ exact(history_child_restore_word ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R base len Low Size High watch Cell).
- assert(Other:payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y (strlit "create_finish") args).
{
destruct(payment_creation_at_finish en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx) Cur Active Creation Lex Here Enter)as(Ac & Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+ pose proof(entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(payment_other_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
initial site x body ls rt (strlit "create_finish") args o y lower M0 (reached_trans _ _ _ _ _ _ Root Hit) Here Time Mx Owned Room
(reached_global_word _ _ _ _ _ At Empty) Enter Body End
(payment_publications_reach ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm body _ Inside All) Other R).
+ exact(Create site args x body ls rt o y Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End Qz3340.

Module Qz3341.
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
Import Qz18b7 Qzd77 Qz47d Qz190f Qz174c Qz1935 Qz1e Qza0 Qz3315 Qz1a95 Qz30e2 Qzf Qz819 Qz1a0 Qz18b3.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem history_epilogue_words {F}(a ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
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
End Qz3341.

Module Qz3342.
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
Import Qz18b7 Qzd77 Qz47d Qz190f Qz174c Qz1935 Qz1e Qza0 Qz3315 Qz1a95 Qz30e2 Qzf Qz819 Qz1a0 Qz18b3.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qz3302 Qz3341 Qz3313 Qz432 Qz13fc Qz258 Qz1a82.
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
evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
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
End Qz3342.

Module Qz3343.
Import Qz30f.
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
Import Qz18b7 Qzd77 Qz47d Qz190f Qz174c Qz1935 Qz1e Qza0 Qz3315 Qz1a95 Qz30e2 Qzf Qz819 Qz1a0 Qz18b3.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qz3302 Qz3342 Qz13fc Qz2ef Qz1e3 Qz1029 Qz1ebb Qz33d Qz477 Qz2056 Qz2054 Qze0d Qzf17.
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
forall sn mid,lreach Qz33d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->covered mid.

Lemma covered_finish_sites (en x:state 64 F) site f args:
mapped en ->covered en ->creation_coverage en ->
f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success" ->
lreach Qz33d.finish_body en site x ->calls_here site f args ->covered x.
Proof.
intros M C Pre K At Here.
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qze0d.reached_byte_order _ _ _ _ Path)as Byte.
assert(Step:forall sn mid,lreach Qz33d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->memory x=memory mid ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k) ->covered x).
{ intros sn mid Lex E Ch Run Mem Keys.
assert(S:mapped sn)by(change(mapped(state_frame sn));now rewrite E).
refine(covered_switch mid x (mapped_preserved _ _ _ _ Run S) X _ Mem Keys (Pre sn mid Lex E Ch Run)).
rewrite Byte,(Qzf17.evaluated_byte_order _ _ _ _ Run).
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
End Qz3343.

Module Qz3344.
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
End Qz3344.

Module Qz3345.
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

Import Qzd80 Qz18b7 Qz1a70 Qzd77 Qz2d0 Qzef0 Qz2ec8 Qz307e Qz18d2 Qzd81 Qza01 Qz848.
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
Import Qz1978 Qz1b4f Qz1b50 Qz192b Qz1b51 Qz18bb Qzd81 Qza12 Qz819 Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz2ef Qz30f Qz1029 Qzb Qz12dc Qz12c Qz136 Qz9b Qz3c6 Qz1a0 Qzd.
Open Scope N_scope.
Import Qz192b Qz1aef Qzed Qz1c6 Qzd9f Qz2d7 Qz257 Qz1b4e.
Import Qz1b55 Qz1afe Qz1afd Qz496 Qz96 Qz248 Qz1b52.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++success_heap_helpers).
Local Example body_checks:arena_check success_heap_table success=true /\
forallb(fun key=>forallb(Qz257.entry_ok key merge_allow)(functions guestAst) &&
Qz257.keeps_key key merge_allow success)log_registered_keys=true.
Proof. vm_compute;split;reflexivity. Qed.


Import Qz331e Qz3344 Qz3302 Qz1e3 Qz9b Qz331f Qz2068 Qz1ebd Qz377 Qz11e9 Qz1723 Qz18d2.
Section Body.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma nonempty_success (en x z:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt r:
finish_entry_facts en child rec parent prev ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
lreach (function_body guestFn_finish_child) en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
Qz1d0.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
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
apply andb_true_iff in OK as(Closed & Check);exact(Qz257.run_keeps_key key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body).
Qed.
End Body.
End Qz3345.

Module Qz3346.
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

Definition finish_rows(en:state 64 HostMemory.HostMemory) lower :=
forall site f args x body ls rt r z,
(f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success") ->
lreach Qz33d.finish_body en site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->G call ->
forall ev,active_child x ev ->
if bool_decide(f=strlit "rollback_child_access") then
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
payment_rollback_post bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns call z
else ~empty_merge_input call ev ->payment_merge_post bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call.



End Driver.
End Qz3346.

Module Qz3347.
Import Qz206 Qzf38 Qzf33 Qz1ae5.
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
Import Qz47d Qz1a9a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1a96 Qzf1f Qz136 Qz3217 Qz2ea6 Qz305f Qzd9f Qz12c Qz332e Qz18bb Qz1928.

Lemma history_epilogue_child {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor child:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->caller_table_links x ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Qz47d.epilogue_call,x)=(None,ep) ->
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
evaluate(Qz47d.epilogue_call,a)=(None,ep) ->state_frame en=state_frame ep ->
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
End Qz3347.

Module Qz3348.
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



End Driver.
End Qz3348.

Module Qz3349.
Import Qz1c44 Qz1abe Qz1a82 Qz293d.
Import Qz3343 Qz3342.
Import Qz3345 Qza01.
Import Qz333d Qz333c Qz1a7f Qz3322 Qz477.
Import Qz18c0.
Import Qzf0e.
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

Import Qz3347 Qz3348 Qz331f Qz2ea4 Qzf1f.
Import Qz2ec8 Qz2893 Qz1a7f Qz3339 Qz1a81.
Lemma history_entry_reads {F}(start head a ep en:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor child slot
(Live:state 64 F->Prop) lower:
mapped head ->reached driver head frame_finish_select a ->
creation_journal_bounds bs tx log bo arr floor ->caller_table_links a ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall u,payment_origin Live head u lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first u frames) ->
payment_origin Live head a lower ->(forall x,state_frame x=state_frame a ->Live x) ->
evaluate(Qz47d.epilogue_call,a)=(None,ep) ->state_frame en=state_frame ep ->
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
forall sn mid,lreach Qz33d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->lower+1<=clock mid ->
covered_reads dir (w2n arr+128) (w2n tx) owns mid.

Definition prepared_finish_inputs (start s ep:state 64 HostMemory.HostMemory) lower :=
forall pre,live_history L s pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached child_arm ep Qz33d.finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) Qz33d.finish_body en ->state_frame en=state_frame ep ->
epilogue_protected pre en ->mapped en ->
evaluate(Qz33d.finish_body,en)=(r,z) ->finish_or_error r ->lower+1<=clock z ->G en ->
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
payment_origin L head a lower ->L a ->evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns head lower sel ->
(forall en z result child rec parent prev,
state_frame en=state_frame ep ->reached driver head Qz33d.finish_body en ->mapped en ->caller_table_links en ->
evaluate(Qz33d.finish_body,en)=(result,z) ->lower<=clock z ->finish_entry_facts en child rec parent prev ->
forall sn mid,lreach Qz33d.finish_body en creation_finish_prefix sn ->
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
{ assert(Advance:forall sn mid,lreach Qz33d.finish_body en creation_finish_prefix sn ->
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
End Qz3349.

Module Qz334a.
Import Qz1a0.

Import Qz2ea5 Qz333d Qz2ea4.
Import Qz333f Qz3340 Qz331f Qz3349 Qz3342 Qz3087 Qz3343 Qz3217 Qz1a82 Qz477 Qz432 Qz13fc Qz258.
Import SourceSemantics.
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

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem creation_covered start s lower (sel:word 64->N->Prop):
mapped start ->reached Qz15.entry_call start driver s ->
(forall a,reached driver s frame_finish_select a ->creation_journal_names a log ->
payment_publications a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns frame_finish_select) ->
(forall base len,sel base len ->88<=w2n base /\24<=len) ->(forall base len,sel base len ->owns base len) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower+1<=clock b ->payment_origin L s a lower ->
L a ->covered_reads dir (w2n arr+128) (w2n tx) sel a ->
forall ep,evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->
prepared_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s ep lower.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Body Heads a b At Done E Cut Origin (Ga & Sa) Read ep Epi Kind Path Arm Ge
pre Hist On T Ready en r z HereEn Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero Kid ReadsEn Packet
sn mid Lex E0 K Ch R0 Cost.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Storage a Origin)as(frames & Head).
pose proof(covered_limit _ _ _ _ _ Read)as Keep.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds (proj2 Ga) Head Epi)
as(Links & Protected & Move).
assert(Frames:payment_finish_frames en bs tx msg fence first).
{ destruct Origin as(x & Past & Enabled & Tick & Same & H).
pose proof(proj1(Heads x H Enabled Tick))as(Bank & Keys).
exact(payment_finish_head start x a ep en bs tx msg fence first (proj1 Ma) Same Bank
(payment_active_key bs tx msg fence first x Keys) Epi Kind Entry Protected). }
pose proof(reached_trans _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:empty_word a)by(destruct Sa as(_ & _ & _ & _ & _ & _ & _ & Empty & _);exact Empty).
assert(Cov:covered_reads dir (w2n arr+128) (w2n tx) sel en).
{ apply(covered_same _ _ _ _ ep en Entry).
exact(covered_epilogue dir tx (w2n arr+128) sel a ep bs pl rows n bo arr log buf msg fence first frames floor Ma
(proj2 Ga) Bounds Head Epi Sizes Read). }
enough(C:covered_reads dir (w2n arr+128) (w2n tx) sel mid).
{ destruct C as(h0 & ps & rs & zs & ix & Ptr & Fr & RegionSpan).
exists h0,ps,rs,zs,ix;split;[exact Ptr|split;[exact Fr|]].
intros p len Piece;destruct(RegionSpan p len Piece)as(Pick & RegionBounds).
exact(conj(Incl p len Pick)RegionBounds). }
destruct(deposit_prefix_growth en sn mid Men E0 R0)as(Dom & Grow).
destruct(evaluate_invariants _ _ _ _ R0)as(_ & _ & Byte & _).
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite E0).
refine(covered_band dir tx (w2n arr+128) sel en mid Men Cov _ Dom
(eq_trans Byte(f_equal be E0)) _ _ _).
- intros h H.
destruct(proj1(proj1 Gn))as(hp & _ & _ & _ & Ptr & _ & Max & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Grow (w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top & Stop & Gt & _).
exists top;auto.
- rewrite <-(f_equal globals E0:globals sn=globals en).
refine(full_globals_sound _ _ (preserves_key_sound _ 18) _ _ sn mid _ (proj1 Ms) R0);vm_compute;reflexivity.
- rewrite <-(f_equal globals E0:globals sn=globals en).
refine(full_globals_sound _ _ (preserves_key_sound _ 18) _ _ sn mid _ (proj1 Ms) R0);vm_compute;reflexivity.
- intros base len Pick LowBase High p Cell.
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max & _ & Tx & Fence & Msg & Fit & _).
change(w2n hp<=scratchStart)in Max;unfold contained_word in Cell;lia. }
refine(creation_prefix_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z sn mid r lower p
Men (reached_global_word _ _ _ _ _ ToEn Empty) (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Below Frames _
Run Flow ltac:(lia) Gn Lex E0 R0).
assert(Restore:history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(history_epilogue_start bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma (proj2 Ga) Bounds Head (proj2(proj1 Ga)) Keep Epi)as Seed0.
pose proof Sa as(ev & slot & Fr & _ & _ & Act & _).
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
refine(creation_prefix_mutators bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower base len p M0 (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Path))
(mapped_preserved _ _ _ _ Epi Ma) HereEn (reached_global_word _ _ _ _ _ ToEn Empty)
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Cover Bounds Restore All Frames (proj1(Sizes base len Pick))
(proj2(Sizes base len Pick)) High Cell _).
exact(proj2(Body a b At Done E ltac:(lia) Origin (conj Ga Sa) ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow ltac:(lia) Gn Frames)base len p Pick LowBase High Cell).
Qed.
End Driver.
End Qz334a.

Module Qz334b.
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
Import Qzd80 Qz18b7 Qz247f Qz2206 Qz2481 Qz2482 Qz247e Qz2774 Qz2775 Qz2480 Qz2483 Qz1a70 Qz1a82 Qzd77 Qz12c Qzd Qzb Qz1a86 Qz190f Qz247d Qz4a9 Qz4a3 Qz477 Qz33d Qz174a Qz96 Qz136 Qz378 Qz36a Qzd9f Qz314 Qz281 Qz1e Qz36b Qz1d0 Qza0 Qza1 Qz333c Qz3322 Qz3323 Qz3339 Qz1a95 Qz2ec7 Qz3097 Qz309b Qz1ba7 Qz169b Qzf Qz352 Qz35c Qz18b3.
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
(forall sn mid,reached Qz33d.finish_body s creation_finish_prefix sn ->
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
End Qz334b.

Module Qz334c.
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
Import Qzd80 Qz21dd Qz2780 Qz2482 Qz276c Qz251e Qz1a70 Qz1a82 Qz23b2 Qz231f Qz1f71 Qzd77 Qz12c Qzd Qzb Qz190f Qz477 Qz33d Qz96 Qz136 Qzd9f Qz1e Qz1d0 Qza0 Qza1 Qz333c Qz334b Qz333a Qz3322 Qz2ea1 Qz2ea3 Qz1a8b Qz2ec7 Qz1ba7 Qz1b21 Qzd81 Qz1a68 Qzf Qz819 Qz352 Qz35c Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.
Import Qza01 Qz3075.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition history_publication_effect (en mid:T) child (rec:word 64) message bs tx msg fence first (frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached Qz33d.finish_body en (function_body guestFn_set_code)x ->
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
(forall sn mid,reached Qz33d.finish_body en creation_finish_prefix sn ->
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
End Qz334c.

Module Qz334d.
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

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition history_setter_at (en:state 64 HostMemory.HostMemory) lower (GoalAt:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->Prop):=
forall u v hp len rv,reached Qz33d.finish_body en(function_body guestFn_set_code)u ->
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start driver s ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->creation_journal_bounds bs tx log bo arr floor ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall b len,sel b len ->owns b len) ->
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall en,reached driver s Qz33d.finish_body en ->creation_journal_names en log ->
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
contained_word base len p ->
history_code_accounts Qz33d.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->
(forall en,reached driver s Qz33d.finish_body en ->creation_journal_names en log ->
history_setter_at en lower history_setter_heap) ->
(forall en,reached driver s Qz33d.finish_body en ->creation_journal_names en log ->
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
2:{ refine(history_set_code_word start en lower Qz33d.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first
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
refine(history_code_updates Qz33d.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first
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
End Qz334d.

Module Qz334e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1cd5 Qz20af Qz25e9 Qz12c Qz200 Qz274 Qz206 Qz203 Qzc4 Qz13d6 Qz2ef Qzeb Qz1928 Qz1c02 Qza0 Qz2eec Qz30e3 Qz31f0 Qza12 Qz6f Qz1a0.
Import Qz45e Qz207 Qzd6c Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1d0 Qz32fa Qz32fb Qz32fd Qz32fe Qz3043 Qz2ea5 Qz31a3 Qz31f1 Qzf Qz15.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz32bb Qz31cc Qz32ff.

(* The last completed iteration may end exactly at lower+1. Use its
   cache motion before weakening to the strict relocation interface. *)
Theorem inclusive_prefix_relocations input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start driver head ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
payment_meter_origin head lower Live ->storage_buffers head (lower+1+1) Live ->
motion_writer_steps start head (lower+1) bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
live_history Live head x ->protected_driver start bs pl rows n bo arr tx log buf msg fence first x) ->
forall last,live_history Live head last ->lower<clock last ->history_relocations head (clock last-1).
Proof.
intros D start M Site U P Front Before After Fuel Buff Writers Heads last Past Time.
set(cut:=clock last-1).
assert(Bound:lower<=cut)by(unfold cut;lia).
assert(Ready:forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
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
destruct(Qz2df.frame_loop_enter x On)as(w & Guard & NZ & Cl).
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
End Qz334e.

Module Qz334f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz20b3 Qz20b7 Qz2119 Qz20b2 Qz20eb Qz1f71 Qz12c Qz206 Qz207 Qzd9f Qz26 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qzeb Qz1d0 Qz2ea5 Qz3043 Qz3038 Qzf Qz15 Qz6f Qz379 Qzaf Qzd Qz45f Qz32fa Qz30c Qz7cd Qz1e3 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The history call gets the same 30M allowance as the beacon. Use its
   meter only on completed edges of the live prefix. A writer may consult
   the meter on its input, never on its own result. *)
Definition history_meter_edges {F}(start head:state 64 F) lower (Live Extra:state 64 F->Prop):=
forall x y,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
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
mapped start ->reached Qz15.entry_call start driver head ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
metered_head(initial_frames head) ->lower<=limit ->
(forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->limit<clock x ->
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
(Qzf58.prefix_next head x y Past On Run)));lia.
- pose proof(IH (cut+1) ltac:(lia) ltac:(lia))as Older.
pose proof(meter_past head (cut+1) Seed Older)as Prev.
assert(LocalSteps:local_meter_steps start head cut).
{ apply(writer_meter_sound input ctxt s0 k head cut D M Root
(fun x Pr On Time=>proj2(Earlier x Pr On ltac:(lia)))).
intros x y Pr On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
+ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(proj1(Earlier y (Qzf58.prefix_next head x y Pr On Run) Next ltac:(lia)))as H.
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
End Qz334f.

Module Qz3350.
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

Import Qz26ad Qz270d Qz2b80 Qz14ff Qzc42 Qzc46.


Import Qz2ba5 Qz2b8e Qz2bc2 Qz1566 Qz2b82 Qz2b8d.

Import Qz2bb1 Qz2b81 Qz1445 Qz19fb Qz1446.

Import Qz2bc3 Qz2bb0 Qz1e.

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
End Qz3350.

Module Qz3351.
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
Import Qz1cd1 Qz1cd5 Qz2607 Qz25e9 Qz257 Qz206 Qz207 Qz13d6 Qzf58 Qz70 Qz1e Qz2ef Qz30e3 Qzf Qz819 Qza12 Qz1a0.
Import Qz3172 Qz30f0 Qz21cc Qzc46 Qzf0f Qza0f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3173.
(* Track every older segment in one statement. The active cache may
   move repeatedly before the exact finishing iteration. *)
Theorem history_cache_prefix (head:S) lower tx packet old:
mapped head ->w2n tx<=w2n packet ->
(exists ws,witness_storage_cache head tx ws old) ->
(forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
exists ws item,live_cache x ws item) ->
packet_growth head lower packet ->
forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
forall ws item,live_cache x ws item ->cache_separation_step tx old item.
Proof.
intros M C (w0 & First) Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next (hp & _ & _ & _ & _ & New).
rewrite(same_history_item head tx hp w0 w old next First New).
intros p k _ _ _ Clear;exact Clear.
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
intros p k L W Bound Clear.
exact(Carry p k L W ltac:(lia)(IH ws item Cache p k L W Bound Clear)).
+ pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
End Qz3351.

Module Qz3352.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz96 Qz26c8 Qz1574 Qz166b Qz26d5 Qz26d2.
Import Qz3307 Qz2bb0 Qz32f8 Qz2b8d Qz176e Qz1a3a Qz2aac Qz26c2 Qz19b9 Qz26c5 Qz2a9e Qz1568 Qz2135 Qza0 Qzf20 Qz19cd Qz14f9 Qz3306 Qzd77 Qzd80 Qz819.
Import HostMemory.
Import Qzd7d Qz1a0.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma history_limits_frame (s t:S) dir tx:
state_frame t=state_frame s ->history_scan_limits s dir tx ->history_scan_limits t dir tx.
Proof.
intros E (L & h & ps & rs & zs & D & Gap).
split;[exact(history_limit_same s t dir _ E L)|].
exists h,ps,rs,zs;split;[exact(catalog_directory_same_frame s t h dir ps rs zs E D)|exact Gap].
Qed.

(* Bound the original lists by tx and the read pieces by the later fence.
   This permits records populated in the preceding system call. *)
Theorem history_scan_slab (s:S)bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64)
msg fence first hp sources:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let bytes:=w2n stop-w2n packet in
runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
history_scan_limits s dir tx ->
runtime_tables_owning s bs tx msg fence first(fun b len=>owns b len \/storage_iterator_segments sources b len) ->
(forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p) ->
heap_ptr_at s hp ->w2n msg+176<=w2n packet ->message_warm_order s msg ->
source_carry s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence (w2n hp-w2n fence)
(storage_iterator_segments sources).
Proof.
intros owns bytes Packet (Reads & h & ps & rs & zs & D & End) Tables Above Ptr Room (A & K).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & _).
pose proof(history_catalog_meet s bs pl rows n bo arr tx log buf cell dir floor packet bytes (w2n tx) (w2n fence)
Packet Reads ltac:(lia))as Together.
assert(Gap:history_zone_gap s dir fence (dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(End ad j b len R Z);pose proof(w2n_lt b);unfold segment_apart in *;lia. }
split.
- exact(register_scan_from_warm_order_slab s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp
(runtime_base s bs tx msg fence first owns _ Tables) (or_intror(conj eq_refl eq_refl)) ltac:(lia) Ptr
(history_bounded_scan s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Together Gap) A K).
- split;[exact Tables|split;[intros b k a J C;reflexivity|]].
refine(kai_seed s bs pl rows n bo arr tx log buf cell dir floor (w2n fence) sources _ Above).
destruct Together as(top & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (_ & Limit) & _).
exists top,parts,records,zones,old,fresh,index;do 17(split;[assumption|]);exact Limit.
Qed.
End Qz3352.

Module Qz3353.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd80 Qzd77 Qzd7d Qz172a Qz176e Qz1210 Qz19b9 Qz26c5 Qz26c9 Qz1574 Qza0 Qz3307 Qz3352 Qzf20 Qza12 Qz2135 Qz17b6 Qz1a0 Qz2aaf Qz18ca.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Freeze the reservation and the write footprint together. The iterator
   can be selected later, after the account-scan witnesses are known. *)
Definition history_source_publication (t before:S)bs pl rows n bo arr tx log buf msg fence first packet stop :=
runtime_tables_owning t bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) /\
memaddrs before=memaddrs t /\be before=be t /\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) /\
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals t)k).

Theorem history_source_seed (tailfin before b:S)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 sources:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
runtime_lookup_layout tailfin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
storage_iterator_rows tailfin hp0 sources(storage_iterator_segments sources) ->
heap_ptr_at tailfin hp0 ->
(forall r,List.In r sources ->table_bytes r=32 ->
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)((old++fresh)++warm))r) ->
(forall r,List.In r sources ->table_bytes r=32 ->w2n packet+96<=w2n(table_address r)) ->
96<=bytes ->w2n msg+176<=w2n packet ->
runtime_registered_packet b bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
history_scan_limits before dir tx ->message_warm_order b msg ->
state_frame b=state_frame before ->
(forall p k,storage_iterator_segments sources p k ->w2n packet+96<=w2n p /\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\
source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence (w2n hp0-w2n fence) (storage_iterator_segments sources).
Proof.
intros owns bytes (Tables & Db & Bb & Keep & Keys) Layout Rows H0 Sep Floor Len Msg Packet Limits Warm Frame.
pose proof Tables as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & _).
assert(Own:owns packet bytes)by(right;auto).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(Hb:heap_ptr_at before hp0)by(unfold heap_ptr_at in *;rewrite Keys by(cbn;tauto);exact H0).
set(ext:=fun p k=>owns p k \/ storage_iterator_segments sources p k).
pose proof(tailfin_ext_runtime tailfin tailfin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm sources hp0 _ owns
Tables Layout eq_refl eq_refl eq_refl Sep Rows H0)as Et.
pose proof(publish_runtime_tables tailfin before bs tx msg fence first ext packet bytes Et (or_introl Own) Len ltac:(lia) ltac:(lia) Msg Fit
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Db Bb Keep)as Eb.

assert(Above:forall p k,storage_iterator_segments sources p k ->w2n packet+96<=w2n p).
{ intros p k (r & I & W & J);pose proof(reusable_table_start tailfin hp0 r p k (proj1(Rows r I W)) J);pose proof(Floor r I W);lia. }
split.
- intros p k J;split;[exact(Above p k J)|].
pose proof(proj2(proj2(storage_segments_in_heap tailfin hp0 sources _ Rows H0 p k J))hp0 H0);lia.
- assert(Ptr:heap_ptr_at b hp0).
{ change(heap_ptr_at(state_frame b)hp0);rewrite Frame;exact Hb. }
refine(history_scan_slab b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources
Packet (history_limits_frame before b dir tx Frame Limits)
(runtime_tables_frame before b bs tx msg fence first ext Frame Eb) _ Ptr Msg Warm).
intros p k J;pose proof(Above p k J);lia.
Qed.
End Qz3353.

Module Qz3354.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz96 Qz26c8 Qz1574 Qza0 Qzf20 Qz819 Qz166b Qz26d5 Qz2135 Qz26d2.
Open Scope N_scope.

(* The output stores preserve the outer directory unconditionally.
   Only the inner rows need an additional packet separation proof. *)
Definition iterator_publication {F}(t before:state 64 F) tx packet :=
storage_outer_snapshot t before tx /\
FLOOKUP(globals before)(strlit "ts")=Some(ValWord tx) /\
forall p len a,segment_apart p len packet 96 ->contained_word p len a ->
memory before a=memory t a.

Lemma publish_history_iterator {F}(t before:state 64 F)bs tx msg fence first owns packet bytes:
runtime_tables_owning t bs tx msg fence first owns ->owns packet bytes ->
96<=bytes ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->
memaddrs before=memaddrs t ->be before=be t ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals t)k) ->
iterator_publication t before tx packet.
Proof.
intros Tables Own Len Room Fit Dom Byte Keep Keys.
pose proof Tables as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & _).
split.
- exact(conj Dom(conj Byte(publish_outer_words t before bs tx msg fence first owns packet bytes
Tables Own Len ltac:(lia) ltac:(lia) Room Fit Keep))).
- split;[rewrite Keys by(cbn;tauto);exact Ts|].
intros p len a Gap (Lo & Hi);apply Keep;intros i I E;subst a.
rewrite frame_slot_offset in Lo,Hi by lia;unfold segment_apart in Gap;lia.
Qed.

Theorem history_iterator_at_builder {F}(t before b:state 64 F)tx packet hp outer sources:
iterator_publication t before tx packet ->state_frame b=state_frame before ->
storage_iterator_directory t tx hp outer sources ->
storage_iterator_rows t hp sources(storage_iterator_segments sources) ->
storage_iterator_directory b tx hp outer sources /\
((forall p len,storage_iterator_segments sources p len ->segment_apart p len packet 96) ->
storage_iterator_rows b hp sources(storage_iterator_segments sources)).
Proof.
intros (Snap & Ts & Keep) Frame Directory Rows.
pose proof(storage_iterator_directory_snapshot t before tx hp outer sources Directory Snap Ts)as AtBefore.
split.
- refine(storage_iterator_directory_snapshot before b tx hp outer sources AtBefore
(storage_outer_snapshot_frame before before b tx Frame (storage_outer_snapshot_start before tx)) _).
change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx));now rewrite Frame.
- intro Clear;refine(storage_iterator_rows_frame before b hp sources _ Frame _).
refine(storage_iterator_rows_kept t before hp sources _ Rows (proj1 Snap)(proj1(proj2 Snap)) _).
intros p len a J;exact(Keep p len a (Clear p len J)).
Qed.

Lemma history_iterator_after_accounts {F}(b mid:state 64 F)tx hp outer sources (Y:word 64->N->Prop):
storage_iterator_directory b tx hp outer sources ->
storage_iterator_rows b hp sources(storage_iterator_segments sources) ->
storage_outer_snapshot b mid tx ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord tx) ->
(forall p len,storage_iterator_segments sources p len ->Y p len) ->
owns_kept(storage_iterator_segments sources)b mid ->
storage_iterator_directory mid tx hp outer sources /\storage_iterator_rows mid hp sources Y.
Proof.
intros Directory Rows Snap Ts Incl Keep.
exact(conj(storage_iterator_directory_snapshot b mid tx hp outer sources Directory Snap Ts)
(storage_iterator_rows_extend b mid hp sources _ Y Rows (proj1 Snap)(proj1(proj2 Snap)) Incl Keep)).
Qed.
End Qz3354.

Module Qz3355.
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
Import Qz1f65 Qzd77 Qz1935 Qz30e2 Qz3062 Qz1934 Qz15fd Qza12.
Open Scope N_scope.

(* The directory can admit extra registered tables. Intersect the two
   registries at the actual transaction slot, so the floor proof can use
   its own witnesses without losing the cache and suspended-frame gaps. *)
Theorem history_floor_meet {F}(x:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames low:
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
(exists addr,floored_live x bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first low) ->
exists address lo prior,w2n tx<=lo /\low<=lo /\
rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\
pointer_floor lo prior /\
registered_gap x prior (packet_observed bs tx msg fence first x frames lo).
Proof.
intros(_ & _ & _ & address & old & prior & Lower & Live & Floor & Gap)
(addr & other & Second & High).
assert(addr=address).
{ pose proof Live as(_ & _ & _ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _).
pose proof Second as(_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(intersect_storage x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior other Live Second)
as(small & Meet & Spec).
exists address,(N.max old low),small;split;[lia|split;[lia|split;[exact Meet|split]]].
- intros p J;destruct(proj1(Spec p)J)as(A & B);exact(N.max_lub _ _ _ (Floor p A)(High p B)).
- intros hp q H R J b len c k Ob S.
refine(Gap hp q H R (proj1(proj1(Spec _)J)) b len c k _ S).
destruct Ob as[A|(Above & Tail)];[now left|right;split;[lia|exact Tail]].
Qed.
End Qz3355.

Module Qz3356.
Import Qz3355.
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
Import Qzd80 Qz1f0b Qz1cd5 Qz20f7 Qz193b Qz1a70 Qz1a82 Qz2312 Qzd77 Qz12c Qz47d Qz257 Qz1e Qz2e75 Qz30e3 Qz30e2 Qzf Qz819 Qza12 Qz9c3 Qz1a0.
Import Qz18b7 Qz190f Qz848 Qz1935 Qz26d8 Qzd6c Qz21cc Qz3062 Qz1934 Qz1a9c.
Import Qz18b3 Qz15fd Qzd81.
Import list.
Import extra.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Use the same registered addresses for the journal replay and for
   choosing the rows that the storage iterator can visit. *)
Theorem history_replay_rows {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,y) ->group_pass x y log ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
forall low,(exists addr,floored_live x bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first low) ->
exists address lo,low<=lo /\

selected_live bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first
(fun r=>forall ws item,live_cache x ws item ->apart_from(instance_segments r)item) y lo.
Proof.
intros M Links (Before & After & Bo & Arr & _) Run Pass
Store low Extra.
pose proof Store as((ws & item & Gaps & Placed & Live & Rt) & _).
destruct(history_floor_meet x bs pl rows n bo arr tx log buf msg fence first frames low Store Extra)
as(address & lo & prior & Lower & High & Rx & Floor & Gap).
pose (builder:=BuilderKeyBuffer buf).
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof Rx as(rn & inner & _ & _ & Dir & _ & Tables & _).
pose proof Tables as(h & os & fs & wm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
pose proof(registered_replay x y bs pl rows n bo arr tx log address builder msg fence first prior M ltac:(lia) Ord Low Regs Before ltac:(lia) Run Rx)as Ry.
destruct(registered_replay_rows y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L & Rows & Only).
exists address,lo;split;[exact High|exists L;split;[exact Rows|]].
intros r I w q Fresh c k b len S Seg.
destruct(live_cache_unique x ws item w q Live Fresh)as(-> & ->).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & old & fresh & warm & Layout) & _ & ExtY & _) & _).
pose proof(proj1(proj1(proj1(ExtY top old fresh warm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
assert(Prev:forall hp row,heap_ptr_at x hp ->reusable_instance_ready x hp row ->
registered_storage_table prior(table_address row) ->forall u j,instance_segments row u j ->segment_apart b len u j).
{ intros hp row P R Reg u j Part.
destruct(N.le_gt_cases (w2n b+len) lo)as[Small|Large].
- pose proof(proj1(inner_segment_span x hp row u j R Part)).
pose proof(Floor _ Reg);left;lia.
- apply(Gap hp row P R Reg b len u j);[|exact Part].
right;split;[lia|exists ws,item;auto]. }
pose proof(proj2(replay_protected_region x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len
Rx Rt (or_intror(or_intror Seg)) Pass Prev)top r(proj1 Layout)Ready(Only r I)c k S)as Clear.
unfold segment_apart in Clear|-*;tauto.
Qed.
End Qz3356.

Module Qz3357.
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
Import Qzd80 Qz1f0b Qz1cd5 Qz20f7 Qz193b Qz1a70 Qz1a82 Qz2312 Qzd77 Qz12c Qz47d Qz257 Qz1e Qz2e75 Qz30e3 Qz30e2 Qzf Qz819 Qza12 Qz9c3 Qz1a0.
Import Qz3356 Qz26d8 Qz26d5 Qz2135 Qz1210 Qz172a Qz280 Qz1d0 Qza0 Qz18b3 Qz190f Qz21cc Qzd81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition history_iterator_at {F}(low:N)(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
exists hp0 outer sources hp old fresh warm,
heap_ptr_at t hp0 /\storage_iterator_directory t tx hp0 outer sources /\
storage_iterator_rows t hp0 sources(storage_iterator_segments sources) /\
(forall w q,live_cache before w q ->apart_from(storage_iterator_segments sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
runtime_lookup_layout t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm /\
forall row,List.In row sources ->table_bytes row=32 ->
low<=w2n(table_address row) /\
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)((old++fresh)++warm))row.

Definition history_iterator {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
forall low,(exists addr,floored_live x bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first low) ->
history_iterator_at low t before bs pl rows n bo arr tx log buf msg fence first.

Lemma history_iterator_back {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:
history_iterator x t t bs pl rows n bo arr tx log buf msg fence first ->
(forall w q,live_cache before w q ->live_cache t w q) ->
history_iterator x t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Initial Back low Extra;destruct(Initial low Extra)as(h & outer & src & hp & o & f & a & Ptr & Dir & Ready & Clear & Other).
exists h,outer,src,hp,o,f,a.
exact(conj Ptr(conj Dir(conj Ready(conj (fun w q Q=>Clear w q(Back w q Q)) Other)))).
Qed.

(* Return a single iterator directory. Its inner rows are simultaneously
   separate from one another, the runtime tables and the live cache. *)
Theorem history_return_rows {F}(x ep fin t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor ws item:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,ep) ->group_pass x ep log ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(root_finish,ep)=(None,fin) ->state_frame t=state_frame fin ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
live_cache x ws item ->live_cache t ws item ->
history_iterator x t t bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Links Bounds Epi Pass Store Root End Bs Ts Old New low Extra.
destruct(history_replay_rows x ep bs pl rows n bo arr tx log buf msg fence first frames floor M Links Bounds Epi Pass Store low Extra)
as(address & lo & Low & Live).
pose (Good:=fun r=>forall w q,live_cache x w q ->apart_from(instance_segments r)q).
destruct(selected_live_heap bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first Good t lo
(or_intror(ex_intro _ ep(ex_intro _ fin(conj(mapped_preserved _ _ _ _ Epi M)(conj Live(conj Root End)))))))
as(s & Safe & Mem & Dom & Byte & Heap).
destruct(selected_return_extract bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first Good t s lo Safe Mem Dom Byte Ts)
as(hp0 & outer & sources & hp & old & fresh & warm & Ptr & Dir & Rows & Peers & Floor & Pair & Layout & Sep).
exists hp0,outer,sources,hp,old,fresh,warm.
assert(H:forall p,heap_ptr_at s p ->heap_ptr_at t p)by(unfold heap_ptr_at;now rewrite Heap).
refine(conj(H _ Ptr)(conj Dir(conj Rows(conj _(conj Floor(conj Pair(conj _ _))))))).
- intros w q Q b len c k (r & I & W & S) B.
destruct(live_cache_unique t ws item w q New Q)as(-> & ->).
exact(Peers r I W ws item Old b len c k S B).
- pose proof Layout as(P & Al & Lim & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(runtime_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout
(H _ P) Al (conj(N.le_refl _)Lim) _ _ Dom Byte _).
+ now rewrite Bs,Bs0.
+ now rewrite Ts,Ts0.
+ intros;now rewrite Mem.
- intros r I W;destruct(Sep r I W)as(High & Clear & _);split;[lia|exact Clear].
Qed.
End Qz3357.

Module Qz3358.
Import Qz2b8e Qz3350.
Import Qz3307 Qz2bb0.
Import Qz2bb2.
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
Import Qz2ba5 Qz3304 Qz3301 Qz30e2 Qz2312 Qz193b Qz1a82 Qz47d Qzd77 Qz280 Qz2de Qz1574 Qz96.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3305.

(* Directory and account-index cells lie below the current transaction.
   Undo can touch an inner storage table, but its header and arrays are
   above the transaction. The final output write starts higher still. *)
End Qz3358.

Module Qz3359.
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

Lemma receipt_history_restore {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->caller_table_links x ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(epilogue_call,x)=(None,ep) ->
caller_table_links ep /\receipt_cache_owner ep bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
preserves_reservations x ep bs tx msg fence first /\
epilogue_protected x ep /\group_pass x ep log /\
exists ws item,live_cache x ws item /\live_cache ep ws item.
Proof.
intros M Bounds Links H Run.
pose proof H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
pose proof State as(_ & _ & _ & _ & (hp & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits) & _).
assert(Reg:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj1(Limits _ _ Reg))as Low.
enough(Parts:caller_table_links ep /\epilogue_protected x ep /\group_pass x ep log /\preserves_reservations x ep bs tx msg fence first).
{ destruct Parts as(Callee & High & Groups & Pass).
destruct(storage_head_epilogue x ep bs pl rows n bo arr tx log buf msg fence first frames M (proj1 Bounds) Low Run
High Groups Pass H)as(A & B).
exact(conj Callee(conj A(conj Pass(conj High(conj Groups B))))). }
destruct(epilogue_exit x ep (proj1 M) Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ split;[exact(caller_table_links_frame x ep Eq Links)|].
exact(conj(epilogue_frame x ep Eq)(conj(pass_frame x ep log Eq)(preserve_reservations_frame x ep _ _ _ _ _ Eq))). }
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Fe Links) Bounds
(rollback_live_frame x e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State)))) W)as(_ & LastLinks & High & Move & Groups).
split;[exact(caller_table_links_frame last ep Fl LastLinks)|].
split;[|split].
- exact(epilogue_trans x e ep (epilogue_frame x e Fe)(epilogue_trans e last ep High(epilogue_frame last ep Fl))).
- apply(pass_end x last ep log Fl).
intros b len extra A B Fit G.
destruct(Groups b len extra A B ltac:(intros p P;apply(Fit p);unfold heap_ptr_at in *;
rewrite (f_equal (@globals 64 F) Fe:globals e=globals x)in P;exact P)
(group_frame x e log b len extra Fe G))as(Next & Keep).
split;[exact Next|intros a I;rewrite Keep by exact I;now rewrite(f_equal (@memory 64 F) Fe:memory e=memory x)].
- exact(preserve_reservations_trans x e ep _ _ _ _ _ (preserve_reservations_frame x e _ _ _ _ _ Fe)
(preserve_reservations_trans e last ep _ _ _ _ _ Move (preserve_reservations_frame last ep _ _ _ _ _ Fl))).
Qed.


Import Qz3358 Qz2ba5 Qz3301 Qz1574.
Import HostMemory.
End Qz3359.

Module Qz335a.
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
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzd8c Qza12 Qz1a0 Qz145a.
Open Scope N_scope.

(* The catalog may use a different reservation for the message. Match
   rows by their actual bindings and retain both exclusion proofs. *)
Lemma message_reservation_join {F}(s:state 64 F)bs tx msg fence first other top
(base extra:word 64->N->Prop):
message_tables_owning s bs tx msg fence first base ->
message_tables_owning s bs tx msg other top extra ->
message_tables_owning s bs tx msg fence first (fun b len=>base b len \/extra b len).
Proof.
intros(h & os & fs & ws & H & A & Cap & BT & TF & FM & MF & FH & B & T & O & R & W & Group & ND & Bounds)
(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wr & G & _ & Fit).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Ready:forall r,List.In r((os++fs)++ws) ->instance_ready s hp r).
{ intros r I;exact(proj1(proj1 Group r I)). }
assert(Live:forall r,List.In r((old++fresh)++warm) ->instance_ready s hp r)
by(intros r I;exact(proj1(proj1 G r I))).
assert(E:os=old).
{ refine(bound_instance_list_unique s hp hp _ _ _ _ O Bl _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now left. }
assert(Fresh:fs=fresh).
{ refine(bound_instance_list_unique s hp hp _ _ _ _ R Tr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now right. }
assert(Warm:ws=warm).
{ refine(bound_instance_list_unique s hp hp _ _ _ _ W Wr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;now right. }
subst old fresh warm.
exists hp,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;split;[exact(proj1(proj1 Group r I))|].
intros b len c k [X|Y];[exact(proj2(proj1 Group r I)b len c k X)|exact(proj2(proj1 G r I)b len c k Y)].
- intros b len [X|Y];[exact(Bounds b len X)|exact(Fit b len Y)].
Qed.
End Qz335a.

Module Qz335b.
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
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzd80 Qz1f0b Qz1f5c Qze8c Qzd77 Qz12c Qzd Qze9e Qzb Qz150d Qz45e Qzd6c Qzed1 Qz2c4 Qz9f5 Qzdde Qz348 Qz7ca Qz1d0 Qz130e Qza0 Qz2e75 Qz30f0 Qz3131 Qz32f1 Qzd8c Qz312 Qz34c Qz1e3 Qzf Qz819 Qza12 Qz15 Qza01 Qz7b0 Qz9f4 Qzc46.
Import Qz1cd5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem system_cache_to_launch input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists en after last frame msg te fence first,
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
reached process_body en process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\lower<=clock last /\
(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\
opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\
message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
(exists before returned out entry,
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\
has_word before(strlit "out")out /\state_frame before=state_frame returned /\
reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
reached message_wrapper entry process_body en /\evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned)) /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache after tx world item /\cache_placed after world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
active_message_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_record_gaps bs tx msg item /\
((evaluate(preparation,after)=(Some(panSem.Return(ValWord frame)),last) /\
exists finish,journal_child_exit true after finish last (ValWord frame)) \/
exists u fin,reached process_child_tail after process_launch_tail u /\
evaluate(process_launch_tail,u)=(Some(panSem.Return(ValWord frame)),fin) /\state_frame last=state_frame fin /\
message_tables_owning u bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) /\
witness_storage_cache u tx world item /\cache_placed u world bs).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo.
destruct(system_cache_open input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en & after & last & frame & msg & te & fence & first & En & At & Ret & Time & Names & Layout & Packet &
Link & Empty & _ & Handle & Input & Caller & tx & log & buf & Bound & Log & Buf & world & item & Work & OriginCache &
Cached & Pl & Gaps & Group & Records & Prefix).
exists en,after,last,frame,msg,te,fence,first.
split;[exact En|split;[exact At|split;[exact Ret|split;[exact Time|split;[exact Names|]]]]].
split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Empty|split;[exact Handle|split;[exact Input|split;[exact Caller|]]]]]]].
exists tx,log,buf;split;[exact Bound|split;[exact Log|split;[exact Buf|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cached|split;[exact Pl|split;[exact Gaps|split;[exact Group|split;[exact Records|]]]]]].
pose proof(proj1 Work)as Start.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
(* This argument only witnesses separation of a low interval.
    The launch conclusion has no dependency on a key-buffer identity. *)
refine(launch_system_cache input ctxt s0 k sys after last lower frame bs pl rows n bo arr tx log buf msg te fence first world item (n2w 0)
D Sys (reached_trans _ _ _ _ _ _ En At) Prior Saved _ Time Layout Link Empty Input Handle Group
(conj Lo Bound) ltac:(lia) (proj1(proj1 Cat)) Work Cached Pl _ (Prefix _ _) Ret).
- rewrite Run;exact Cut.
- intros b len Seg;exact(proj1(Gaps b len Seg)).
- change(0+32<=w2n world);assert(32<=w2n sponge_frontier)by(vm_compute;discriminate);lia.
Qed.
End Qz335b.

Module Qz335c.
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
Import Qzd80 Qz2aeb Qz1f0b Qz1f73 Qzd77 Qzd Qzb Qz150d Qz45e Qz36a Qzd9f Qz2658 Qz2c4 Qz2df Qz7ca Qzda3 Qzeb1 Qz1dd Qz2659 Qz1d0 Qza14 Qz30f0 Qz335a Qz313c Qz30e2 Qz335b Qzd8c Qz312 Qz34c Qz782 Qz1e3 Qzf Qz1966 Qz15 Qza01 Qz1237 Qz1159.
Import Qz2607 Qza0.
Import Qz1cd5 Qzc46.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem system_driver_seed input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
has_word after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
active_message_tables launch bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
reached process_launch_tail launch driver head ->
(exists tailfin final rv,
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
evaluate(driver,head)=(Some(panSem.Return rv),final) /\state_frame tailfin=state_frame final) /\
(forall packet:word 64,w2n tx<=w2n packet ->packet_clear head packet) /\
(exists w q,live_cache sys w q /\witness_storage_cache head tx w q) /\
forall address,launch_rollback_seed head tx log address ->root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head)ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Sys)as C.
destruct(system_cache_to_launch input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en & other & last & frame & m & te & lower0 & top & En & Child & Ret & Time & (_ & M) & Layout & Packet &
Link & Empty & Handle & Input & Caller & tx0 & log0 & buf0 & Bound & J & Buf & world & item & Work & OriginCache &
Cached & Pl & Gaps & Tables & Records & Cases).
assert(other=after).
{ apply(unique_system_preparation sys other after C).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ En Child)(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ Tail(child_tail_preparation_site after)). }
subst other;unfold has_word in M,Msg;rewrite Msg in M;injection M as <-.
rewrite Log in J;injection J as <-.
destruct Cases as[(Fail & _)|(u & z & Launch & Body & Back & Own & W & P)].
{ destruct(driver_requires_prepared after head (path_code _ _ C _ _ Tail)(reached_trans _ _ _ _ _ _ At Head))as(post & Prepared).
destruct(reached_prepared_normal after post (path_code _ _ C _ _ Tail)Prepared)as(mid & Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(unique_system_launch sys u launch C (reached_trans _ _ _ _ _ _ Tail Launch) Site)as Same;subst u.
rewrite Call in Body;injection Body as Ec Ez;subst frame z.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof Own as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T0 & _).
rewrite Ts in T0;injection T0 as <-.
assert(Cover:message_tables_owning launch bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)).
{ apply(message_reservation_join launch bs tx msg fence first lower0 top _ _ Group).
exact(narrow_message_tables launch bs tx msg lower0 top _ (cache_regions world item)(fun _ _ R=>or_intror R) Own). }
assert(U:unpaired_releases_from Qz15.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(S:saved_pair_words Qz15.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Tm:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Site)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(Base:sourceBase<=w2n world)
by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (proj1 Work)).
destruct(quiet_launch_storage input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf msg fence first world item
D U S (reached_trans _ _ _ _ _ _ Sys Site) Tm Active Cover Quiet P W Call Base (conj Lo Bound) Records
(fun b len Seg=>proj1(proj2(Gaps b len Seg))))as(h & final & out & Visit & Drive & End & CHead & Storage).
pose proof(unique_system_driver sys h head C (reached_trans _ _ _ _ _ _ Site Visit)(reached_trans _ _ _ _ _ _ Site Head))as E.
subst h;split;[exists last,final,out;exact(conj Ret(conj Drive(eq_trans Back End)))|].
split;[intros packet Size;exact(packet_clear_initial head tx packet world item CHead Size)|split;[exists world,item;exact(conj OriginCache CHead)|exact Storage]].
Qed.

Theorem system_driver_storage input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
has_word after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
active_message_tables launch bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
reached process_launch_tail launch driver head ->
launch_rollback_seed head tx log address ->root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head)ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed Root Fields ev rec tail Chain.
exact(proj2(proj2(proj2(system_driver_seed input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head))) address Seed Root Fields ev rec tail Chain).
Qed.
End Qz335c.

Module Qz335d.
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
Import Parameters.
Import Qzd80 Qz2aeb Qz2be Qze8c Qzd77 Qz12c Qzd Qz257 Qze9e Qz150d Qz172e Qz17da Qz45e Qzd9f Qz1962 Qz3152 Qz2658 Qz2c4 Qze13 Qz9f5 Qzdde Qz7ca Qz79a Qz2706 Qzda3 Qz1dd Qz2659 Qz1d0 Qza14 Qza1 Qz3154 Qz312 Qz34c Qz1e3 Qzf Qz1966 Qz15 Qz1159.
Import Qza0 Qz3ba.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Local Example child_tail_ts:keeps_key (strlit "ts") no_fresh_tx process_child_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_seed_at_launch input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch launched head child tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail after ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->
reached process_launch_tail launch driver head ->
(forall msg te buf fence first,opened_child_layout after child ->gas_cell after child 112=Word msg ->
empty_message after msg te ->active_message_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first ->
system_recipient_inputs after msg bs ->message_warm_handle after child msg ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
forall depth dispatch ended v,reached preparation after depth_prepare depth ->
memory_globals depth=memory_globals after ->reached depth_prepare depth dispatch_body dispatch ->
state_frame dispatch=state_frame depth ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return v),ended) ->txh_keep dispatch ended tx) ->
exists address,launch_rollback_seed head tx log address.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail J At Call Active Quiet T Head Keep.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
assert(M:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ M _ _ Sys)as C.
pose proof(path_code _ _ C _ _ Tail)as A.
destruct(initialized_system_open_rollback_fields input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out To U P Cut Run Prior Cell)
as(process & other & last & frame & msg & te & tx0 & log0 & buf & address & fence & first & En & Child & Ret &
Layout & Link & Empty & Tables & Inputs & Handle & Fields & Floor & Order).
assert(other=after).
{ apply(unique_system_preparation sys other after C).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ En Child)(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ Tail(child_tail_preparation_site after)). }
subst other.
destruct(proj2(proj2 Layout))as(rec & Cur & Gap).
destruct(child_tail_launch after last _ rec A Cur Ret)as[(r & failed & Fail)|(post & u & z & Prep & Launch & Body & _)].
{ destruct(driver_requires_prepared after head A (reached_trans _ _ _ _ _ _ At Head))as(q & Hit).
destruct(reached_prepared_normal after q A Hit)as(mid & Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(unique_system_launch sys u launch C (reached_trans _ _ _ _ _ _ Tail Launch) Site)as Same;subst u.
rewrite Call in Body;injection Body as Eq _;subst frame.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(proj1(forallb_forall _ _)miss_layout_keys (strlit "ts") ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ A child_tail_ts At)),Ts in T;injection T as ->.
pose proof Fields as(_ & _ & _ & J0 & _).
rewrite(proj1(fixed_journal_pair start out after sys _ _ M Out(reached_trans _ _ _ _ _ _ To Tail) To)),J in J0.
injection J0 as <-.
assert(Time:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Site)as B;rewrite Run,Call in B;cbn[snd]in B.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:unpaired_releases_from Qz15.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:saved_pair_words Qz15.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exists address.
exact(system_seed_dispatch input ctxt s0 k lower out sys after last launch launched head child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg te fence first address D U1 P1 Out To Tail Ret At Time Active Call Quiet Head Layout Link
Empty Tables Fields (Keep msg te buf fence first Layout Link Empty Tables Inputs Handle Floor Order)).
Qed.
End Qz335d.

Module Qz335e.
Import Qz118b.
Import Qz316f.
Import Qz3169.
Import Qz3357.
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
Import Qzd80 Qz1cd5 Qz1f73 Qz2be Qzd77 Qzd Qzb Qz150d Qz13e8 Qz207 Qzd9f Qzd6c Qzf58 Qz70 Qz2c4 Qz2df Qz7ca Qzda3 Qz1d0 Qza14 Qza0 Qz3060 Qz2e75 Qz30f0 Qz3158 Qz3359 Qz2ea5 Qz30e1 Qz31a3 Qz335c Qz335d Qz312 Qz34c Qz782 Qz1e3 Qzf Qz1966 Qz15 Qza01 Qz18b3.
Import Qz1a70.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_storage_initial input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
has_word after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
active_message_tables launch bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
reached process_launch_tail launch driver head ->
w2n cell+8<=w2n bs ->
root_structure head ->root_operand_placement head ->beacon_packet_fields head ->
w2n log+Qzd6c.journal_bytes<=w2n tx /\
(lower<=clock head ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)).
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
assert(Seed:exists address,launch_rollback_seed head tx log address).
{ refine(system_seed_at_launch input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log
D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _).
intros m te key lo top _ _ _ Tables _ _ _ _.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
intros depth dispatch ended v.
exact(history_header_at_open input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after tx depth dispatch ended v
D Out To U P Cut Run Prior Cell Tail Tx). }
destruct Seed as(address & Seed).
split;[exact(proj1(proj2(proj2 Seed)))|intro Time].
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Tail (reached_trans _ _ _ _ _ _ At Head)))as Visit.
assert(U1:unpaired_releases_from Qz15.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:saved_pair_words Qz15.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exact(placed_storage_initial input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first
D Visit U1 P1 ltac:(lia) Root Place Fields
(system_driver_storage input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address
D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed)).
Qed.
End Qz335e.

Module Qz335f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import ListNotations.
Import Qz2faa Qz1cd5 Qz20af Qz25e9 Qz200 Qz274 Qz206 Qz207 Qz203 Qzc4 Qzf58 Qz70 Qz2c4 Qzeb Qz1928 Qz1d0 Qza0 Qz3205 Qz32fe Qz2ea5 Qz32bb Qz31a3 Qz30e3 Qz3248 Qzf Qza12 Qz15 Qz6f Qz1a0.
Import Qz31cd Qz31cc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Joint.
Context (start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Theorem history_writer_motion (Live:S->Prop):
motion_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
history_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros Main x y j Past On Run Next Low W Lx Hist Ly Old Diff.
destruct(Main x y j Past On Run Next Low W Lx Hist Ly Old Diff)as(Clean & Op).
split.
- intro C;destruct(Clean C)as(Store & Motion).
split;[exact Store|]. intros _ hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
- intros pc u op a NC Pc Site Fetch Call EndFrame No Here Writer.
destruct(Op pc u op NC Pc Site Fetch Call EndFrame No Here Writer)as(Store & Motion).
split;[exact Store|]. intro More.
intros hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
Qed.
End Joint.
End Qz335f.

Module Qz3360.
Import Qz2bb2.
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
Import Qz1cd1 Qz1cd5 Qz2607 Qz25e9 Qz257 Qz206 Qz207 Qz13d6 Qzf58 Qz70 Qz1e Qz2ef Qz30e3 Qzf Qz819 Qza12 Qz1a0.
Import Qz3172 Qz30f0 Qz21cc Qzc46 Qzf0f Qza0f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3173 Qz3175 Qz2606 Qz26ad.

Lemma history_buffer_high bs buf item (arr:word 64):
88<=w2n bs ->w2n bs<=w2n arr ->cache_buffer_order bs buf item ->
forall p k,scan_high_arrays (history_cut arr) item p k ->w2n buf+64<=w2n p.
Proof.
intros Low Order Gap p k (Seg & High).
specialize(Gap p k Seg);pose proof(history_cut_end arr ltac:(lia));lia.
Qed.

(* Strengthen the existing prefix induction by supplying the end of the
   builder key buffer as the lower bound for inherited arrays. Only the
   numeric bound changes. The proof never loads from the shifted address. *)
Theorem history_buffer_prefix (start sys head:S) lower bs arr tx packet (buf:word 64):
mapped head ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->
entry_cache start sys bs arr ->
(forall h w q,heap_ptr_at sys h ->witness_storage_cache sys h w q ->cache_buffer_order bs buf q) ->
(exists w q,live_cache sys w q /\witness_storage_cache head tx w q) ->
(forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
exists ws item,live_cache x ws item) ->
packet_growth head lower packet ->
forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
forall ws item,live_cache x ws item ->history_bands bs arr tx packet item /\cache_buffer_order bs buf item.
Proof.
intros M Low Ord Arr Before After (h & w & q & H & Work & Cache & Placed & Layout) Order Id Live Grow.
set(base:=n2w(w2n buf-64):word 64).
assert(E:w2n base+128=w2n buf+64).
{ unfold base;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt buf);lia);lia. }
assert(Entry:entry_cache start sys bs base).
{ exists h,w,q;refine(conj H(conj Work(conj Cache(conj Placed _)))).
intros p k Seg;destruct(Layout p k Seg)as[A|[B R]];[now left|].
pose proof(Order h w q H Cache p k Seg);right;split;[lia|exact R]. }
intros x Pr On Time ws item Ready.
pose proof(history_bands_prefix start sys head lower bs base tx packet M Low ltac:(lia) ltac:(lia) After
Entry Id Live Grow x Pr On Time ws item Ready)as Bands.
split;intros p k Seg;specialize(Bands p k Seg);lia.
Qed.
End Qz3360.

Module Qz3361.
Import Qz1a98.
Import Qz2b8e Qz3350.
Import Qz118b.
Import Qz316f.
Import Qz3169.
Import Qz30e3 Qz3351.
Import Qz3353.
Import Qz3307 Qz2bb0.
Import Qz3354.
Import Qz3357.
Import Qz2bb2.
Import Qz2ba5 Qz3301.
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
Import Qzd80 Qz1a70 Qz1f73 Qz2be Qzd77 Qzd Qzb Qz190f Qz150d Qz13e8 Qz45e Qz207 Qz26 Qzf58 Qz70 Qz1e Qz2c4 Qz7ca Qzda3 Qz1d0 Qz2e75 Qz30f0 Qz335e Qz335f Qz32fe Qz3292 Qz3043 Qz3217 Qz2ea5 Qz3020 Qz30e1 Qz32bb Qz31f0 Qz31f1 Qz3050 Qz312 Qz34c Qz782 Qz1e3 Qzd81 Qzf20 Qzf Qz15 Qza01 Qz7b0 Qz18b3.
Import Qz208a Qz32da.
Import Qzfc5 Qzd9f Qza0.
Import Qz30e2 Qz2ea6.
Import Qzd6c Qz2ef Qz32ff Qz3300 Qz32fb Qz31a3.
Import Qz3173 Qz1cd5.
Import Qz3358.
Import Qz3360 Qzc46 Qz1a0.
Import Qz3305.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Prefix-only portion shared by the fuel induction and publication. *)
Lemma history_storage_motion input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached Qz15.entry_call start driver head ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
payment_meter_origin head lower Live ->
receipt_root_query head msg owns ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
payment_light_sites start lower ->launch_storage_ready start lower ->
packet_writer_regions head lower bs tx msg fence first Live ->
rollback_heads_from start(high+1) ->clean_residuals start high ->
payment_packets start head lower bs tx msg fence first Live /\
storage_buffers head (lower+1) Live /\
history_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live /\
motion_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live /\
storage_transitions start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start lower Site U P Front Before After Bound Geo Fuel Query Journal Tables Heads Light LaunchReady Regions Layout Clean.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Packets:payment_packets start head lower bs tx msg fence first Live).
{ intros x Hist On Time;exact(proj1(proj2(Heads x Hist On ltac:(lia)))). }
assert(Buff:storage_buffers head (lower+1) Live).
{ intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev ActiveAt.
destruct(proj1(proj1(Heads x Hist On ltac:(lia))))as(e & r & tail & root & stack & Exec & _ & _ & _ & _ & Buf & _).
change(placed_frame_buffer(state_frame a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold active_child in E,ActiveAt.
rewrite(f_equal (@globals 64 _) Same:globals a=globals x),E in ActiveAt;injection ActiveAt as <-;exact Buf. }
pose proof(storage_from_cleanup input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Clean Site (N.le_refl _) Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))as Actions.
pose proof(dispatch_storage_motion input ctxt s0 k head high high bs pl rows n bo arr tx log buf msg fence first floor owns Live
D Site (N.le_refl _) U P Bound Geo Front Query Journal Tables (fun x H O T=>Heads x H O ltac:(unfold lower;lia)) Light LaunchReady Regions Actions)as Main.
pose proof(history_writer_motion start head lower bs pl rows n bo arr tx log buf msg fence first Live Main)as Writers.
destruct(history_writer_parts start head lower bs pl rows n bo arr tx log buf msg fence first Live
M Fuel Buff Writers)as(Rest & Move).
pose proof(memory_transitions input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site U P Front Before After Rest)as Steps.
exact(conj Packets(conj Buff(conj Writers(conj Main Steps)))).
Qed.
End Qz3361.

Module Qz3362.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ae5 BBCopy Qz20f0 Qz20f1 Qz20b3 Qz20cb Qz20f2 Qz20e4 Qz2119 Qz20b2 Qz1d97 Qz20e7 Qz20ec Qz20f4 Qz20f5 Qzd77 Qz12c Qzd Qz1cc8 Qz45f Qz1b30 Qz45e Qzfc2 Qzda6 Qz200 Qz274 Qz206 Qz207 Qz203 Qzd9f Qz120e Qz13d6 Qzd6c Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz2df Qzfa Qz2ef Qz2ec8 Qz7ca Qzeb Qz1d0 Qza0 Qza1 Qz334f Qz3217 Qz2ea5 Qz2ec5 Qz1e3 Qzf Qz15 Qz6f Qz11ad Qzaf.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate.

Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Expose only the pending cases, sharing the same live facts at each cut. *)
Definition history_pending_edges (start head:S) lower (Inv Extra:S->Prop) (pending:S->S->N->Prop):=
forall x y,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->live_history Inv head x ->Inv x ->Inv y ->
past_meter head (clock y) ->Extra x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.

Theorem history_account_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n tx ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_pending_edges start head lower Inv Active (fun s t j=>tstore_pending s t j bs tx) ->
history_meter_edges start head lower Inv Active.
Proof.
intros D start main M Sys Path GlobalTime Sponge U P Journal After Active Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work)as TailDebit.
destruct Heads as((Bank & Keys) & (Full & Floors & Owner & Order) & Target & J).
destruct(packet_owner_reserved start x bs tx msg fence first Full Floors Owner)as((_ & C) & _).
destruct(J Prefix Lx (dec_clock x) eq_refl)as(Tables & _ & _ & _ & Warm & Core & _).
pose proof(handles_from_core _ _ _ _ _ _ _ _ _ _ _ _ _ Tables Core)as Ix.
pose proof(declaration_base _ _ _ D:base_addr start=n2w sourceBase)as Base.
assert(LogStep:log_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit).
{ clear Pending;intro Pending;rename TailDebit into Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=93))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj (tstore_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).

refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(indexed_stack_transfer (dec_clock x)en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Frame (conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys frame_iteration(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
assert(Low:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:E;cbn[snd]in GlobalTime;exact(N.le_trans _ _ _ GlobalTime(evaluate_clock _ _ _ _ E)). }
assert(A:aligned_stack en ev rec).
{ change(aligned_stack(state_frame en)ev rec);rewrite Frame;exact(conj Live Aligned). }
unfold w2w in Fe;rewrite Code in Fe.
exact(initialized_tstore_dispatch input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first lower
D M Base Sys (reached_trans _ _ _ _ _ _ Iter LocalSite) Low U P Journal After Fr Gap A (proj1(proj1(proj2 IH))) Fe Call).
}
assert(Other:account_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit).
{ clear Pending;intro Pending;rename LogStep into Other.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(proj1(proj1 Pending))as[Done|(NC & pc & b & Pc & Fetch & NE & NS & W)];[exact(Other(or_introl Done))|].
destruct(classical_dec(160<=w2n b<=164))as[Log|No].
2:{ destruct(account_remaining _ _ _ _ _ pc b Pending NC Pc Fetch)as(In & Self).
apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj (log_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).

refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
pose proof(f_equal (@memory_globals _)Frame)as Eq.
pose proof(xinv_data x en root stack ev rec tail l Nest Eq (f_equal (@memaddrs 64 _)Frame)Xs)as Xen.
pose proof(buffer_data_transfer x en ev Eq Buf)as Ben.
assert(Aen:guest_arenas en)by(change(guest_arenas(state_frame en));rewrite Frame;exact Arena).
pose proof(proj1(meter_ranges x en (ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
destruct(copy_cells en ev Ben Aen (Ready ev(proj1(proj1(proj1 Xen)))))as(H32 & H64 & Limit & _).
exact(log_meter_dispatch start en u root stack ev rec tail l (w2n b) _ _ M Caller Log Fe (path_mapped _ _ _ _ M Caller)
Nest Xen Ben Aen (load_cell_word _ _ _) H64 Limit ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned) Call).
}
destruct(classical_dec(cleanup_step(dec_clock x)y j))as[Done|NC].
- apply Other;split;[split;[exact Pending|contradiction]|contradiction].
- destruct(classical_dec(self_pending(dec_clock x)y j bs tx))as[Rest|Hit].
+ clear Pending;rename Rest into Pending.
pose proof(proj1 Pending)as[Done|(_ & pc & b & Pc & Fetch & NE & NS & W)];[contradiction|].
destruct(classical_dec(exists op,eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(account_opcode op))))as[(op & Hit)|No].
2:{ apply Other;split;[exact Pending|].
intros _ p E h H;rewrite Pc in E;injection E as <-;exact(No(ex_intro _ h H)). }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).

refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
destruct(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
pose proof(proj1(proj1 Xa))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(indexed_stack_transfer (dec_clock x)en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Frame (conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys frame_iteration(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(proj1(meter_ranges x en (ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
exact(account_dispatch_metered op input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D M Sys (reached_trans _ _ _ _ _ _ Iter LocalSite) GlobalTime Ready (buffer_data_transfer x en ev (f_equal (@memory_globals _)Frame)Buf) (conj Nest(conj(conj Xa(conj Ca(fun _ _=>eq_refl)))(conj(conj Stack L)(proj2 IH))))
Sponge U P (eq_trans Fe (eq_trans(eq_sym Fetch)Hit)) Call ltac:(lia) ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned)).
+ pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct Pending as[Done|(NCl & pc & b & Pc & Fetch & NE & NS & W)];[contradiction|].
assert(Ready:selfbalance_ready(dec_clock x)bs tx).
{ destruct(classical_dec(selfbalance_ready(dec_clock x)bs tx))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|intros;exact No]. }
assert(F71:eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 71))).
{ destruct(classical_dec(eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 71))))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|].
intros _ p E;rewrite Pc in E;injection E as <-;contradiction. }
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).

refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
assert(Id:Some(ValWord(w2w b:word 64))=Some(ValWord(n2w 71)))by exact(eq_trans(eq_sym Fetch)F71);pose proof(eq_trans Fe Id)as Fee.
assert(Rdy:selfbalance_ready en bs tx).
{ intros a A;assert(Ax:active_child x a)by(change(active_child(state_frame x)a);rewrite <-Frame;exact A).
destruct(Ready a Ax)as(cm & target & Lim & Ptr & Tgt & Key).
exists cm,target;split;[exact Lim|].
assert(Mem:memory en=memory x)by exact(f_equal (@memory 64 _) Frame).
unfold gas_cell;rewrite Mem;split;[exact Ptr|split;[exact Tgt|]].
destruct Key as[K|[K|K]];[now left|right;now left|right;right;intros h a0 E;apply(K h a0);now rewrite E,Frame]. }
exact(self_dispatch_metered input ctxt s0 k en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D M Caller Nest Rdy (conj Xa(conj Ca(fun _ _=>eq_refl)))
(indexed_stack_transfer (dec_clock x)en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Frame (conj(proj1 Live)Ix))
Sponge U P Fee Call ltac:(lia) ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned)).
Qed.
End Qz3362.

Module Qz3363.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ae5 Qz20b3 Qz20d0 Qz20e4 Qz20b2 Qz1d97 Qz20ec Qz1f06 Qz20e8 Qz20f5 Qz1f71 Qzd77 Qzd Qz200 Qz274 Qz206 Qz207 Qz203 Qzc4 Qzd9f Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qzfa Qz7ca Qzeb Qz1928 Qz1d0 Qza0 Qz1e3 Qzf Qz1925 Qz15 Qz6f Qzaf.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import Qz20f6 Qz2119 Qz3362 Qz3217 Qz2ea5 Qz31a3 Qz30e2 Qz45f Qz2e75 Qz2ec8 Qz1f0e.

Theorem history_sload_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
(forall cut,lower<=cut ->past_meter head cut ->
forall x,live_history Inv head x ->enters_loop frame_guard x=true ->cut<clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
history_pending_edges start head lower Inv Active (fun s t j=>sload_pending s t j bs tx) ->
history_pending_edges start head lower Inv Active (fun s t j=>tstore_pending s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Active Cache Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
pose proof(declaration_base _ _ _ D:base_addr start=n2w sourceBase)as Base.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=84))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj (sload_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(proj2(proj2(proj2 Heads)) Prefix Lx (dec_clock x) eq_refl)as(_ & _ & _ & _ & Warm & _).
refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
assert(A:aligned_stack en ev rec).
{ change(aligned_stack(state_frame en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
assert(Iter:reached main sys frame_iteration(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
unfold w2w in Fe;rewrite Code in Fe.
refine(initialized_sload_dispatch input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak lower
D M Base Sys (reached_trans _ _ _ _ _ _ Iter LocalSite) Fr Gap A L TimeSys U P
_ Fe Call).
pose proof(Cache (clock y) ltac:(lia) Past x Hist On ltac:(lia) ev rec tail Cs)as Stored.
pose proof(proj1(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x en _ Frame Stored))as Owner.
intros kb Kb.
destruct(receipt_cache_at_dispatch input ctxt s0 k en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Caller Owner Kb)
as(_ & ws & item & _ & Workspaces & _ & _ & _ & CacheEn & Apart).
exists ws,item;exact(conj Workspaces(conj Apart(cache_frame_eq en (state_frame en) ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first eq_refl CacheEn))).
Qed.
End Qz3363.

Module Qz3364.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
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

Import Qz505 Qz1d99 Qz2163 Qz2165 Qz22a5 Qz275f Qz2761 Qz2aff Qz2760 Qz1db0 Qz10bb Qz12c Qzd Qz2e95 Qz2e79 Qz362 Qz13eb Qz13e3 Qz1727 Qz200 Qz96 Qz136 Qz2da Qzd9f Qzfc5 Qz26 Qz1f45 Qz1bc4 Qz169f Qz483 Qz1974 Qz1f42 Qz1f41 Qz1f44 Qz2e94 Qz2e96 Qz1e Qz95b Qz2ef Qz95a Qz1d0 Qza0 Qza1 Qz1248 Qz1e3 Qzf Qz1029 Qz15 Qz352 Qz35c Qza01 Qz84f Qz2e92.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem store_light_meter {F}(s h t:state 64 F) ev rec kb bs lower r:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
table_store_frames s h ev rec lower ->
qbb s ev rec h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->qbb s ev rec t /\spendable t ev<=spendable h ev /\
(forall w,sstore_word ev w ->w2n rec<=w2n w ->memory t w=memory h w).
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
set(P:=fun x:state 64 F=>qbb s ev rec x /\spendable x ev<=spendable h ev /\
(forall w,sstore_word ev w ->w2n rec<=w2n w ->memory x w=memory h w)).
refine(mapped_lexical_check opcode h P sstore_leaf sstore_calls M _ _ _ sstore_checked r t (conj Live (conj (N.le_refl _) (fun _ _ _=>eq_refl))) Run _).
- intros x y Mx Eq D B (Q & Old & Protected);split;[exact(qbb_data s x y ev rec Eq Q)|].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact(conj Old Protected).
- intros q Check x o z L (Q & Old & Protected) Body Flow.
pose proof(proj1(proj1(proj1 Q)))as Px.
split.
{ apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qza1.read_only Qza0.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
exact(qbb_data s x z ev rec(read_only_sound _ NoCalls q Read x z o (lreach_code _ _ _ _ (proj1 M) L) Body)Q).
- destruct q;try discriminate Sq.
exact(proj1(refund96_keep x z s ev rec _ _ o _ (or_introl eq_refl) Sq Fr Gap Q Body Flow)). }
assert(Keep:forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply(sstore_leaf_credit_word h x z ev q o _ (proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !frame_slot_offset in E by lia;lia. }
split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
apply(sstore_leaf_credit_word h x z ev q o w (proj1 M)(proj1 Px)Fr Check L Body Flow).
apply Away;cbn[List.In];tauto. }
rewrite(spendable_fields x z ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old.
- intros site f args Check Here x body ls rt o z L (Q & Old & Protected) En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold sstore_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
split;[exact(qbb_data s x z ev rec Eq Q)|unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Eq:memory z=memory x);exact(conj Old Protected)].
+ split.
2:{ split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
exact(sstore_frame_word x z ev f args body ls rt o Mx Fr (proj1(proj1(proj1(proj1 Q)))) Gas En Body Flow w Away). }
exact(N.le_trans _ _ _ (sstore_frame_meter x z ev rec site f args body ls rt o Mx Fr (proj1(proj1(proj1 Q))) Gas Here En Body Flow) Old). }
apply member_name_in in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
1-3:refine(stack_inv_q opcode h s ev rec site _ args M Fr Gap _ Here x body ls rt o z At Q En Body Flow);reflexivity.
* exact(credit_inv_light opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
* exact(charge_inv_q opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))sstore_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Keep:forall addr,w2n rec<=w2n addr ->qbb s ev rec z /\memory z addr=memory x addr).
{ intros addr A.
pose proof(executing_stack_floor x ev rec(proj1(proj1 Q)))as Floor.
destruct W as[<-|[<-|W]].
- destruct(storage_key_around guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Kb Fit L Here En Body Logic.I)as(G & Words).
split;[|apply Words;right;lia].
refine(high_keys_banks s x z ev rec Fr Gap _ _ (proj1 Q)(proj2 Q));[intros k _;now rewrite G|].
intros a B;apply Words;right;lia.
- pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)(proj1 Mx) (All _ _ At)
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
split;[|apply Words;right;lia].
refine(high_keys_banks s x z ev rec Fr Gap _ _ (proj1 Q)(proj2 Q));[intros k _;rewrite G;reflexivity|].
intros a B;apply Words;right;lia.
- destruct(Frames site f args x body ls rt v z W L Here Q En Body ltac:(lia))as(G & Words).
exact(conj(high_keys_banks s x z ev rec Fr Gap G Words (proj1 Q)(proj2 Q))(Words addr A)). }
split;[exact(proj1(Keep rec (N.le_refl _)))|].
assert(Kept:forall i,i<=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;refine(proj2(Keep _ _)).
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros w Away High;exact(eq_trans(proj2(Keep w High))(Protected w Away High)). }
rewrite(spendable_fields x z ev (Kept 64 ltac:(lia))(Kept 192 ltac:(lia)));exact Old.
- destruct r;exact Good || contradiction.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem store_initialized_meter input ctxt s0 k (s t:S) ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec ->
(active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev) /\
(forall w,sstore_word ev w ->scratchStart<=w2n w ->w2n rec<=w2n w ->
handler_outside ev rec w ->memory t w=memory s w).
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(dispatch_key_limits input ctxt s0 k s D Site)as(bs & kb & Bs & Key & Fit & Fits).
assert(Handler:forall h z r,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,z) ->finish_or_error r ->
qbb s ev rec z /\spendable z ev<=spendable h ev /\
(forall w,sstore_word ev w ->w2n rec<=w2n w ->memory z w=memory h w)).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as Live.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
refine(store_light_meter s h z ev rec kb bs lower r Mh Fr Gap _ Fit Fits _ (Frames h At E) Live Body Flow ltac:(lia)).
- rewrite(f_equal (@globals _ _) E:globals h=globals s);exact Key.
- intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & B & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in B;injection B as <-;exact Sk.
}
split.
- refine(sstore_meter_call frame_dispatch_call s s t ev rec (reached_root _ _) Fetch Ms Fr Gap _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q & Pay & _).
exact(conj(proj1(proj1(proj1 Q)))Pay).
- intros w Away High Level Outside.
refine(sstore_word_call frame_dispatch_call s s t ev rec w (reached_root _ _) Fetch Ms Fr Gap Outside _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q & _ & Keep).
exact(conj(proj1(proj1(proj1 Q)))(Keep w Away Level)).
Qed.
End Qz3364.

Module Qz3365.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ae5 Qz20b3 Qz20d0 Qz20e4 Qz20b2 Qz1d97 Qz20ec Qz1f06 Qz20e8 Qz20f5 Qz1f71 Qzd77 Qzd Qz200 Qz274 Qz206 Qz207 Qz203 Qzc4 Qzd9f Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qzfa Qz7ca Qzeb Qz1928 Qz1d0 Qza0 Qz1e3 Qzf Qz1925 Qz15 Qz6f Qzaf.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import Qz20f6 Qz2119 Qz3362 Qz3217 Qz2ea5 Qz31a3 Qz30e2 Qz45f Qz2e75 Qz2ec8 Qz1f0e.

Import Qz2ef Qz1c01 BBPc Qz20af Qz275e Qz1418 Qz3020 Qz2ead Qz32e0 Qz2e9a Qz3364 Qz13e3 Qzfc5.
Import ListNotations.

Definition history_store_pending (s t:state 64 HostMemory.HostMemory) j bs tx:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
List.In(w2n b)[71;240;241;242;244;245;250;255] /\(w2n b=71 ->~selfbalance_ready s bs tx)).

Theorem history_store_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys driver head ->
payment_seeds start lower ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_pending_edges start head lower Inv Active (fun s t j=>history_store_pending s t j bs tx) ->
history_pending_edges start head lower Inv Active (fun s t j=>sload_pending s t j bs tx).
Proof.
intros D start main M Sys Path Seeds Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=85))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS(conj _ Self)))))].
cbn[after_sload List.In]in In;cbn[List.In];intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(buffer_prefix_reached head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Root Loop)as At.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(proj2(proj2(proj2 Heads)) Prefix Lx (dec_clock x) eq_refl)as(_ & _ & _ & _ & Warm & _).
assert(Inside:reached driver head frame_iteration(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop (while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(iteration_launch_results_pc _ head(dec_clock x)y C Inside Run)
as[Fin|(q & result & Q & Loc & RunCall & EndClock)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done1 & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(NoPrice:~priced_stack_at a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(payment_unpriced_byte b _ ltac:(lia) ltac:(lia) ltac:(lia) Price).
rewrite Code;reflexivity. }
assert(Writer:List.In(w2n b)packet_writers)by(rewrite Code;cbn[packet_writers List.In];do 6 right;left;reflexivity).
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & Light & _).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Light))))))as Writes.
pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site.
pose proof(Writes head x y j Root Prefix On Run Next ltac:(lia) Bank Work pc result b AS NC N1 N2
(fun X=>Skip(proj1 X)) NK Pc Site RunCall EndClock Fetch Code)as Cells.
refine(sstore_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call Exact.
destruct(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
assert(A:aligned_stack en ev rec).
{ change(aligned_stack(state_frame en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
change(en=a)in Exact;subst en.
assert(Memory:store_memory (lower+1) a ev rec)by(exact(Cells ev rec (proj1 A) Fr Gap)).
unfold w2w in Fe;rewrite Code in Fe.
refine(store_initialized_meter input ctxt s0 k a u ev rec (lower+1) D Caller Fe Call ltac:(lia) (proj1 A) _ Fr Gap _).
- change(placed_frame_buffer(state_frame a)ev);rewrite Frame;exact Buf.
- exact(store_sites_warm input ctxt s0 k a ev rec (lower+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Caller (proj1 A) Fr L Memory).
Qed.
End Qz3365.

Module Qz3366.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20b8 Qz20b3 Qz20d0 Qz20e4 Qz20b2 Qz20c1 Qz20e7 Qz20eb Qz1f71 Qzd77 Qz12c Qz1cc8 Qz13e7 Qz1418 Qz13e3 Qz45e Qzfc2 Qz200 Qz274 Qz206 Qz207 Qz203 Qzc4 Qz36a Qzd9f Qz120e Qz13d6 Qzf58 Qz70 Qz1e Qz95b Qz2c4 Qz13b8 Qz2df Qzfa Qz2ef Qz7ca Qzeb Qz1c02 Qz1d0 Qza0 Qza1 Qz1e3 Qz369 Qzf Qz15 Qz6f Qz35c Qzaf.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qzd Qzfc5.

Import Qz20ec Qz2756 Qz20f6 Qz274e Qz22cc Qz21dd Qz21df Qz1eda Qz1bc3 Qz1ae7 Qz118b.

Import Qz1928 Qz1925 Qz3362 Qz3365 Qz3217 Qz2ea5 Qz2ec5 Qz3052 Qz3050 Qz304b Qz2ea4 Qzf20 Qz2ec8 Qz1ae5 Qz1d97.

Definition history_call_pending (s t:state 64 HostMemory.HostMemory) j:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
List.In(w2n b)[240;241;242;244;245;250;255]).

Theorem history_target_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first owns (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
receipt_root_query head msg owns ->
(forall x,Inv x ->runtime_tables_owning x bs tx msg fence first owns) ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_pending_edges start head lower Inv Active history_call_pending ->
history_pending_edges start head lower Inv Active (fun s t j=>history_store_pending s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Query Tables Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct In as[Code|OtherIn].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS OtherIn))))]. }
destruct Heads as((Bank & Keys) & (Full & Floors & Owner & Order0) & Targets & J).
destruct(packet_owner_reserved start x bs tx msg fence first Full Floors Owner)as((_ & C) & _).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
destruct(J Prefix Lx en Frame)as(T & Sponge & _ & _ & (child & r & aa & ak & Fr & Small & Gap & St & L) & Core & Links & _).
pose proof(handles_from_core _ _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Ix.
pose proof(proj1(proj1 Xa))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Cs Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query (Tables x Lx)
(target_from_stack head bs msg x ev rec tail (proj1 Targets) Cs Missing)). }
destruct(Target)as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Mem:memory en=memory x)by exact(f_equal (@memory 64 _) Frame).
assert(Key:separated_block_account_key bs target \/created_key en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(created_key_regions x en bs tx msg fence first target _ A).
apply(regions_frame x x en _ _ _ _ _ Frame);intros pred H;exists pred;auto. }
pose proof(proj1(Links bs tx Bs Ts))as F.
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit (while_body_run _ _ _ w G Pos Tick)) Inside)as Hit.
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D Caller Bs Ts BT ltac:(lia))as Order.
unfold w2w in Fe;rewrite <-Code in Fe.
exact(self_meter_site input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first cm target aa ak
D M Sys Hit TimeSys Order F L Nest Lim ltac:(unfold gas_cell;rewrite Mem;exact Ptr)
ltac:(unfold gas_cell;rewrite Mem;exact Tgt) Key (conj Xa(conj Ca(fun _ _=>eq_refl)))
(conj St Ix) Sponge U P Fe Call ltac:(lia) ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned)).
Qed.
End Qz3366.

Module Qz3367.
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
Import Qz1d87 Qz227f Qz2769 Qz2750 Qz2241 Qz2768 Qz2232 Qz22a8 Qz227b Qz2246 Qz24e0 Qz24e2 Qz2448 Qz1f6b Qz24e5 Qz12c Qzd Qz13e7 Qz45e Qz200 Qz96 Qz1b20 Qzd9f Qzfc5 Qz26 Qz2eed Qz1bc3 Qz483 Qz1cb0 Qz2eee Qz1e Qze13 Qz13b8 Qz2ef Qz7ca Qz30f Qz1d0 Qza14 Qza0 Qz1e3 Qzf Qz1197 Qz1029 Qz15 Qz35c.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem indexed_destruct_credit input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz15.entry_call boot main start ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
spendable t ev<=spendable h ev /\gas_cell t ev 32=gas_cell h ev 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(destruct_high_words input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
exact(upper_emit_call input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Packet Header
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call p Above).
- destruct(indexed_readable_destruct_deletion_input input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
split.
2:{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 32)%w=w2n ev+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
refine(destruct_clear_flow h t ev r lower (ev+n2w 32)%w (path_mapped _ _ _ _ M Hit) Eh Fr _ ltac:(lia) _ Run Flow Bound).
- intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L (ev+n2w 32)%w ltac:(lia)). }
refine(destruct_meter_flow h t ev r lower (path_mapped _ _ _ _ M Hit) Eh Fr _ Run Flow Bound).
intros site f args x body ls rt v z Name At Here En Call L i I.
apply(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem initialized_destruct_meter input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
destruct_fields s ev rec ->placed_frame_buffer s ev ->
(active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<=spendable s ev) /\
gas_cell t ev 32=gas_cell s ev 32 /\observed_equal s t ev rec.
Proof.
intros D start U P Site Fetch Run Time Fields Pb.
pose proof(light_destruct_dispatch input ctxt s0 k s t ev rec lower D U P Site Fetch Run Time Fields Pb)as Saved.
destruct Fields as
(root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B0 & Loc & Init & Journal & Log & Apart).
pose proof(proj1 Init)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k s D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
pose proof(indexed_destruct_credit input ctxt s0 k frame_dispatch_call s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms (reached_root _ _) Fetch B0 Loc Order Floor Cut Init Journal Log)as Pay.
rename B0 into Live.
pose proof(proj1(proj1(proj1(proj1(proj2 Live)))))as St.
destruct(nested_frame_geometry _ _ _ (proj1 Live))as((Fr & Gap & _) & _).

split.
- refine(simple2_credit_dispatch 255 (or_intror(or_introl eq_refl)) frame_dispatch_call s s t ev rec St (reached_root _ _) Fetch Ms Fr Gap _ Run).
intros h y r Hit Eq Eval Good.
change(reached frame_dispatch_call s (function_body guestFn_op_selfdestruct) h)in Hit.
change(evaluate((function_body guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
change(spendable y ev<=spendable(state_frame s)ev);rewrite <-Eq;exact(proj1(Pay h y r Hit Eq Eval Good End)).
- split.
+ refine(proj2(simple2_word_dispatch 255 (or_intror(or_introl eq_refl)) frame_dispatch_call s s t ev rec (ev+n2w 32)%w St (reached_root _ _) Fetch Ms Fr Gap _ _ Run)).
* pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
* intros h y r Hit Eq Eval Good.
change(reached frame_dispatch_call s (function_body guestFn_op_selfdestruct) h)in Hit.
change(evaluate((function_body guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
change(gas_cell y ev 32=gas_cell(state_frame s)ev 32);rewrite <-Eq;exact(proj2(Pay h y r Hit Eq Eval Good End)).
+ exact(proj2(proj1 Saved)).
Qed.
End Qz3367.

Module Qz3368.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c01 BBPc Qz1d87 Qz276b Qz20d3 Qz20af Qz2448 Qzd Qz200 Qz274 Qz206 Qz203 Qzc4 Qzfc5 Qz13d6 Qz2eee Qz1e Qz2c4 Qz13b8 Qz2df Qzfa Qz2ef Qz7ca Qzeb Qz1928 Qz1d0 Qza0 Qza1 Qz3367 Qz3362 Qz3366 Qz3217 Qz2ead Qz3020 Qz32e0 Qz1e3 Qzf Qz1197 Qz1925 Qz15 Qz6f.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Lemma destruct_fields_frame (s t:state 64 HostMemory.HostMemory) ev rec:
state_frame t=state_frame s ->destruct_fields s ev rec ->destruct_fields t ev rec.
Proof.
intros Eq (root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B & Loc & Init & Journal & Log & Apart).
exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b.
destruct(bal_inv_frame s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
as(N & (X & Res & _) & Rest).
split;[exact(conj N(conj(conj X(conj Res(fun _ _=>eq_refl)))Rest))|].
split;[exact(readable_target_frame bs tx msg fence first s t ev Eq Loc)|].
split;[exact(indexed_transfer_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq) Init)|].
split;[now rewrite(f_equal (@globals 64 _)Eq:globals t=globals s)|].
split;[exact(reserved_log_transfer s t bs tx msg fence first ev Eq Log)|].
change(log_tail_apart(state_frame t)ev tail);rewrite Eq;exact Apart.
Qed.

Definition history_launch_pending (s t:state 64 HostMemory.HostMemory) j:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
List.In(w2n b)[240;241;242;244;245;250]).

Theorem history_destruct_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
payment_seeds start lower ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_pending_edges start head lower Inv Active history_launch_pending ->
history_pending_edges start head lower Inv Active history_call_pending.
Proof.
intros D start main M Sys Path U P Seeds Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=255))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS _))))].
cbn[List.In]in In;cbn[List.In];intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(buffer_prefix_reached head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Root Loop)as At.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Inside:reached driver head frame_iteration(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop (while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(iteration_launch_results_pc _ head(dec_clock x)y C Inside Run)
as[Fin|(q & result & Q & Loc & RunCall & EndClock)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done1 & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(NoPrice:~priced_stack_at a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(payment_unpriced_byte b _ ltac:(lia) ltac:(lia) ltac:(lia) Price).
rewrite Code;reflexivity. }
assert(Writer:List.In(w2n b)packet_writers)by(rewrite Code;cbn[packet_writers List.In];do 19 right;left;reflexivity).
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & Light & _).
pose proof(proj1(proj2(proj2 Light)))as Writes.
pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site.
pose proof(Writes head x y j Root Prefix On Run Next ltac:(lia) Bank Work pc result b AS NC N1 N2
(fun X=>Skip(proj1 X)) NK Pc Site RunCall EndClock Fetch Code)as Cells.
refine(destruct_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Fields:destruct_fields en ev rec).
{ apply(destruct_fields_frame a en ev rec Frame).
exact(Cells ev rec Live Fr Gap). }
unfold w2w in Fe;rewrite Code in Fe.
refine(initialized_destruct_meter input ctxt s0 k en u ev rec lower D U P Caller Fe Call ltac:(lia) Fields _).
change(placed_frame_buffer(state_frame en)ev);rewrite Frame;exact Buf.
Qed.
End Qz3368.

Module Qz3369.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz505 Qz2798 Qz1d97 Qz27aa Qz27ab Qz2799 Qz2795 Qzfec Qz1bff Qz12c Qzd Qzfc2 Qz96 Qz136 Qz2da Qz483 Qz1cb5 Qz1f40 Qz1d1 Qz1c2f Qz1e Qz986 Qz254 Qz959 Qz48a Qz1dd Qz30f Qz1d0 Qza1 Qz279 Qzf Qz352 Qz35c Qz24b Qz1e2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Pricing only needs the active frame and a frame rule above the continuation. *)
Definition light_pricing_writes (h:S) f0 ev rec :=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
calls_here site f args ->reached(started_prefix(function_body f0))h site x ->
rjbL x ev rec x ->Qz1d0.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
rjbL x ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Section Pricing.
Context (s h:S) (f0:decl 64) (ev rec:word 64).
Hypothesis M:mapped h.
Hypothesis Fr:frame_record ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Writers:light_pricing_writes h f0 ev rec.

Local Definition running (limit:N)(y:S):=access_view s ev rec y /\spendable y ev<=limit.
Local Lemma moved limit y z:memory_globals z=memory_globals y ->running limit y ->running limit z.
Proof.
intros E (V & Y);split;[exact(access_view_data s y z ev rec E V)|].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst E:memory z=memory y);exact Y.
Qed.

Local Lemma price_step limit f:middle_calls f=true ->
forall site y args b ls rt z val,calls_here site f args ->
reached(started_prefix(function_body f0))h site y ->running limit y ->
Qz1d0.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->running limit z.
Proof.
intros Name site y args b ls rt z val Here At (V & Y) Enter Body.
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct V as((Bank & Bf & Ga) & Len).
pose proof(proj1 Bank)as Sx.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
- assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
split.
+ split.
* split;[exact(banked_stack_invocation _ h s ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(buffer_arenas_stack_invocation _ h ev rec M Fr site _ args (or_intror(or_introl eq_refl)) Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* exact(proj2(aligned_writer _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At (conj Sx Len) Enter Body Good)).
+ pose proof (charge_credit_call ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At (site_child _ _ _ _ _ _ _ Here Enter)) Body)as Down.
exact(N.le_trans _ _ _ (proj2(Down (proj1(proj1 Sx))))Y).
- destruct(Writers site g args y b ls rt val z ltac:(intuition congruence) Here At
(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)) Enter Body)as(((Sz & _) & Bz) & Keep).
assert(High:forall i,i<=192 ->memory z (ev+n2w i)%w=memory y (ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite frame_slot_offset;[lia|].
destruct Fr as(_ & Room & _);change scratchEnd with 2965299200 in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[|unfold spendable,cell_nat,gas_cell;rewrite !High by lia;exact Y].
split;[|exact(len_aligned_keep y z ev Len (High 32 ltac:(lia)))].
split;[split;[exact Sz|]|exact Bz].
intros q W;rewrite Keep;[exact(proj2 Bank q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Lemma request_budget target x u p:
reached(started_prefix(function_body f0))h p x ->
caller_path request_mark target u p x ->prefix_gas request_mark middle_calls p=true ->
access_view s ev rec x ->access_view s ev rec u /\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
refine(prefix_price_sound (running(spendable x ev)) _ _ _ _ _ _ _ _ _ _ Walk Check Visit (conj Seed (N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal (@memory_globals _)E)).
- exact(price_step _).
Qed.

Lemma fault_budget err x u p:
reached(started_prefix(function_body f0))h p x ->
evaluate(p,x)=(Some(Exception evm_tag err),u) ->prefix_gas (evm_free evm_quiet_fn) debit_names p=true ->
access_view s ev rec x ->access_view s ev rec u /\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
set(I:=running(spendable x ev)).
assert(Transfer:forall y z,memory_globals z=memory_globals y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z)
by(intros y z E _ _;exact(moved _ y z E)).
refine(prefix_fault I _ _ _ debit_names _ _ (proj1 M) (evm_free evm_quiet_fn) (fun _ A=>A) p Check x u err Visit Walk
(conj Seed (N.le_refl _))).
- intros y z E;exact(moved _ y z (f_equal (@memory_globals _)E)).
- intros f Name.
unfold debit_names in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
+ exact(price_step _ f Name).
+ intros site y args b ls rt z val Here At Iy Enter Body.
assert(Ar:Qz505.arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At Iy Enter Body Logic.I).
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(path_code _ _ (proj1 M) _ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+ assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Transfer y z (charge_exception_unchanged (set_locals ls(dec_clock y)) z _ _ Cy Body) D B Iy).
+ exfalso;exact(evm_free_sound(b,set_locals ls(dec_clock y))Cy(quiet_callee y f args b ls rt Cy Enter(debit_quiet f Name Other))_ _ Body val eq_refl).
Qed.
End Pricing.
End Qz3369.

Module Qz336a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qzf1f Qzd Qz13e3 Qz200 Qz136 Qz2da Qz490 Qzfc5 Qz26 Qz2f40 Qz2efa Qz1e Qz986 Qz2ef Qz7ca Qz1d0 Qza0 Qz3369 Qz30d2 Qz1e3 Qzd81 Qzf Qz15 Qz2092 Qz1ae9 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma quiet_pricing_writes input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
light_pricing_writes h (opcode_decl op) ev rec.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:launch_fn op=opcode_decl op)by(destruct Lop as[->| ->];reflexivity).
pose proof(inner_dispatch_read input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args x p ls rt val z KindW Here At Ix Enter Eval.
assert(W:member_name setup_writers f=true)by(destruct KindW as[->|[->| ->]];reflexivity).
assert(Ne:f<>strlit "extend_memory")by(destruct KindW as[->|[->| ->]];discriminate).
exact(early_record_writer input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt _ z At Ix Enter Eval Logic.I).
Qed.
End Qz336a.

Module Qz336b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz27a9 Qz2796 Qz2797 Qz2798 Qz2794 Qz278b Qz2753 Qz27aa Qz279c Qz2795 Qz279d Qzdaa Qz15cb Qz1bd7 Qzd Qz13e3 Qzfc2 Qz136 Qz24e Qzd9f Qz490 Qzfc5 Qz1cb5 Qz1d1 Qz1e Qz254 Qz959 Qzeeb Qz2ef Qz1d0 Qza0 Qza1 Qz3369 Qz279 Qzf Qz35c Qz251 Qz24b Qz1c54 Qz188e Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma light_priced_request (s:S) h op ev rec x:
let f0:=opcode_decl op in let body:=function_body f0 in let pre:=started_prefix body in
(op=244 \/op=250) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_pricing_writes h f0 ev rec ->
len_aligned s ev ->
caller_path request_mark (request_site(reserve_tail body)) x body h ->
access_view s ev rec x /\spendable x ev+100<=spendable s ev.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Path.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(E:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Cut:prefix_target (fun p=>started_mark p ||request_mark p) [] body=Some(request_site(reserve_tail body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(price_request_path _ _ _ _ Path Cut eq_refl)as P.
assert(A:prefix_target (fun p=>request_mark p ||access_mark p) [] pre=Some(access_region(after_access pre)))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ P A eq_refl)as(u & Early & Rest).
assert(Pre:prefix_gas access_mark before_access_calls pre=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
pose proof(prefix_rel_sound (credit_rel ev) (credit_refl ev) (credit_trans ev) _ _ _
(fun f=>operand_credit (before_mark access_mark pre) h ev f Mh Fr) _ _ _ _ _ Early Pre (reached_root _ _))as Kept.
destruct(Kept E)as(Eu & I).
change(spendable u ev<=spendable(state_frame h)ev)in I;rewrite H in I;change(spendable u ev<=spendable s ev)in I.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
assert(Mark:pricing_mark (after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(A2:prefix_target (fun p=>pricing_mark p ||access_mark p) [] pre=Some(access_region(after_access pre)))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(B:prefix_target (fun p=>request_mark p ||pricing_mark p) [] pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:request_mark (after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ P B Off)as(v & Init & Walk).
destruct(split_before_stop _ _ _ _ _ _ _ Init A2 eq_refl)as(w & Entry & Debit).
assert(u=w)by exact(caller_path_deterministic _ _ _ _ _ _ Early Entry);subst w.
pose proof(price_debit u v ev _ (path_mapped _ _ _ _ Mh Visit) Fr Eu Mark Debit)as Fee.
assert(Check:prefix_gas request_mark middle_calls (after_access pre)=true)
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(access_cut_frame _ _ _ _ _ Init)as(y & Eval & Same).
assert(V:access_view s ev rec v).
{ apply(access_view_data s y v ev rec (f_equal (@memory_globals _)(eq_sym Same))).
refine(access_start_view h y s ev rec f0 Kind Mh Fr Gap _ Eval).
apply(access_view_data s s h ev rec (f_equal (@memory_globals _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
destruct(request_budget s h f0 ev rec Mh Fr Gap Writers _ v x _ (cut_path_reaches _ _ _ _ _ Init) Walk Check V)as(End & J).
split;[exact End|lia].
Qed.

Lemma light_priced_early (s:S) h op ev rec t err:
let f0:=opcode_decl op in let body:=function_body f0 in let pre:=started_prefix body in
(op=244 \/op=250) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_pricing_writes h f0 ev rec ->
len_aligned s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->launch_fault s t ev rec.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Run.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(E:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).

assert(Start:access_view s ev rec h).
{ apply(access_view_data s s h ev rec (f_equal (@memory_globals _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,access_view s ev rec z ->spendable z ev<=spendable h ev ->launch_fault s z ev rec).
{ intros z (((((Ez & Cz & Em & _) & _) & Obs) & _) & Al) Pay.
change(spendable z ev<=spendable(state_frame h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target pricing_mark [] pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ (reached_root _ h) Run)as[Early|(v & last & Init & Site & Body)].
- apply(Final t).
+ assert(Check:checked_extra_effects launch_store(effect_function access_bnd 5)(access_start f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(access_view_keep _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+ exact(access_start_credit h t f0 ev _ Kind Mh Fr E Early eq_refl).
- destruct(caller_path_exit_frame _ _ _ _ _ Init _ _ Body)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(access_cut_frame _ _ _ _ _ Init)as(y & Eval & Same).
assert(V:access_view s ev rec v).
{ apply(access_view_data s y v ev rec (f_equal (@memory_globals _)(eq_sym Same))).
exact(access_start_view h y s ev rec f0 Kind Mh Fr Gap Start Eval). }
destruct(fault_budget s h f0 ev rec Mh Fr Gap Writers err v last _ Site Body (reflected_fault_prefix f0 Kind) V)as(Keep & J).
change(launch_fault s (state_frame t) ev rec);rewrite Exit;apply(Final last).
+ exact Keep.
+ transitivity(spendable v ev);[exact J|].
change(spendable(state_frame v)ev<=spendable h ev);rewrite <-Same.
exact(access_start_credit h y f0 ev _ Kind Mh Fr E Eval Logic.I).
Qed.
End Qz336b.

Module Qz336c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2798 Qz27b2 Qz27c5 Qz2753 Qz2752 Qz2260 Qz27a4 Qz27a8 Qz27b1 Qzd Qz13e3 Qzfc2 Qz136 Qz490 Qzfc5 Qz26 Qz1d1 Qz1e Qz2ef Qz7ca Qz7d9 Qz1d0 Qza0 Qz3369 Qz336b Qz1e3 Qzf Qz15 Qz35c Qz24b Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_meter_outcome input ctxt s0 k sys lower (s h:S) op t ret ev rec:
let f0:=opcode_decl op in let body:=function_body f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->(op=244 \/op=250) ->
state_frame h=state_frame s ->evaluate(body,h)=(ret,t) ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_pricing_writes h f0 ev rec ->len_aligned s ev ->
match ret with
| Some(panSem.Return _) =>launch_result s t ev rec
| Some(Exception tag _) =>tag=strlit "EvmErr" ->launch_fault s t ev rec
| _ =>True
end.
Proof.
intros f0 body D start main Sys Hit U P Time Op H Run Buf Arena Mx Fr Gap St W Len.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Price:forall x,caller_path request_mark (request_site(reserve_tail body)) x body h ->
access_view s ev rec x /\spendable x ev+2<=spendable s ev).
{ intros x Path.
destruct(light_priced_request s h op ev rec x Op H Buf Arena Mx Fr Gap St W Len Path)as(View & Fee).
split;[exact View|lia]. }
destruct ret as[[| | | |value|tag err|event]|];try exact Logic.I.
- refine(quiet_ready_return start s h t op ev rec value Op M (reached_trans _ _ _ _ _ _ Sys Hit) Fr Gap Run Price _).
intros en mid gas Path Quiet Arg Stack Obs Align Credit Body.
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as At.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Reach.
pose proof(generic_arenas input ctxt s0 k lower en D U P Reach (N.le_trans _ _ _ Time(reached_exit_clock _ _ _ _ At)))as Ga.
destruct(generic_start_endowment s en mid ev rec gas (proj1(path_mapped _ _ _ _ M Reach)) Fr Gap Ga Stack Obs Align Arg Credit Body)
as(u & fin & rv & m & fp & bank & Site & Child & Same & Cm & Kind & Keys & Ev & Cur & Sp & Fp & Floor & Fits & Below & Gas & Bank & Transfer & _ & _ & _ & Seen & Al & Paid).
change(launch_result s (state_frame mid) ev rec);rewrite Same.
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(reached_trans _ _ _ _ _ _ Sys R)as Ru.
pose proof(child_arenas input ctxt s0 k lower u D U P Ru (N.le_trans _ _ _ Time(reached_exit_clock _ _ _ _ R)))as Gu.
exact(child_debit input ctxt s0 k s u fin rv ev rec m fp bank gas D M Fr Gap Gu Ru Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank (or_introl (Transfer Quiet)) Seen Al Paid).
- intros ->.
refine(quiet_ready_throw start s h t op ev rec err Op M (reached_trans _ _ _ _ _ _ Sys Hit) Fr Gap Run Price _ _).
+ intros en Site.
pose proof(reached_trans _ _ _ _ _ _ Hit Site)as R.
exact(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys R)
(N.le_trans _ _ _ Time(reached_exit_clock _ _ _ _ R))).
+ exact(light_priced_early s h op ev rec t err Op H Buf Arena Mx Fr Gap St W Len).
Qed.
End Qz336c.

Module Qz336d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz20b8 Qz20b3 Qz20d0 Qz20e4 Qz20b2 Qz20c1 Qz20e7 Qz20eb Qz1f71 Qzd77 Qz12c Qz1cc8 Qz13e7 Qz1418 Qz13e3 Qz45e Qzfc2 Qz200 Qz274 Qz206 Qz207 Qz203 Qzc4 Qz36a Qzd9f Qz120e Qz13d6 Qzf58 Qz70 Qz1e Qz95b Qz2c4 Qz13b8 Qz2df Qzfa Qz2ef Qz7ca Qzeb Qz1c02 Qz1d0 Qza0 Qza1 Qz1e3 Qz369 Qzf Qz15 Qz6f Qz35c Qzaf.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qzd Qzfc5.

Import Qz20ec Qz2756 Qz20f6 Qz274e Qz22cc Qz21dd Qz21df Qz1eda Qz1bc3 Qz1ae7 Qz118b.

Import Qz1928 Qz1925 Qz3362 Qz3365 Qz3217 Qz2ea5 Qz2ec5 Qz3052 Qz3050 Qz304b Qz2ea4 Qzf20 Qz2ec8 Qz1ae5 Qz1d97.

Import Qz3368 Qz336a Qz336c Qz2754 Qz2752 Qz2753 Qz209c Qz2f3e.
Definition history_value_pending (s t:state 64 HostMemory.HostMemory) j:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
List.In(w2n b)[240;241;242;245]).

Theorem history_quiet_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_pending_edges start head lower Inv Active history_value_pending ->
history_pending_edges start head lower Inv Active history_launch_pending.
Proof.
intros D start main M Sys Path TimeSys U P Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=244 \/w2n b=250))as[Kind|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS _))))].
cbn[List.In]in In;cbn[List.In];intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
refine(activation_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch In _).
intros en u root stack ev rec tail Caller Inside Buffer Frame TimeU Nest Cs Live Aligned Fe Call h z r Hit H Body TimeZ.
destruct(proj2(proj2(proj2 Heads)) Prefix Lx en Frame)as(T & _ & _ & _ & (child & cur & aa & ak & Fr & Small & Gap & St & L) & Core & _).
pose proof(handles_from_core _ _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Ix.
assert(Ex:executing_stack_state en ev rec)by(change(executing_stack_state(state_frame en)ev rec);now rewrite Frame).
pose proof(proj1 Ex)as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(proj2 L)as((fl & Rows) & Child).
destruct(warm_links_from_rows en fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(initialized_handler_layout input ctxt s0 k en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Caller Ix)as Layout.
assert(Buf:placed_frame_buffer en ev)by(change(placed_frame_buffer(state_frame en)ev);now rewrite Frame).
assert(Ga:guest_arenas en)by(change(guest_arenas(state_frame en));now rewrite Frame).
pose proof(quiet_pricing_writes input ctxt s0 k lower en u (w2n b) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Caller Call ltac:(lia) Kind Fe Fr Gap Ex Buf Ga T Layout Child W1 W2 h Hit H)as Writers.
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit (while_body_run _ _ _ w G Pos Tick)) Inside)as Disp.
exact(quiet_meter_outcome input ctxt s0 k sys lower en h (w2n b) z r ev rec D Sys
(reached_trans _ _ _ _ _ _ Disp Hit) U P TimeSys Kind H Body Buf Ga (path_mapped _ _ _ _ M Caller) Fr Gap Ex Writers
ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned)).
Qed.
End Qz336d.

Module Qz336e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz505 Qz2798 Qz1d97 Qz2795 Qz2760 Qz27e3 Qz27e4 Qz27cb Qz27cc Qzfec Qz1cbe Qz1bff Qz12c Qzd Qzfc2 Qz96 Qz136 Qz2da Qz24e Qz169f Qz483 Qz1cc2 Qz1cb5 Qz1f42 Qz1f40 Qz1d1 Qz1c2f Qz1e Qz986 Qz959 Qz2ef Qz48a Qz4a8 Qz1dd Qz30f Qz1d0 Qza1 Qzf Qz352 Qz35c Qz4aa Qz24b Qz1e2 Qzb4.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Pricing only needs the active frame and a frame rule above the continuation. *)
Definition light_value_writes (h:S) f0 ev rec :=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->
rjbL x ev rec x ->Qz1d0.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
rjbL x ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Section Pricing.
Context (s h:S) (f0:decl 64) (ev rec:word 64).
Hypothesis M:mapped h.
Hypothesis Fr:frame_record ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Writers:light_value_writes h f0 ev rec.

Local Definition running (limit:N)(y:S):=access_view s ev rec y /\spendable y ev<=limit.
Local Lemma moved limit y z:memory_globals z=memory_globals y ->running limit y ->running limit z.
Proof.
intros E (V & Y);split;[exact(access_view_data s y z ev rec E V)|].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst E:memory z=memory y);exact Y.
Qed.

Local Lemma price_step limit f:value_middle f=true ->
forall site y args b ls rt z val,calls_here site f args ->
reached(before_mark funds_mark(function_body f0))h site y ->running limit y ->
Qz1d0.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->running limit z.
Proof.
intros Name site y args b ls rt z val Here At (V & Y) Enter Body.
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct V as((Bank & Bf & Ga) & Len).
pose proof(proj1 Bank)as Sx.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
- assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
split.
+ split.
* split;[exact(banked_stack_invocation _ h s ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(buffer_arenas_stack_invocation _ h ev rec M Fr site _ args (or_intror(or_introl eq_refl)) Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* exact(proj2(aligned_writer _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At (conj Sx Len) Enter Body Good)).
+ pose proof (charge_credit_call ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At (site_child _ _ _ _ _ _ _ Here Enter)) Body)as Down.
exact(N.le_trans _ _ _ (proj2(Down (proj1(proj1 Sx))))Y).
- destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
{ assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1 Sx))as Ev.
split.
- split.
+ exact(charge_inv_light _ h s ev rec site args M Fr Gap Here y b ls rt _ z At (conj Bank(conj Bf Ga)) Enter Body Good).
+ refine(len_aligned_keep y z ev Len _).
destruct Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 My)Qz1cc2.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K' & Fw).
unfold gas_cell;apply(slot3_body_keep (set_locals ls(dec_clock y)) z ev _ _ _ (proj1 My) Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
- exact(N.le_trans _ _ _ (state_fee_meter y z ev _ args b ls rt _ My Fr Ev (or_intror eq_refl) Enter Body Good) Y). }
destruct(Writers site g args y b ls rt val z ltac:(intuition congruence) Here At
(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)) Enter Body)as(((Sz & _) & Bz) & Keep).
assert(High:forall i,i<=192 ->memory z (ev+n2w i)%w=memory y (ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite frame_slot_offset;[lia|].
destruct Fr as(_ & Room & _);change scratchEnd with 2965299200 in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[|unfold spendable,cell_nat,gas_cell;rewrite !High by lia;exact Y].
split;[|exact(len_aligned_keep y z ev Len (High 32 ltac:(lia)))].
split;[split;[exact Sz|]|exact Bz].
intros q W;rewrite Keep;[exact(proj2 Bank q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Lemma value_request_budget target x u p:
reached(before_mark funds_mark(function_body f0))h p x ->
caller_path request_mark target u p x ->value_prefix request_mark value_middle p=true ->
access_view s ev rec x ->access_view s ev rec u /\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
refine(value_prefix_sound (running(spendable x ev)) _ _ _ _ _ _ _ _ _ _ Walk Check Visit (conj Seed (N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal (@memory_globals _)E)).
- exact(price_step _).
Qed.

Lemma value_fault_light err x u p:
reached(before_mark funds_mark(function_body f0))h p x ->
evaluate(p,x)=(Some(Exception evm_tag err),u) ->value_prefix (evm_free evm_quiet_fn) value_names p=true ->
access_view s ev rec x ->access_view s ev rec u /\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
set(I:=running(spendable x ev)).
assert(Transfer:forall y z,memory_globals z=memory_globals y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z)
by(intros y z E _ _;exact(moved _ y z E)).
refine(prefix_value_fault I _ _ _ value_names _ _ (proj1 M) (evm_free evm_quiet_fn) (fun _ A=>A) p Check x u err Visit Walk
(conj Seed (N.le_refl _))).
- intros y z E;exact(moved _ y z (f_equal (@memory_globals _)E)).
- intros f Name.
unfold value_names in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
+ exact(price_step _ f Name).
+ intros site y args b ls rt z val Here At Iy Enter Body.
assert(Ar:Qz505.arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At Iy Enter Body Logic.I).
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(path_code _ _ (proj1 M) _ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+ assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Transfer y z (charge_exception_unchanged (set_locals ls(dec_clock y)) z _ _ Cy Body) D B Iy).
+ destruct(classic(f=strlit "charge_state_gas"))as[->|OtherState].
* pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ Cy Enter Qz1cc2.charge_lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Transfer y z (state_charge_exception_unchanged (set_locals ls(dec_clock y)) z _ Cy Body) D B Iy).
* exfalso;exact(evm_free_sound(b,set_locals ls(dec_clock y))Cy(quiet_callee y f args b ls rt Cy Enter(value_quiet f Name Other OtherState))_ _ Body val eq_refl).
Qed.
End Pricing.
End Qz336e.

Module Qz336f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz27a9 Qz2797 Qz2798 Qz2753 Qz2275 Qz21dc Qz279c Qz225a Qz226a Qz1f5d Qz27e5 Qz27e3 Qz27cc Qz27d2 Qzd77 Qz1cbe Qzdaa Qz1bd7 Qzd Qz13e3 Qzfc2 Qz136 Qz24e Qzd9f Qz490 Qzfc5 Qzd6c Qz1cb5 Qzf57 Qz1d1 Qz1e Qz959 Qzeeb Qz1d0 Qza0 Qza1 Qzf Qz35c Qz251 Qz1c54 Qzaf.
Import Qz336e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma light_value_early (s h:S) op ev rec t err:
let f0:=opcode_decl op in let body:=function_body f0 in let pre:=before_mark funds_mark body in
(op=241 \/op=242) ->state_frame h=state_frame s ->

placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
len_aligned s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->launch_fault s t ev rec.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Run.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(E:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).

assert(Start:access_view s ev rec h).
{ apply(access_view_data s s h ev rec (f_equal (@memory_globals _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,access_view s ev rec z ->spendable z ev<=spendable h ev ->launch_fault s z ev rec).
{ intros z (((((Ez & Cz & Em & _) & _) & Obs) & _) & Al) Pay.
change(spendable z ev<=spendable(state_frame h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target pricing_mark [] pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ (reached_root _ h) Run)as[Early|(v & last & Init & Site & Body)].
- apply(Final t).
+ assert(Check:checked_extra_effects launch_store(effect_function access_bnd 5)(value_start f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(access_view_keep _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+ exact(checked_access_credit h t _ ev _ (value_start_check f0 Kind) Mh Fr E Early eq_refl).
- destruct(caller_path_exit_frame _ _ _ _ _ Init _ _ Body)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(access_cut_frame _ _ _ _ _ Init)as(y & Eval & Same).
assert(V:access_view s ev rec v).
{ apply(access_view_data s y v ev rec (f_equal (@memory_globals _)(eq_sym Same))).
assert(Check:checked_extra_effects launch_store(effect_function access_bnd 5)(value_start f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(access_view_keep _ h y s ev rec _ Check Mh Fr Gap Start Eval Logic.I). }
destruct(value_fault_light s h f0 ev rec Mh Fr Gap Writers err v last _
Site Body (value_fault_check f0 Kind) V)as(Keep & J).
change(launch_fault s (state_frame t) ev rec);rewrite Exit;apply(Final last Keep).
transitivity(spendable v ev);[exact J|].
change(spendable(state_frame v)ev<=spendable h ev);rewrite <-Same.
exact(checked_access_credit h y _ ev _ (value_start_check f0 Kind) Mh Fr E Eval Logic.I).
Qed.
End Qz336f.

Module Qz3370.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2797 Qz2798 Qz23cf Qz2794 Qz2409 Qz278f Qz27d0 Qz27d3 Qz27cb Qz27cc Qz27d1 Qz27cd Qz27d2 Qz27cf Qz2e3 Qz1cbe Qz15e Qz12c Qzd Qz13e3 Qzfc2 Qz136 Qz24c Qz24e Qzd9f Qz490 Qzfc5 Qz1d1 Qz1e Qz2ef Qz1d0 Qza0 Qza1 Qz336e Qz252 Qz1e3 Qzf Qz352 Qz35c Qz251 Qz24b Qz188e Qzaf.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem light_value_budget (s:S) (site h:S) op ev rec target:
let body:=function_body(opcode_decl op) in
(op=241 \/op=242) ->frame_record ev ->caller_path funds_mark target site body h ->
state_frame h=state_frame s ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->len_aligned s ev ->
light_value_writes h (opcode_decl op) ev rec ->
exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(call_value a b c d) /\
eval site forwarded_field=Some(ValWord gas) /\
caller_path funds_mark target site (after_reserve body) rest /\
reached body h (after_reserve body) rest /\active_child rest ev /\
spendable rest ev+w2n gas+100+value_premium(call_value a b c d)<=spendable s ev.
Proof.
intros body Kind Fr Path H Buf Arena Ms Gap St Len Writers.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
assert(E:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 St))).
set(pre:=before_mark funds_mark body).
set(region:=paid_access_region (op=?242)(after_access body)).
assert(Cut:prefix_target (fun p=>funds_mark p ||access_mark p) [] body=Some region)
by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ Path Cut eq_refl)as(entry & Early & Rest).
pose proof(cut_path_reaches _ _ _ _ _ Early)as R.
pose proof(funds_access_path _ _ _ _ Early Cut eq_refl)as Access.
assert(Form:before_mark funds_mark region=paid_access_region (op=?242)(after_access pre))
by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in Access.
destruct(value_bound h entry op _ Kind Access)as(a & b & c & d & Val).
assert(Ready:active_child entry ev /\spendable entry ev<=spendable h ev /\
((op=?242)=false ->transfer_test entry a b c d)).
{ destruct Kind as[->| ->].
- destruct(call_prior_test h entry ev _ a b c d Mh Fr E Val Access)as(A & L & T);auto.
- destruct(operands_before _ _ _ _ _ _ Mh Fr E Access eq_refl)as(A & L).
split;[exact A|split;[exact L|discriminate]]. }
destruct Ready as(Act & Initial & Prior).
pose proof(path_mapped _ _ _ _ Mh R)as M.
rename R into ToEntry.
clear Cut Early Form.
assert(Cut:prefix_target (fun p=>funds_mark p || request_mark p) [] region=Some(value_request(reserve_tail body)))
by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ Rest Cut eq_refl)as(x & Early & After).
pose proof(funds_request_path _ _ _ _ Early Cut eq_refl)as P.
assert(Form:before_mark funds_mark region=paid_access_region (op=?242)(after_access pre))
by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in P.
assert(B:prefix_target (fun p=>request_mark p || pricing_mark p) [] (paid_access_region (op=?242)(after_access pre))=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:request_mark (after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Hit:pricing_mark (after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ P B Off)as(v & R & Middle).
pose proof(value_price_debit _ _ _ _ _ _ _ _ _ M Fr Act Val Prior Hit R)as Fee.
assert(Check:value_prefix request_mark value_middle (after_access pre)=true)
by(unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity).
assert(Price:caller_path pricing_mark (after_access pre) v pre h).
{ refine(join_before_stop _ _ _ _ _ _ _ _ Access _ eq_refl R).
unfold pre,body;destruct Kind as[->| ->];reflexivity. }
assert(V:access_view s ev rec v).
{ destruct(before_mark_state _ _ _ _ _ Price)as(z & Exec & Eq).
apply(access_view_data s z v ev rec (eq_sym Eq)).
refine(access_view_keep _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
- unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity.
- refine(access_view_data s s h ev rec (f_equal (@memory_globals _) H) _).
exact(conj(conj(conj St(fun _ _=>eq_refl))(conj Buf Arena))Len). }
destruct(value_request_budget s h (opcode_decl op) ev rec Mh Fr Gap Writers _ v x _
(cut_path_reaches _ _ _ _ _ Price) Middle Check V)as(L & Less).
pose proof(proj1(proj1(proj1(proj1(proj1 L)))))as Ex.
assert(Stable:preserves_to request_mark(strlit "value")region=true)
by(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity).
pose proof(path_local _ _ _ _ _ _ Early Stable)as Value.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(value_request_path _ _ _ _ (proj1 Mx) After)as(u & request & Walk & Step & Req & Keep & Same).
rewrite Value,Val in Keep.
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd Same:globals u=globals x);exact Ex).
destruct(value_reservation_at_site u site op ev request _ target Kind Keep (path_mapped _ _ _ _ Mx Step) Fr Eu Req Walk)
as(gas & rest & Field & More & Rr & Er & Debit).
exists a,b,c,d,gas,rest;split.
{ rewrite(path_local _ _ _ _ _ (strlit "value") Rest ltac:(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity));exact Val. }
refine(conj Field(conj More(conj(reached_trans _ _ _ _ _ _ ToEntry(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Step Rr)))(conj Er _)))).
change(spendable entry ev<=spendable(state_frame h)ev)in Initial;rewrite H in Initial.
assert(Eq:spendable u ev=spendable x ev)by(unfold spendable,Qz352.cell_nat,gas_cell;rewrite(f_equal fst Same:memory u=memory x);reflexivity).
eapply N.le_trans;[|exact Initial]. clear -Debit Eq Less Fee. lia.
Qed.
End Qz3370.

Module Qz3371.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.

Import Qz505 Qz2798 Qz226d Qz23d2 Qz2272 Qz23d1 Qz2e3 Qz1832 Qz1cbe Qz12c Qzd Qz136 Qz9c Qzc4 Qzd9f Qz490 Qz1d1 Qz1e Qz2ef Qz30f Qz1d0 Qz1db Qz1e3 Qzf Qz352 Qz35c Qzb4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Lemma reservoir_access_credit {F} target (o:state 64 F) (u next:state 64 F) q ev (rec:word 64):
mapped next ->frame_record ev ->w2n rec+104<=w2n ev ->active_child next ev ->access_view o ev rec next ->
caller_path funds_mark target u
(Dec(strlit "reservoir")One(gas_load(strlit "ev")72)(Seq reservoir_zero q))next ->
exists x,reached (Dec(strlit "reservoir")One(gas_load(strlit "ev")72)(Seq reservoir_zero q))next q x /\
caller_path funds_mark target u q x /\access_view o ev rec x /\spendable x ev=spendable next ev.
Proof.
intros Mnext Fr Gap Ev View Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _ (Seq _ _) _ |- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(reservoir_zero,?st)=(None,?last) |- _=>
exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];
split;[refine(access_view_keep reservoir_zero st last o ev rec None _ _ Fr Gap View E Logic.I);
[vm_compute;reflexivity|exact Mnext]| destruct(stored_word _ _ _ _ _ _ (gas_address_eval st _ ev 72 Ev)
(eq_refl:eval st (panLang.Const(n2w 0))=Some(ValWord(n2w 0))) E)as(_ & _ & Keep);
unfold spendable,cell_nat,gas_cell;rewrite !Keep by(intro Bad;apply offset_equal in Bad;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity]
end.
Qed.

Definition sender_access_credit {F} op(h o:state 64 F) ev rec:Prop:=
forall site x args b ls rt val z,
caller_path sender_site site x(funds_setup op)h ->sender_site site=true ->
calls_here site(strlit "get_account")args ->
Qz1d0.entry_call x(strlit "get_account")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
access_view o ev rec x ->access_view o ev rec z /\spendable z ev=spendable x ev.

Lemma access_credit_to_funds {F} op(h next u o:state 64 F) ev (rec:word 64) target:
(op=241 \/op=242) ->mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
sender_access_credit op h o ev rec ->
reached(function_body(opcode_decl op))h(after_transfer_expansion op)next ->
access_view o ev rec next ->caller_path funds_mark target u (after_transfer_expansion op)next ->
access_view o ev rec u /\spendable u ev=spendable next ev.
Proof.
intros Op M Fr Gap Keep R View Path.
pose proof(proj1 M)as C.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as Ev.
pose proof(path_mapped _ _ _ _ M R)as Mnext.
destruct(sender_layout op Op)as(Layout & Bind & Pure & Check & First).
rewrite Layout in R,Path.
destruct(reservoir_access_credit _ o _ _ _ _ _ Mnext Fr Gap Ev View Path)as(x & Site & Tail & Len & Pay).
pose proof(reached_trans _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(sender_cut_path _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(sender_head _ _ _ _ _ Tail)as(b & ls & rt & val & z & Entry & Run & After).
pose proof(Keep _ x (sender_args op) b ls rt val z Cut eq_refl (conj eq_refl eq_refl) Entry Run Len)as(Same & Debit).
destruct(before_mark_state _ _ _ _ _ After)as(y & Eval & Data).
assert(Cz:code z=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(reached_code _ _ _ _ At)C)).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Pure (set_var(strlit "sender")val(set_locals(locals x)z)) y _ Cz Eval)as Back.
split;[exact(access_view_data o z u ev rec (eq_trans(eq_sym Data) Back) Same)|].
rewrite <-Pay,<-Debit;unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst (eq_trans(eq_sym Data) Back):memory u=memory z).
Qed.
End Qz3371.

Module Qz3372.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2797 Qz2798 Qz2794 Qz27d0 Qz27d7 Qz27d6 Qz27cb Qz27cc Qz2e3 Qz1cbe Qzd Qz13e3 Qzfc2 Qz136 Qz24e Qz490 Qzfc5 Qz1d1 Qz1e Qz2ef Qz23cc Qz1d0 Qza0 Qza1 Qz336e Qz252 Qzf Qz251 Qz24b Qz188e Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_value_view (s h:S) op ev rec rest:
let f0:=opcode_decl op in
(op=241 \/op=242) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
len_aligned s ev ->let body:=function_body f0 in reached body h (after_reserve body) rest ->
access_view s ev rec rest.
Proof.
intros f0 Op H Buffer Arena Mh Fr Gap Stack Writers Len body R.
pose proof(expansion_path op h rest Op (proj1 Mh) R)as Exp.
assert(Cut:prefix_target (fun p=>funds_mark p ||paid_expand_mark p) [] body=Some(after_reserve body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(funds_expansion_path _ _ _ _ Exp Cut ltac:(unfold body,f0;destruct Op as[->| ->];reflexivity))as E.
set(pre:=before_mark funds_mark body)in *.
assert(A:prefix_target (fun p=>paid_expand_mark p ||pricing_mark p) [] pre=Some(after_access pre))
by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ E A ltac:(unfold pre,body,f0;destruct Op as[->| ->];reflexivity))as(v & Price & More).
assert(B:prefix_target (fun p=>paid_expand_mark p ||request_mark p) [] (after_access pre)=Some(value_request(reserve_tail pre)))
by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ More B eq_refl)as(x & Middle & EndPath).
assert(V:access_view s ev rec v).
{ destruct(before_mark_state _ _ _ _ _ Price)as(z & Exec & Eq).
apply(access_view_data s z v ev rec (eq_sym Eq)).
refine(access_view_keep _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
- refine(access_view_data s s h ev rec (f_equal (@memory_globals _) H) _).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Check:value_prefix request_mark value_middle (after_access pre)=true)
by(unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity).
destruct(value_request_budget s h f0 ev rec Mh Fr Gap Writers _ v x _
(cut_path_reaches _ _ _ _ _ Price) Middle Check V)as(Vx & _).
pose proof(path_mapped _ _ _ _ Mh (cut_path_reaches _ _ _ _ _ Price))as Mv.
pose proof(path_mapped _ _ _ _ Mv (cut_path_reaches _ _ _ _ _ Middle))as Mx.
destruct(before_mark_state _ _ _ _ _ EndPath)as(y & Eval & Same).
apply(access_view_data s y rest ev rec (eq_sym Same)).
refine(access_view_keep _ x y s ev rec None _ Mx Fr Gap Vx Eval Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
Qed.
End Qz3372.

Module Qz3373.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2798 Qz27a0 Qz226d Qz278f Qz23d1 Qz27d7 Qz1cbe Qz15e Qz17f3 Qz12c Qzd Qz13e3 Qzfc2 Qz96 Qz136 Qz24c Qz490 Qzfc5 Qzfb3 Qz2791 Qz11 Qz1d1 Qz1e Qz2ef Qz30f Qz1d0 Qza0 Qz328e Qz336e Qz3370 Qz3371 Qz3372 Qz252 Qz1e3 Qzf Qz15 Qz352 Qz35c Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_value_funds (s h start:S) op ev rec site target:
let f0:=opcode_decl op in let body:=function_body f0 in
(op=241 \/op=242) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->mapped start ->reached Qz15.entry_call start body h ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
(forall x node args,calls_here node (strlit "get_account") args ->
above_continuation (funds_setup op) h x ev rec node (strlit "get_account") args) ->
len_aligned s ev ->caller_path funds_mark target site body h ->
access_view s ev rec site /\
exists a b c d gas,FLOOKUP(locals site)(strlit "value")=Some(call_value a b c d) /\
eval site forwarded_field=Some(ValWord gas) /\
spendable site ev+w2n gas+100+value_premium(call_value a b c d)<=spendable s ev.
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Ms:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
destruct(light_value_budget s site h op ev rec target Op Fr Path H Buffer Arena Ms Gap Stack Len Writers)
as(a & b & c & d & gas & rest & Val & Field & Walk & R & Er & Budget).
pose proof(light_value_view s h op ev rec rest Op H Buffer Arena Mh Fr Gap Stack Writers Len R)as View.
assert(Shape:after_reserve body=Seq(discard "extend_memory"[quote_arg])(value_expanded body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h (after_reserve body)rest)in R.
change(caller_path funds_mark target site (after_reserve body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(caller_path_seq_inv _ _ _ _ _ _ Walk eq_refl)as(z & Call & Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(expansion_view start rest z s ev rec _ M0 (reached_trans _ _ _ _ _ _ Hit Rc)
Fr Gap View Call)as(_ & Vz & Down).
assert(Sh:value_expanded body=after_transfer_expansion op)by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))as At.
rewrite Sh in At,Next.
enough(sender_access_credit op h s ev rec)as Sender.
{ destruct(access_credit_to_funds op h z site s ev rec target Op Mh Fr Gap Sender At Vz Next)as(V & Same).
split;[exact V|exists a,b,c,d,gas;split;[exact Val|split;[exact Field|]]].
rewrite Same;clear -Budget Down;lia. }
intros node x args p ls rt val fin Visit Mark Here Enter Run (((St & Obs) & B & A) & L).
destruct(Getter x node args Here x p ls rt _ fin (cut_path_reaches _ _ _ _ _ Visit)
(conj(conj St(fun _ _=>eq_refl))(conj B A)) Enter Run Logic.I)as(((Sf & _) & Bf & Ga) & Keep).
split.
2:{ unfold spendable,cell_nat,gas_cell.
destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite !Keep by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
refine(conj(conj(conj Sf _)(conj Bf Ga))(len_aligned_keep x fin ev L _)).
- intros q I;rewrite <- (Obs q I);apply Keep.
destruct I as([(off & Low & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
- apply Keep;rewrite frame_slot_offset by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz3373.

Module Qz3374.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2798 Qz226d Qz2753 Qz2752 Qz1f60 Qz278f Qz27dd Qz27e1 Qz1cbe Qz15e Qzdaa Qz12c Qzd Qzb Qz13e3 Qzfc2 Qz136 Qz24c Qz24e Qz490 Qzfc5 Qz1cc4 Qz1cc0 Qz1cc1 Qz1d1 Qz1e Qz2ef Qz30f Qz1d0 Qza0 Qza1 Qz328e Qz336e Qz336f Qz3373 Qzf Qz15 Qz352 Qz35c Qz982 Qz1c54 Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_value_outcome (s h start:S) op ev rec t r:
let f0:=opcode_decl op in let body:=function_body f0 in
(op=241 \/op=242) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->mapped start ->reached Qz15.entry_call start body h ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
(forall x node args,calls_here node (strlit "get_account") args ->
above_continuation (funds_setup op) h x ev rec node (strlit "get_account") args) ->
len_aligned s ev ->
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
value_exit s t ev rec r \/
exists u target a b c d gas en mid,
caller_path funds_mark target u body h /\
FLOOKUP(locals u)(strlit "value")=Some(call_value a b c d) /\
eval u forwarded_field=Some(ValWord gas) /\
reached body h begin_generic en /\memory_globals en=memory_globals u /\
paid_addresses u en /\has_word en(strlit "gas")gas /\access_view s ev rec en /\
spendable en ev+w2n gas+100+value_premium(call_value a b c d)<=spendable s ev /\
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
state_frame t=state_frame mid /\(exists v,r=Some(panSem.Return v)).
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Run Flow.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(C:exists target,prefix_target funds_mark [] body=Some target).
{ unfold body;destruct Kind as[->| ->];[exists call_target;exact(proj1 call_cut)|exists cc_target;exact(proj1 cc_cut)]. }
destruct C as(target & Cut).
assert(Split:(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark funds_mark body,h)=(r,t)) \/
exists u last,caller_path funds_mark target u body h /\reached body h target u /\evaluate(target,u)=(r,last)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;exists ex;auto|now right]. }
destruct Split as[(ex & -> & Early)|(u & last & Path & Site & Bind)].
{ left;assert(Ms:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
exact(light_value_early s h op ev rec t ex Op H Buffer Arena Ms Fr Gap Stack Writers Len Early). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(light_value_funds s h start op ev rec u target Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path)
as(View & a & b & c & d & gas & Val & Field & Budget).
destruct(value_suffix s h u last f0 target r ev rec gas Kind Cut Mh Fr Gap View Field ltac:(lia) Site Bind Flow)
as[Done|(en & mid & Reach & Data & Addr & Amount & V & _ & Gen & Frame & Ret)].
- left;destruct Flow as[(v & ->)|(ex & ->)].
+ change(launch_result s (state_frame t) ev rec);rewrite Exit;exact Done.
+ change(launch_fault s (state_frame t) ev rec);rewrite Exit;exact Done.
- right;exists u,target,a,b,c,d,gas,en,mid.
refine(conj Path(conj Val(conj Field(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj _(conj Gen(conj (eq_trans Exit Frame) Ret))))))))))).
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Data:memory en=memory u);exact Budget.
Qed.
End Qz3374.

Module Qz3375.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz27b2 Qz27c5 Qz27c0 Qz226d Qz2752 Qz2456 Qz27b1 Qz27dd Qz2e3 Qzd Qz13e3 Qzfc2 Qz136 Qz490 Qzfc5 Qz26 Qz1e Qz95b Qz2ef Qz2fd5 Qz7ca Qz7d9 Qz30f Qz1d0 Qza0 Qz328e Qz336e Qz3374 Qz1e3 Qzf Qz15 Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_value_launch input ctxt s0 k sys lower (s h:S) op ev rec t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
(forall x node args,calls_here node (strlit "get_account") args ->
above_continuation (funds_setup op) h x ev rec node (strlit "get_account") args) ->
Qz2fd5.paid_ready h f0 ->len_aligned s ev ->let body:=function_body f0 in
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
value_exit s t ev rec r.
Proof.
intros D start main f0 Sys Handler U P Time Op H Buffer Arena Fr Gap Stack Writers Getter Ready Len body Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(light_value_outcome s h start op ev rec t r Op H Buffer Arena M (reached_trans _ _ _ _ _ _ Sys Handler)
Fr Gap Stack Writers Getter Len Run Flow)
as[Done|(u & target & a & b & c & d & gas & en & mid & Path & _ & _ & Hit & Data & Addr & Arg &
(((StackEn & Obs) & _ & Ga) & Align) & Credit & Body & Frame & v & ->)];[exact Done|].
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Mg).
pose proof(handler_readable_launch_rows _ _ _ _ _ _ Exec Hit Mg (eq_trans Data(eq_sym Mg)) Addr
(Ready pre u target Exec Path Mg))as Rows.
pose proof(reached_trans _ _ _ _ _ _ Handler Hit)as At.
destruct(generic_start_endowment s en mid ev rec gas (proj1(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At)))
Fr Gap Ga StackEn Obs Align Arg ltac:(lia) Body)
as(u0 & fin & value & m & fp & bank & Site & Child & Same & Cm & Kind & Keys & Ev & Cur & Sp & Fp & Floor0 & Fits & Below & Gas & Bank & _ & Transfer & Globals & Old & Seen & Al & Paid).
pose proof(endowed_rows en u0 m Ga Site Transfer Globals Old Rows)as Rows0.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Reach.
pose proof(N.le_trans _ _ _ Time(reached_exit_clock _ _ _ _ Entry))as Bound.
pose proof(child_arenas input ctxt s0 k lower u0 D U P Reach Bound)as G0.
assert(EndTime:lower<=clock fin).
{ destruct(evaluate(main,sys))as[ret last]eqn:Whole;cbn [snd] in Time.
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Entry Whole Child)). }
change(launch_result s (state_frame t) ev rec);rewrite Frame,Same.
exact(child_debit input ctxt s0 k s u0 fin value ev rec m fp bank gas D M Fr Gap G0 Reach Child Cm Kind Keys Ev Cur Sp Fp Floor0 Fits Below Gas Bank
(or_intror(conj Rows0(ex_intro _ lower (conj U(conj P EndTime))))) Seen Al Paid).
Qed.
End Qz3375.

Module Qz3376.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2380 Qz2448 Qzf1f Qzd Qz248 Qz13e3 Qz200 Qz136 Qz2da Qz490 Qzfc5 Qz2efa Qz1e Qz986 Qz2f4f Qz7ca Qz30f Qz1d0 Qza0 Qz328f Qz336e Qzd81 Qzf Qz15 Qz1ae9 Qzaf.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate guestAst guest_table.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma value_writer_sites input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
light_value_writes e (opcode_decl op) ev rec.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ
site name args x b ls rt val z W Here At Ix Enter Run.
assert(Ne:name<>strlit "extend_memory")by(destruct W as[->|[->|[->| ->]]];discriminate).
assert(Wm:member_name setup_writers name=true \/name=strlit "get_account" \/op=241 /\name=strlit "is_account_alive").
{ destruct W as[->|[->|[->|Al]]];try (left;reflexivity).
right;right;split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
exact(paid_record_writers x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here x b ls rt _ z At Ix Enter Run Logic.I).
Qed.
End Qz3376.

Module Qz3377.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ae5 Qz209d Qz209e BBCopy Qz2753 Qz2752 Qz244d Qz2448 Qz27dd Qz1f71 Qz17f3 Qzd Qz13e3 Qzfc2 Qz200 Qz274 Qz206 Qz207 Qz136 Qz203 Qzc4 Qzd9f Qz490 Qzfc5 Qz26 Qz30c Qz121d Qz13d6 Qzf58 Qz70 Qz1e Qz95b Qz2c4 Qz47f Qz2ef Qz2f2e Qz2fd5 Qz2ec8 Qz7ca Qzeb Qz1d0 Qzf2c Qza0 Qz3020 Qz328f Qz10c0 Qz3375 Qz3376 Qz1e3 Qzf Qz3024 Qz1fea Qz15 Qz6f Qz2fb3 Qz2fb4 Qz2f3e Qz2f5c Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma payment_value_dispatch input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
bb_aw_head start (lower+1) ->payment_light_sites start (lower+1) ->selected_transfer_targets start (lower+1) ->
forall head x y j,reached Qz15.entry_call start driver head ->Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->(lower+1)<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->
reached (function_body guestFn_process_unchecked_system_transaction)sys frame_dispatch_call a ->
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
len_aligned a ev ->launch_result a u ev rec.
Proof.
intros D start U P AWH (_ & _ & _ & _ & _ & _ & Lookup) GS
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena Disp Sys TimeSys Align.
pose proof(lookup_call_part _ _ (lookup_account_part _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower+1<=clock u)in Cut;lia).
assert(High:lower+1<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:(lower+1)<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:(lower+1)<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head (lower+1) Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
Lop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ & Carry).
destruct(selected_warm_links a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(handles_from_core (dec_clock x) bs pl rows n bo arr tx log builder msg fence first
(runtime_msg_state_frame a (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Core)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:readable_target bs tx msg fence first a ev)by exact(readable_target_frame bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))h ->
state_frame h=state_frame(dispatch_entry a(n2w(w2n op))) ->paid_ready h(opcode_decl(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:(lower+1)<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.

destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells & Reg) & Tables & Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mhandler.
refine(readable_input_rows h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold active_child;rewrite(f_equal (@globals _ _) En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(runtime_readable_sender 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En
(runtime_msg_state_frame a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Targ (fun _=>Cells)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first x pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Lop as[->| ->];cbn[List.In];auto).
assert(Outcome:forall h z r,reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl(w2n op)),h)=(r,z) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
value_exit a z ev rec r).
{ intros h z r Hit H Eval Flow.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Hit))as Mhit.
refine(light_value_launch input ctxt s0 k sys lower a h (w2n op) ev rec z r D Sys
(reached_trans _ _ _ _ _ _ Disp Hit) U P TimeSys Lop H Pb Arena Fr Gap Ex _ _ (Ready h Hit H) Align Eval Flow).
- exact(value_writer_sites input ctxt s0 k lower a u h (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA).
- intros o node args Here.
exact(paid_record_writers o input ctxt s0 k lower a u h (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
node (strlit "get_account") args D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA
(or_intror(or_introl eq_refl)) ltac:(discriminate 1) Here). }
refine(activation_credit_dispatch (w2n op) frame_dispatch_call a a u ev rec Kind (reached_root _ _)
Fa (path_mapped _ _ _ _ M Site) Fr Gap _ _ Body).
- intros h z v Hit H Eval;exact(Outcome _ _ _ Hit H Eval (or_introl(ex_intro _ v eq_refl))).
- intros h z ex Hit H Eval;exact(Outcome _ _ _ Hit H Eval (or_intror(ex_intro _ ex eq_refl))).
Qed.
End Qz3377.

Module Qz3378.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz22cc Qz241f Qz2416 Qz2414 Qz2412 Qz2413 Qz1a70 Qzd6e Qzd77 Qz1d8 Qz12c Qzd Qzb Qz45e Qz200 Qz1e Qz7ca Qz1d0 Qza0 Qz2fa6 Qz1e3 Qzf Qz819 Qz1197 Qz15 Qzfe9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Theorem history_guard_rows input ctxt s0 k d u (entry result:S) m ca o lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (function_body guestFn_start_child)entry ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log) ->
mapped entry ->Tables entry ->Key entry ca ->
has_word entry(strlit "cm")m ->has_word entry(strlit "kind")(n2w 2) ->
gas_cell entry m 32=panSem.Word ca ->FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->
create_flow o ->evaluate(function_body guestFn_start_child,entry)=(o,result) ->
exists z last,state_frame result=state_frame last /\creation_locals entry z /\creation_keys entry z /\
(forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q) /\
Tables z /\Key z ca /\preserves_reservations entry z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory entry a) /\
reached(function_body guestFn_start_child)entry create_guard z /\evaluate(create_guard,z)=(o,last).
Proof.
intros D start Site Route U P Run Time Floor J M T K0 Cm Kind Cell Ptr Flow EntryRun.
destruct(creation_prelude entry result m o (proj1 M) Cm Kind Flow EntryRun)
as(z & last & _ & Cx & Init & Guard & Tail & Exit).
set(x:=set_var(strlit "csnap")(ValWord(n2w 0))entry)in *.
assert(Path:reached frame_dispatch_call d child_prelude x).
{ refine(reached_trans _ _ _ _ _ _ Route _).
rewrite start_child_exn_shape;eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
assert(Kx:has_word x(strlit "kind")(n2w 2)).
{ unfold x,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kind. }
assert(Pre:evaluate(child_prelude,x)=(None,z)).
{ rewrite evaluate_eqn;cbn[child_prelude function_body guestFn_start_child body evaluate_body eval].
rewrite Kx;exact Init. }
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ x _ D Site Path(proj1 journal_globals_fixed))J).
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u x z
D U P Site Path Run Time M
(indexed_transfer_tables_same_data entry x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl T)
Jx Floor Cx Cell (created_key_keep entry x _ _ _ _ _ _ (preserve_reservations_frame entry x _ _ _ _ _ eq_refl)K0)
Kx Ptr Pre)as(W & Tz & Kz & Hold & Keys & Hi).
exists z,last;refine(conj Exit(conj(creation_init_locals _ _ Kind Init)(conj Keys(conj Hi(conj Tz(conj Kz(conj _ (conj W(conj Guard Tail))))))))).
exact(preserve_reservations_trans entry x z _ _ _ _ _ (preserve_reservations_frame entry x _ _ _ _ _ eq_refl)Hold).
Qed.
End Entry.
End Qz3378.

Module Qz3379.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz22cc Qz2415 Qz241f Qz2412 Qz2427 Qz2452 Qz2753 Qz240a Qz2448 Qz1a70 Qzd6e Qzd77 Qz12c Qz2d4 Qzd Qzb Qz13e7 Qz45e Qzfc2 Qz200 Qz96 Qz2d0 Qz136 Qze0d Qz1ccc Qzd9f Qz26 Qz1f41 Qz1e Qz2ef Qz7ca Qzf70 Qz1d0 Qza0 Qz3378 Qz1e3 Qz1a68 Qzf Qz1197 Qz15 Qz352 Qz35c Qz209.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Lemma history_creation_depth input ctxt s0 k d u lower ev rec (a entry result:S) m sp fp sender ca bank gas o r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call d ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->frame_record ev ->w2n rec+104<=w2n ev ->
reached frame_dispatch_call d (nonce_tail false) a ->
reached (nonce_tail false) a (function_body guestFn_start_child) entry ->
evaluate(function_body guestFn_start_child,entry)=(r,result) ->
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) ->
has_word entry(strlit "kind")(n2w 2) ->scalar_locals entry resume_args ->
has_word entry(strlit "out_start")(n2w 0) ->has_word entry(strlit "out_size")(n2w 0) ->
qbb d ev rec a ->len_aligned a ev ->spendable a ev+w2n gas+2<=spendable d ev ->
w2n sponge_frontier<=w2n bs ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_key bs tx msg fence first a sender ->created_key a bs tx msg fence first ca ->
has_word entry(strlit "cm")m ->has_word entry(strlit "contract_address")ca ->
has_word entry(strlit "child_mark")sp ->has_word entry(strlit "child_mem_mark")fp ->
scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n sp ->w2n sp<=w2n rec ->
globals entry=globals a |+ (strlit "scratch_ptr",ValWord m) ->
gas_cell entry m 16=panSem.Word sender ->gas_cell entry m 32=panSem.Word ca ->
gas_cell entry m 152=gas_cell a ev 168 ->gas_cell entry m 160=gas_cell a ev 176 ->
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory entry q=memory a q) ->
gas_cell entry m 40=panSem.Word gas ->gas_cell entry m 48=panSem.Word bank ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault d result ev rec) \/
exists z final m bank rv sender sp,
o=Some(panSem.Return(ValWord(n2w 1))) /\
reached frame_dispatch_call d open_target z /\evaluate(open_target,z)=(Some(panSem.Return rv),final) /\
state_frame result=state_frame final /\Tables z /\Key z ca /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\
has_word z(strlit "child_mark")sp /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\gas_cell z m 32=panSem.Word ca /\
gas_cell z m 16=panSem.Word sender /\readable_key bs tx msg fence first z sender /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=w2n rec /\
gas_cell z m 40=panSem.Word gas /\gas_cell z m 48=panSem.Word bank /\
active_child z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
empty_word z /\observed_equal d z ev rec /\len_aligned z ev /\
spendable z ev+w2n gas+2<=spendable d ev.
Proof.
intros D start Site U P Call Cut Fr Gap Path Next Run Outcome Kind Scalars Start Size ((St & Prior) & Buf) Len Credit
Floor J T KeyA Created Cm Ca Ms Fs Low Fits Room Cap Gl From To A B Outside Gas Bank.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Dispatch.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain _ _ _ D)). pose proof(path_mapped _ _ _ _ M0 Site)as Md.
pose proof(path_mapped _ _ _ _ Md Dispatch)as Me.
pose proof(creation_tables a entry _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
assert(Pass:preserves_reservations a entry bs tx msg fence first).
{ intros owns R.
refine(runtime_tables_heap_frame a entry bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
pose proof(created_key_keep a entry bs tx msg fence first ca Pass Created)as K.
assert(Ptr:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Rflow:create_flow r)by(destruct Outcome as[(_ & Ret)|(ex & -> & ->)];[now left|right;exists ex;reflexivity]).
destruct(history_guard_rows bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k d u entry result m ca r lower
D Site Dispatch U P Call Cut Floor (eq_trans (eq_sym(dispatch_journal input ctxt s0 k d _ a _ D Site Path(proj1 journal_globals_fixed)))J)
Me Te K Cm Kind To Ptr Rflow Run)
as(z & final & Exit & Loc & Keys & Hi & Tz & Kz & Hold & Words & Guard & Tail).
assert(High:forall q,w2n m<=w2n q ->memory z q=memory entry q)by(intros;apply Hi;lia).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Fields:forall i,i<280 ->gas_cell z ev i=gas_cell entry ev i)by(intros;apply High;rewrite frame_slot_offset by lia;lia).
pose proof(proj1 St)as(Ev & Cur & (w & Empty) & _).
assert(Active:active_child z ev)by(unfold active_child;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Ev|cbn[frame_keys List.map List.In];auto 8]).
assert(Current:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Cur|cbn[frame_keys List.map List.In];auto 8]).
assert(Em:empty_word z)by(exists w;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Empty|cbn[frame_keys List.map List.In];auto 8]).
assert(Seen:observed_equal d z ev rec).
{ intros q I;assert(H:w2n rec<=w2n q).
{ destruct I as([(i & Small & ->)|Big] & _);[rewrite frame_slot_offset by lia|];lia. }
rewrite High by lia;rewrite Outside by(right;lia);exact(Prior q I). }
assert(SameCredit:forall i,i=32 \/i=64 \/i=192 ->gas_cell z ev i=gas_cell a ev i).
{ intros i I;rewrite Fields by lia;unfold gas_cell;apply Outside;right;rewrite frame_slot_offset by lia;lia. }
assert(Le:len_aligned z ev)by exact(len_aligned_keep a z ev Len(SameCredit 32 ltac:(auto))).
assert(Paid:spendable z ev+w2n gas+2<=spendable d ev)by(unfold spendable,cell_nat;rewrite !SameCredit by auto;exact Credit).
destruct(creation_depth entry z final m r (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm Rflow Tail)
as[(ex & Err & Same)|(rv & dep & Ret & Cell & Depth & Open & Body)].
- left;exists ex.
destruct Outcome as[(_ & val & V)|(_ & _ & V)];[rewrite Err in V;discriminate V|].
split;[now rewrite <-V|].
change(launch_fault d (state_frame result) ev rec);rewrite Exit,Same.
exact(conj Active(conj Current(conj Em(conj Seen(conj Le (N.le_trans _ _ _ (N.le_add_r _ _) (N.le_trans _ _ _ (N.le_add_r _ _) Paid))))))).
- right;exists z,final,m,bank,rv,sender,sp.
destruct Outcome as[(One & _)|(ex & Err & V)];[|rewrite V,Err in Ret;discriminate Ret].
rewrite Ret in Body.
refine(conj One(conj(reached_trans _ _ _ _ _ _ Dispatch(reached_trans _ _ _ _ _ _ Guard Open))(conj Body(conj Exit(conj Tz(conj Kz _)))))).
destruct Loc as(Snap & Names).
split;[unfold has_word;rewrite Names by auto;exact Cm|].
split;[unfold has_word;rewrite Names by auto;exact Kind|].
split.
{ intros key [<-|In];[exact Snap|].
destruct(Scalars key In)as(w0 & H);exists w0;unfold has_word;rewrite Names by auto;exact H. }
split;[unfold has_word;rewrite Names by(right;right;left;reflexivity);exact Ms|].
split;[exact Room|split;[exact Cap|]].
split;[unfold has_word;rewrite Names by(right;right;cbn[resume_args List.map List.In];auto 8);exact Start|].
split;[unfold has_word;rewrite Names by(right;right;cbn[resume_args List.map List.In];auto 8);exact Size|].
split;[unfold has_word;rewrite Names by(right;right;cbn[resume_args List.map List.In];auto 8);exact Ca|].
split;[unfold gas_cell;rewrite High;[exact To|rewrite frame_slot_offset by lia;lia]|].
split;[unfold gas_cell;rewrite High;[exact From|rewrite frame_slot_offset by lia;lia]|].
split.
{ refine(readable_key_keep entry z bs tx msg fence first sender Hold _).
exact(readable_key_keep a entry bs tx msg fence first sender Pass KeyA). }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
split;[lia|split;[lia|]].
pose proof(w2n_lt ev).
split;[unfold gas_cell;rewrite High;[exact Gas|rewrite frame_slot_offset by lia;lia]|].
split;[unfold gas_cell;rewrite High;[exact Bank|rewrite frame_slot_offset by lia;lia]|].
exact(conj Active(conj Current(conj Em(conj Seen(conj Le Paid))))).
Qed.
End Entry.
End Qz3379.

Module Qz337a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2794 Qz237c Qz233f Qz2378 Qz2341 Qz27ee Qz27ef Qz27ec Qz280c Qz27a0 Qz1f60 Qz237a Qz2792 Qz15cb Qz12c Qz1c44 Qzfc2 Qz96 Qz136 Qz24e Qz2791 Qz1cc6 Qz1f40 Qz1d1 Qz1e Qz30f Qz1d0 Qz328e Qz1e3 Qzf Qz15 Qz352 Qz35c Qz188e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_creation_middle (start s h:S) ev rec:
mapped start ->reached Qz15.entry_call start (creation_body false)h ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall o site args,calls_here site(strlit "get_account")args ->
above_continuation(creation_prefix false)h o ev rec site(strlit "get_account")args) ->
after_expansion_meter s h false ev rec.
Proof.
intros M0 At Fr Gap Getter next x Early To More View.
assert(Cut:prefix_target (fun p=>ca_mark p ||account_mark p) [] (creation_body false)=Some creation_account_node)
by reflexivity.
destruct(split_before_stop _ _ _ _ _ _ _ To Cut eq_refl)as(y & ToY & Bind).
assert(First:prefix_target (fun p=>account_mark p ||after_cost_mark p) [] (creation_body false)=Some(price_tail false))
by reflexivity.
destruct(split_before_stop _ _ _ _ _ _ _ ToY First eq_refl)as(z & ToZ & Rest).
pose proof(caller_path_deterministic _ _ _ _ _ _ ToZ Early)as ->.
destruct(caller_path_seq_inv _ _ _ _ _ _ Rest eq_refl)as(mid & Extend & DecMsg).
pose proof(reached_trans _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Early))as Visit.
destruct(expansion_view start next mid s ev rec [RField 1(Var Local(strlit "x"))] M0
(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _)) Fr Gap View Extend)as(Mm & Vm & Paid).
destruct(caller_path_dec _ _ _ _ _ _ _ _ DecMsg eq_refl)as(v & ReadMsg & Last).
pose proof(caller_path_deterministic _ _ _ _ _ _ Last(at_mark account_mark creation_account_node (set_var(strlit "msg")v mid)eq_refl))as Eq.
destruct(reserve_binding_path ca_mark(ca_node false)x y (strlit "a")One(strlit "get_account")[from_target](ca_node false)eq_refl Bind)
as(p & ls & rt & val & out & Entry & Run & Final & _).
pose proof(caller_path_deterministic _ _ _ _ _ _ Final(at_mark ca_mark(ca_node false)(set_var(strlit "a")val(set_locals(locals y)out))eq_refl))as End.
pose proof(creation_getter_path _ _ _ _ ToY eq_refl eq_refl)as Pick.
assert(Ix:rjbL y ev rec y).
{ rewrite Eq;destruct Vm as(((St & _) & Bf & Ga) & _).
exact(conj(conj St(fun _ _=>eq_refl))(conj Bf Ga)). }
destruct(Getter y (before_mark create_mark creation_account_node) [from_target] (conj eq_refl eq_refl)
y p ls rt _ out (cut_path_reaches _ _ _ _ _ Pick) Ix Entry Run Logic.I)as(LiveOut & Keep).
assert(High:forall q,w2n rec<=w2n q ->memory x q=memory mid q)by(intros q Bound;rewrite End;change(memory out q=memory mid q);rewrite(Keep q Bound),Eq;reflexivity).
pose proof Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Slots:forall i,i<=192 ->gas_cell x ev i=gas_cell mid ev i).
{ intros i Bound;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ unfold spendable,Qz352.cell_nat;rewrite !Slots by lia;exact Paid. }
destruct Vm as(((St & Obs) & Bf & Ga) & Len).
refine(conj(conj(conj _ _) _)(len_aligned_keep mid x ev Len(Slots 32 ltac:(lia)))).
- rewrite End;exact(proj1(proj1 LiveOut)).
- intros q W;rewrite <-(Obs q W);apply High;destruct W as[[(i & I & ->)|Hi] _];[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- rewrite End;exact(proj2 LiveOut).
Qed.
End Qz337a.

Module Qz337b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz237c Qz237a Qz5d7 Qz248 Qz45e Qz200 Qz30a Qz306 Qz5d5 Qz5d8 Qz633 Qz30f Qz1d0 Qz432 Qzf Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Example address_floor_checked:
check_marks [] frame_dispatch_call=true /\writes_other_heap frame_dispatch_call=true /\
excludes_site mem_init_mark after_memory_init frame_dispatch_call=true /\
List.forallb(excluded_entry ca_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma reached_address_floor {F}(d x:state 64 F) second:
code d=guest_table ->allocated_through (w2n sponge_frontier)(globals d) ->
reached frame_dispatch_call d (ca_node second)x ->
forall hp,heap_ptr_at x hp ->w2n sponge_frontier<=w2n hp.
Proof.
intros Code Alloc Site hp Ptr.
destruct address_floor_checked as(Marks & Pure & NoInit & Table).
assert(NoReset:forall q y args,reached frame_dispatch_call d q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Mark:ca_mark(ca_node second)=true)by(destruct second;reflexivity).
destruct(runtime_heap_floor frame_dispatch_call d _ Code NoReset ca_mark Table Marks Pure Alloc _ _ Site Mark)
as(h & H & Bound & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;exact Bound.
Qed.
End Qz337b.

Module Qz337c.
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
Import Qz2798 Qz2794 Qz237c Qz233f Qz2378 Qz280b Qz27ee Qz27ef Qz280c Qz237a Qz185a Qz15cb Qz257 Qz13e7 Qz13e3 Qz45e Qzfc2 Qz200 Qz136 Qz428 Qz1cc6 Qz1d1 Qz1e Qz2ef Qz1d0 Qza0 Qz337b Qz432 Qz1e3 Qz45d Qzf Qz15 Qz35c Qz188e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Theorem light_creation_post_charge (start s d h u next pre:S) second ev rec:
mapped start ->reached Qz15.entry_call start(creation_body second)h ->
Scratch h ->code d=guest_table ->allocated_through (w2n sponge_frontier)(globals d) ->
reached frame_dispatch_call d (creation_body second)h ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
caller_path after_cost_mark(price_tail second)next(creation_body second)h ->
access_view s ev rec next ->
evaluate(creation_prefix second,h)=(None,pre) ->

after_expansion_meter s h second ev rec ->
observed_equal s pre ev rec /\len_aligned pre ev /\spendable pre ev<=spendable next ev.
Proof.
intros M At ScratchH Code Alloc Inside Fr Gap Stack Path Early View Exec Middle.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Cut:prefix_target (fun p=>create_mark p ||ca_mark p) [] (creation_body second)=Some(ca_node second))
by(destruct second;reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ Path Cut ltac:(destruct second;reflexivity))as(x & To & Rest).
assert(Cut2:prefix_target (fun p=>ca_mark p ||after_cost_mark p) [] (creation_body second)=Some(price_tail second))
by(destruct second;reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ To Cut2 ltac:(destruct second;reflexivity))as(y & To2 & More).
pose proof(caller_path_deterministic _ _ _ _ _ _ To2 Early)as ->.
destruct(Middle next x Early To More View)as(Vx & Paid).
pose proof(cut_path_reaches _ _ _ _ _ To)as Site.
assert(Layout:Scratch x).

{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
assert(Q:keeps_key(strlit "keccak_st")after_keccak_init(creation_body second)=true /\
keeps_key(strlit "keccak_pad")after_keccak_init(creation_body second)=true)
by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(reached_keeps_key _ _ Cs _ h _ x(proj1 Mh)(proj1 Q)Site))as A.
pose proof(proj2(reached_keeps_key _ _ Cp _ h _ x(proj1 Mh)(proj2 Q)Site))as B.
unfold keccak_scratch_layout;rewrite A,B;exact ScratchH. }

pose proof(reached_address_floor d x second Code Alloc (reached_trans _ _ _ _ _ _ Inside Site))as Low.
destruct(creation_address_view s x u second ev rec (path_mapped _ _ _ _ Mh Site) Fr Gap Vx Layout Low Rest)
as((((_ & Obs) & _) & Al) & Cost).
destruct(before_mark_frame _ _ _ _ _ Path)as(z & Normal & End).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as <-.
change(observed_equal s (state_frame pre) ev rec /\len_aligned (state_frame pre) ev /\
spendable(state_frame pre) ev<=spendable next ev).
rewrite End;refine(conj Obs(conj Al _));change(spendable u ev<=spendable next ev);lia.
Qed.
End Qz337c.

Module Qz337d.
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
Import Qz2798 Qz233f Qz2378 Qz27ef Qz2806 Qz2412 Qz280c Qz27dd Qz185a Qzd Qz1ccb Qz2f31 Qz1cc8 Qz2f3a Qz45f Qz13e7 Qz13e3 Qz45e Qzfc2 Qz200 Qz136 Qzd9f Qz26 Qz1caf Qz428 Qz1cc6 Qz1d1 Qz1e Qz2ef Qz7ca Qz1d0 Qza0 Qz337a Qz337c Qz328e Qz432 Qz1e3 Qzf Qz15 Qz35c.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_meter_tail (s h t:S) second ev rec r:=
forall pre u ls rt mid,let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz1d0.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid t r ->
observed_equal s pre ev rec ->len_aligned pre ev ->spendable pre ev+2<=spendable s ev ->
value_exit s t ev rec r.

Theorem light_creation_outcome input ctxt s0 k lower (s d result h t:S) second r ev rec bs pl rows n bo arr tx log msg fence first builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (creation_body second)h ->state_frame d=state_frame s ->state_frame h=state_frame s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(frame_dispatch_call,d)=(None,result) ->lower<=clock result ->
allocated_through (w2n sponge_frontier)(globals d) ->
executing_stack_state s ev rec ->create_flow r ->
frame_record ev ->w2n rec+104<=w2n ev ->access_view s ev rec s ->
(second=false ->sender_scan h ev rec bs pl rows n bo arr tx log msg fence first builder h) ->
creation_meter_tail s h t second ev rec r ->
evaluate(creation_body second,h)=(r,t) ->value_exit s t ev rec r.
Proof.
intros D start Dispatch Via State E U P DRun Low Alloc Stack Fl Fr Gap View Seed Tail Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Dispatch Via))as M.
destruct(creation_run h t second r M Fl Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & _ & Path & Entry & At & Out)].
- destruct Fl as[(v & ->)|(e & ->)].
+ assert(Cut:prefix_target create_mark [] (creation_body second)=Some(creation_binding second))
by(destruct second;[exact create2_cut|exact create_cut]).
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x & last & Path & _).
destruct(before_mark_frame _ _ _ _ _ Path)as(z & Normal & _).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+ assert(Ms:mapped s)by(change(mapped(state_frame s));rewrite <-E;exact M).
exact(creation_early_fault s h t second ev rec ex E Ms Fr Gap View Early).
- destruct(before_mark_frame _ _ _ _ _ Path)as(z & Normal & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as <-.
assert(Act:active_child h ev)by(change(active_child(state_frame h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(creation_charge_site h u second ev M Fr Path Act)as(next & AfterCharge & Early & Visit & V & Pay).
pose proof(creation_initial_normal s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity)
Dispatch)as Scratch.
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(reached_trans _ _ _ _ _ _ Dispatch Via)as AtH.
assert(Middle:after_expansion_meter s h second ev rec).
{ destruct second;[exact(create2_middle start s h ev rec M0 AtH Fr Gap)|].
refine(light_creation_middle start s h ev rec M0 AtH Fr Gap _).
intros o node args Here.
refine(readable_record_anch input ctxt s0 k lower d result h o ev rec create_mark (function_body guestFn_op_create)
node args D U P Dispatch Via DRun Low Fr Gap Here _).
intros y q vs ret Hit CallE.
destruct(Seed eq_refl)as(Ix & (Idx & Target) & _).
exact(creation_runtime start h y ev rec bs pl rows n bo arr tx log builder msg fence first node args q vs ret
(proj1 M0) AtH M Fr Gap Ix Idx Target Hit Here CallE). }
destruct(light_creation_post_charge start s d h u next pre second ev rec M0 AtH ScratchH
(proj1(path_mapped _ _ _ _ M0 Dispatch)) Alloc Via Fr Gap Stack Path Early Start Exec Middle)as(Seen & Len & Cost).
change(spendable next ev+12000<=spendable(state_frame h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Budget:spendable pre ev+2<=spendable s ev)by lia.
exact(Tail pre u ls rt mid Exec Eq Path Entry At Out Seen Len Budget).
Qed.
End Qz337d.

Module Qz337e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ae5 Qz209d Qz2f9a Qz209e BBCopy Qz233f Qz22cc Qz2412 Qz2753 Qz2752 Qz2448 Qz27dd Qz1f71 Qzd Qzb Qz1cc8 Qz2f92 Qz13e3 Qz17d9 Qz45e Qzfc2 Qz200 Qz274 Qz206 Qz207 Qz136 Qz203 Qzc4 Qz490 Qzfc5 Qz26 Qz30c Qz13d6 Qz1bc3 Qz1cb0 Qz2ef2 Qz1f40 Qzf58 Qz70 Qz1e Qz2c4 Qz47f Qz2ef Qz7ca Qzeb Qz1d0 Qza0 Qza1 Qz337d Qz2fff Qz2fe4 Qz432 Qzf Qz1fea Qz15 Qz6f Qz2f5e Qz2f7d Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_tail_cases (a:S) op ev rec:=
forall d e t r,op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
evaluate(creation_handler d,e)=(r,t) ->create_flow r ->
forall bs tx msg fence first,
(forall pre,evaluate(creation_prefix d,e)=(None,pre) ->launch_cell e ev rec msg 32 pre) ->
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152) ->
creation_meter_tail a e t d ev rec r.

Lemma payment_creation_dispatch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
bb_aw_head start (lower+1) ->all_creation103 start (lower+1) ->
forall head x y j,reached Qz15.entry_call start driver head ->Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->(lower+1)<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->
len_aligned a ev ->creation_tail_cases a (w2n op) ev rec ->launch_result a u ev rec.
Proof.
intros D start U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Pb Fr Gap Arena Align Tail.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower+1<=clock u)in Cut;lia).
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Journal & Fields & Links).
pose proof(proj1 Ix)as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Site)as(block & B & Floor).
fold a in Bs;rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:(lower+1)<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:(lower+1)<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head (lower+1) Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(creation_active_slot a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Link)as Init.
assert(Alloc:allocated_through (w2n sponge_frontier)(globals a))by(exists hp;split;[exact Ptr|split;[clear -Floor Fit Thp Fm Size First;lia|exact Lim]]).
assert(Targ:readable_target bs tx msg fence first a ev)by exact(readable_target_frame bs tx msg fence first x a ev eq_refl Target).
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Eop as[->| ->];cbn[List.In];auto 8).
assert(Outcome:forall e t r,reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))e ->
state_frame e=state_frame a ->evaluate(function_body(opcode_decl(w2n op)),e)=(r,t) ->
create_flow r ->value_exit a t ev rec r).
{ intros e t r Handler Ea Eval Flow.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:function_body(opcode_decl(w2n op))=creation_handler d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(receipt_handler_sender input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix & Sender).
refine(light_creation_outcome input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder
D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap (conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)
_ (Tail d e t r Op Handler Ea Eval Flow bs tx msg fence first (fun p B=>Prefix p None B Logic.I) Sender) Eval).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
refine(activation_credit_dispatch (w2n op) frame_dispatch_call a a u ev rec Kind (reached_root _ _)
Fetch (path_mapped _ _ _ _ M Site) Fr Gap _ _ Body).
- intros h z v Hit H Eval;exact(Outcome _ _ _ Hit H Eval (or_introl(ex_intro _ v eq_refl))).
- intros h z ex Hit H Eval;exact(Outcome _ _ _ Hit H Eval (or_intror(ex_intro _ ex eq_refl))).
Qed.
End Qz337e.

Module Qz337f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz2345 Qz2448 Qz1a70 Qz12c Qzd Qzb Qz1cc8 Qz2f92 Qz2f62 Qz2e6 Qz13e7 Qz13e1 Qz13e3 Qz200 Qz96 Qz2ef2 Qz95b Qz2f2a Qz2f2e Qz2f00 Qz2f29 Qz7ca Qz1d0 Qz1e3 Qzf Qz1d85 Qz15 Qz352 Qz35c Qzb4.
Import Qz1f44 Qz1f41 Qzfc5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Theorem light_creation_getter_credit input ctxt s0 k lower (a u h x:S) ev rec bs tx msg fence first ls z val addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
named_indexed_sender a h ev bs tx msg fence first ->executing_stack_state h ev rec ->w2n rec+104<=w2n ev ->
placed_frame_buffer h ev ->clear_step h x ev ->
let g:=set_locals ls(dec_clock x)in
reached gc_body h(function_body guestFn_get_account)g ->
has_word g(strlit "addr")addr ->readable_key bs tx msg fence first h addr ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
qbb h ev rec post /\observed_equal h post ev rec /\gas_cell post ev 32=gas_cell h ev 32 /\
spendable post ev=spendable h ev.
Proof.
intros Decl start U P Site Rd DRun Cut
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & LoSp & Le & Link & Tables & Journal)
Stack Gap Buf Clear g Child Addr Key0 Body post.
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity) D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
pose proof(lookup_indexes_frame x g _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ig.
assert(Kg:readable_key bs tx msg fence first g addr).
{ refine(readable_key_regions bs tx msg fence first x g addr _ Key).
intros owns R;exists owns;exact(conj(preserve_reservations_frame x g bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
assert(Phase:readable_phase true g tx addr).
{ destruct(readable_key_reads bs tx msg fence first g addr Kg (proj2(proj2 Ig)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup g bs tx addr (proj2(proj2 Ig))(band_lookup_key g bs pl rows n bo arr tx log builder msg fence first addr Ig Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ig)))High).
- right;exact Res. }

destruct(executing_scratch_ptr h ev rec Stack)as(cur & Cur & Lower & Upper).
assert(Sg:FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord cur)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord cur));now rewrite(proj1 Clear). }
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros q I.
exact(readable_account_high input ctxt s0 k g z val q cur lower bs pl rows n bo arr tx log builder msg fence first
Decl (reached_trans _ _ _ _ _ _ Site Hit) (proj1 Ig) addr Phase Addr Sg ltac:(lia) ltac:(lia) U P Body ltac:(lia)). }
assert(Watch:forall q,w2n rec<=w2n q ->(forall i,List.In i [144;152;216] ->q<>(ev+n2w i)%w) ->
memory post q=memory h q).
{ intros q I Away;transitivity(memory x q);[exact(High q I)|exact(proj2(proj2(proj2 Clear))q Away)]. }
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
split.
{ assert(Bx:qbb h ev rec x).
{ refine(qbb_write h x h ev rec Fr Gap (proj1 Clear) _ (conj(conj Stack(fun _ _=>eq_refl))Buf)).
intros q Q;apply(proj2(proj2(proj2 Clear)));intros i I Same;subst q.
destruct Q as[Lo|[Hi|(j & J & Eq)]].
- cbn in I;rewrite frame_slot_offset in Lo by lia;lia.
- cbn in I;rewrite frame_slot_offset in Hi by lia;lia.
- apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I,J;lia. }
exact(qbb_data h z post ev rec eq_refl
(readable_account_light input ctxt s0 k g z h ev rec val cur lower bs pl rows n bo arr tx log builder msg fence first
Decl (reached_trans _ _ _ _ _ _ Site Hit) U P Body ltac:(lia) Fr Gap (proj1 Ig) addr Phase Addr Sg Lower Upper
(qbb_data h x g ev rec eq_refl Bx))). }
split.
- intros q (See & _);apply Watch.
+ destruct See as[(i & I & ->)|Hi];[rewrite frame_slot_offset by lia|];lia.
+ intros i I;apply separated_live_slot;[exact(observation_outside ev rec q Gap See)|exact Top|cbn in I;lia].
- assert(W:forall i,i=32 \/i=64 \/i=192 ->gas_cell post ev i=gas_cell h ev i).
{ intros i I;apply Watch;[rewrite frame_slot_offset by lia;lia|].
intros j J Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
split;[apply W;auto|unfold spendable,cell_nat;rewrite !W by auto;reflexivity].
Qed.
End Qz337f.
