From Candidate Require Import ProofBatch0089 ProofBatch0105 ProofBatch0104 ProofBatch0073 ProofBatch0002 ProofBatch0062 ProofBatch0056 ProofBatch0066 ProofBatch0000 ProofBatch0039 ProofBatch0051 ProofBatch0010 ProofBatch0060 ProofBatch0083 ProofBatch0127 ProofBatch0057 ProofBatch0092 ProofBatch0011 ProofBatch0021 ProofBatch0028 ProofBatch0007 ProofBatch0006 ProofBatch0065 ProofBatch0034 ProofBatch0128 ProofBatch0129 ProofBatch0004 ProofBatch0087 ProofBatch0029 ProofBatch0022 ProofBatch0070 ProofBatch0053 ProofBatch0044 ProofBatch0054 ProofBatch0096 ProofBatch0078 ProofBatch0118 ProofBatch0001 ProofBatch0090 ProofBatch0071 ProofBatch0119 ProofBatch0038 ProofBatch0133 ProofBatch0132 ProofBatch0085 ProofBatch0040 ProofBatch0058 ProofBatch0036 ProofBatch0067 ProofBatch0027 ProofBatch0052 ProofBatch0014 ProofBatch0059 ProofBatch0061 ProofBatch0126 ProofBatch0123 ProofBatch0094 ProofBatch0088 ProofBatch0124 ProofBatch0097 ProofBatch0098 ProofBatch0023 ProofBatch0063 ProofBatch0069 ProofBatch0024 ProofBatch0077 ProofBatch0030 ProofBatch0035 ProofBatch0064 ProofBatch0055 ProofBatch0076 ProofBatch0081 ProofBatch0012 ProofBatch0074 ProofBatch0075 ProofBatch0048 ProofBatch0031 ProofBatch0072 ProofBatch0117 ProofBatch0003 ProofBatch0041 ProofBatch0043 ProofBatch0025 ProofBatch0091 ProofBatch0045 ProofBatch0086 ProofBatch0013 ProofBatch0130 ProofBatch0100 ProofBatch0103 ProofBatch0115 ProofBatch0068 ProofBatch0109 ProofBatch0082 ProofBatch0122 ProofBatch0121 ProofBatch0107 ProofBatch0101 ProofBatch0106 ProofBatch0125 ProofBatch0120 ProofBatch0080 ProofBatch0084 ProofBatch0099 ProofBatch0095 ProofBatch0111 ProofBatch0093 ProofBatch0108 ProofBatch0131 ProofBatch0134 ProofBatch0102 ProofBatch0135.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list extra.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.compiler.encoders.asm Require asm.

Module Qz3b80.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.


Import Qz32fe Qz3301 Qze99 Qz81 Qz54 Qz2ac.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A region of memory that the storage cache of the client must stay clear of. It is fixed for a whole message, lies
   at or below the transaction record (72 bytes, which it may include), and is carried through the process's cache exit fact by a section parameter. *)

Class clear_area:=area_piece:word 64->N->Prop.
Definition clear_gap {ClearZone:clear_area} (bs arr tx:word 64) (item:table_instance):=
cache_array_gap bs arr item /\
forall p len,area_piece p len ->(88<=w2n p /\16<=len /\w2n p+len<=w2n tx+72) /\
forall c k,instance_segments item c k ->segment_apart p len c k.

Section ClearArea.
Context {ClearZone:clear_area}.
Definition process_cache_exit (start s:S) bs arr tx msg fence first packet :=
exists world item (owns:word 64->N->Prop) bytes,
owns fence (w2n first-w2n fence) /\
(forall b len,instance_segments item b len ->segment_apart msg 176 b len) /\
owns packet bytes /\96<=bytes /\
witness_cache_after_workspaces start world /\cache_placed s world bs /\
live_cache s world item /\clear_gap bs arr tx item /\
(forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->
segment_apart b len packet 96 /\owns b len) /\
runtime_tables_owning s bs tx msg fence first owns.

(* What a state must give for the region before the cache fact is first set up. *)
Definition area_ready (tx:word 64) (s:S):=
(forall p len,area_piece p len ->88<=w2n p /\16<=len /\w2n p+len<=w2n tx+72) /\
forall w q,live_cache s w q ->forall p len,area_piece p len ->forall c k,instance_segments q c k ->segment_apart p len c k.

Lemma plain_cache_exit (start s:S) bs arr tx msg fence first packet:
process_cache_exit start s bs arr tx msg fence first packet ->
Qz3302.process_cache_exit start s bs arr tx msg fence first packet.
Proof.
intros(world & item & owns & bytes & Region & MsgGap & Own & End & Work & Place & Live & Gap & Apart & Tables).
exists world,item,owns,bytes;exact(conj Region(conj MsgGap(conj Own(conj End(conj Work(conj Place(conj Live(conj(proj1 Gap)(conj Apart Tables))))))))).
Qed.

(* The region is clear of the cache wherever the exit fact holds. *)
Lemma area_clear_at_exit (start s:S) bs arr tx msg fence first packet w q:
process_cache_exit start s bs arr tx msg fence first packet ->live_cache s w q ->
forall p len,area_piece p len ->forall c k,instance_segments q c k ->segment_apart p len c k.
Proof.
intros(world & item & owns & bytes & _ & _ & _ & _ & _ & _ & Live & (_ & Gap) & _) Other p len Piece.
destruct Live as(h & H & _ & _ & _ & N1 & (_ & A1) & _ & _ & R1);destruct Other as(h' & H' & _ & _ & _ & N2 & (_ & A2) & _ & _ & R2).
unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
rewrite N1 in N2;injection N2 as <-;rewrite A1 in A2;injection A2 as Addr.
assert(E:item=q)by exact(reusable_address_unique s h h item q(fresh_instance_is_reusable _ _ _ R1)(fresh_instance_is_reusable _ _ _ R2)Addr).
subst q;exact(proj2(Gap p len Piece)).
Qed.

Lemma process_exit_frame (start x y:S) bs arr tx msg fence first packet:
state_frame y=state_frame x ->
process_cache_exit start x bs arr tx msg fence first packet ->
process_cache_exit start y bs arr tx msg fence first packet.
Proof.
intros Frame (world & item & owns & bytes & Region & MsgGap & Own & End & Work & Place & Live & Gap & Apart & Tables).
exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
refine(conj Own(conj End(conj Work(conj _(conj _(conj Gap(conj Apart _))))))).
- change(cache_placed(state_frame y)world bs);rewrite Frame;exact Place.
- exact(live_cache_same x y world item Live (f_equal (fun s=>(memory s,globals s)) Frame)
(f_equal (@memaddrs 64 _) Frame)(f_equal (@be 64 _) Frame)).
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
assert(G:reusable_instance_group y h owns ((os++fs)++ws)).
{ refine(runtime_group_data_frame x y h h _ _ Group0 (N.le_refl _)
(f_equal (@memaddrs 64 _) Frame)(f_equal (@be 64 _) Frame) _).
intros;exact(f_equal(fun z=>memory z _) Frame). }
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:match goal with |- ?Z => let app := eval pattern y in Z in lazymatch app with ?P _ => change(P(state_frame y));rewrite Frame;assumption end end.
Qed.

Theorem process_exit_to_wrapper (start mid post last ret:S) bs arr tx msg fence first packet:
mapped post ->state_frame post=state_frame mid ->has_word post(strlit "out")packet ->
evaluate(frame_results,post)=(Some(panSem.Return(ValWord packet)),last) ->
state_frame ret=state_frame last ->w2n msg+176<=w2n packet ->
process_cache_exit start mid bs arr tx msg fence first packet ->
entry_cache start ret bs arr.
Proof.
intros M Frame Out Run Final Room Exit.
destruct(process_exit_frame start mid post bs arr tx msg fence first packet Frame Exit)
as(world & item & owns & bytes & Region & MsgGap & Own & End & Work & Place & Live & Gap & Apart & Tables).
apply(entry_cache_frame start last ret bs arr Final).
exact(process_results_cache start post last bs arr tx msg fence first world item owns packet bytes _
M Out Room Own End Work Place Live (proj1 Gap) Apart Tables Run).
Qed.

End ClearArea.
End Qz3b80.

Module Qz3b81.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.


Import Qz32fe Qz3301 Qze99 Qz81 Qz54 Qz2ac.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3b80 Qz1e6c Qz3b2 Qz2c2 Qz15be.

Local Example collision_ws:
call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)collision_stores=true.
Proof. vm_compute;reflexivity. Qed.

Theorem packet_cache_writes (start s t:S) bs arr tx msg fence first packet p rv:
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
(p=frame_results \/ (p=collision_stores /\empty_word s)) ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Out AfterMsg Kind Run
(world & item & owns & bytes & Guard & MsgGap & Owned & End & Work & Place & Live & Gap & Apart & Tables).
pose proof Tables as(hp & os & fs & warm & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;refine(full_globals_sound k _ (preserves_key_sound k 5) p _ s t _ (proj1 M) Run).
destruct Kind as[->|[-> _]];[pose proof result_catalog_keys as Check|pose proof collision_catalog_keys as Check];
rewrite forallb_forall in Check;exact(Check k K). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 5) p _ s t _ (proj1 M) Run).
destruct Kind as[->|[-> _]];[apply results_cache_keys;auto|exact collision_ws]. }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ destruct Kind as[->|[-> Empty]].
{ intros a Bound;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia. }
rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)collision_rows ->scalar_field [] e).
{ intros d e I;cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;reflexivity. }
destruct(output_scalar_writes collision_rows s t packet rv Out Empty Fields Run)as(_ & Away).
intros a Dist;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;auto. }
rewrite frame_slot_offset in Dist by(pose proof(w2n_lt hp);lia);lia. }
assert(New:runtime_tables_owning t bs tx msg fence first owns).
{ refine(reserved_tables_across_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align
(conj(N.le_refl _)High) AfterMsg Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros;apply Keep;lia. }
exists world,item,owns,bytes.
refine(conj Guard(conj MsgGap(conj Owned(conj End(conj Work(conj _(conj _(conj Gap(conj Apart New))))))))).
all:destruct Live as(h & H & A & Cap & Low & Cache).
all:(pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready); destruct Place as(lo & hi & Min & Forest); pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _); unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->).
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists h;split;[unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|].
refine(conj A(conj Cap(conj Low(cache_regions_frame s t h h world item Cache (N.le_refl _) Ws Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold contained_word in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(proj1 Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold segment_apart in Sep;lia.
Qed.

End ClearArea.
End Qz3b81.

Module Qz3b82.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.


Import Qz32fe Qz3301 Qze99 Qz81 Qz54 Qz2ac.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3b80 Qz3218 Qz3240 Qz3242 Qzd65 Qz8b7 Qzd66 Qzd62 Qzddd Qz22f1 Qzd52.

Lemma allocation_active (s:S) bs tx msg fence first (small owns:word 64->N->Prop):
message_tables_owning s bs tx msg fence first owns ->
(forall b len,small b len ->owns b len) ->
message_tables_owning s bs tx msg fence first small.
Proof.
intros (h & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & Wr & G & ND & Bounds) Cover.
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros b len R;exact(Bounds b len(Cover b len R))]].
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R & Sep);split;[exact R|].
intros b len c k Own;exact(Sep b len c k(Cover b len Own)).
Qed.

(* Keep the original array gap when the cache was relocated in a
   previous transaction. The new output packet is allocated above it. *)
Theorem packet_cache_seed (start s en:S) bs pl rows n bo arr tx log buf msg fence first packet stop owns:
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
entry_cache start s bs arr ->
area_ready tx s ->
message_tables_owning s bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->
FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
process_cache_exit start en bs arr tx msg fence first packet /\
creation_cache en bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros (world & item & Gaps & Place & Live & Journal & Group)
(h & w & q & Hw & Work & W & _ & Gap) (Bounded & Beside) Tables Cover Heap Span Key.
pose proof Live as Entry.
destruct Live as(hp & H & A & Cap & Low & Ready).
pose proof Ready as(Name & (_ & Slot) & _ & _ & R).
destruct W as(Name0 & (_ & Slot0) & _ & _ & R0).
rewrite Name in Name0;injection Name0 as <-.
rewrite Slot in Slot0;injection Slot0 as Addr.
assert(E:item=q)by exact(reusable_address_unique s hp h item q (fresh_instance_is_reusable _ _ _ R)(fresh_instance_is_reusable _ _ _ R0)Addr).
subst q.
pose proof(message_recover_ownership s bs pl rows n bo arr tx log _ msg fence first _
(allocation_active s bs tx msg fence first _ owns Tables Cover) Group)as Protected.
pose proof Heap as[Before After Align Bounds Bs Ts D B Keep].
unfold heap_ptr_at in Before,H;rewrite Before in H;injection H as <-.
pose proof Tables as(top & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in Ptr;rewrite Before in Ptr;injection Ptr as <-.
destruct(placed_cache_frame s en packet stop packet bs world item Heap (N.le_refl _) Key Ready Place ltac:(lia))as(_ & NewPlace).
assert(NewLive:live_cache en world item).
{ exists stop;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame s en packet stop world item Ready (proj1 Bounds) Key D B _).
intros b len a Reg Cell;apply Keep;pose proof(cache_regions_fit s packet world item Low Ready b len Reg);unfold contained_word in Cell;lia. }
set(base:=cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
pose proof(reserve_message_buffer s en bs tx msg fence first packet stop base Protected Before After Align
ltac:(lia) Bs Ts D B Keep)as More.
split.
- exists world,item,(add_interval base packet stop),(w2n stop-w2n packet).
split;[exact(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))|].
split;[intros b len Seg;exact(proj2(proj2(Gaps b len Seg)))|].
refine(conj (or_intror(conj eq_refl eq_refl))(conj _ (conj Work(conj NewPlace(conj NewLive(conj _ (conj _
(seed_owned_runtime_tables en bs tx msg fence first _ More)))))))).
+ lia.
+ split;[intros b len Seg;destruct(Gap b len Seg)as[L|[L _]];auto|].
intros p len Piece;split;[exact(Bounded p len Piece)|].
exact(Beside world item Entry p len Piece).
+ intros b len Seg Late;split;[|exact(or_introl(or_intror(or_intror Seg)))].
left;exact(proj2(proj2(cache_regions_fit s packet world item Low Ready b len(or_intror Seg)))).
- exists world,item;refine(conj Gaps(conj NewPlace(conj NewLive(conj Journal _)))).
apply seed_owned_runtime_tables.
exact(allocation_active en bs tx msg fence first base _ More
(fun b len Own=>or_introl Own)).
Qed.


Import Qz1c4d.
Lemma creation_cache_frame (x y:S) bs pl rows n bo arr tx log buf msg fence first:
state_frame y=state_frame x ->
creation_cache x bs pl rows n bo arr tx log buf msg fence first ->
creation_cache y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Frame (world & item & Gaps & Place & Live & Journal & Group).
exists world,item;refine(conj Gaps(conj _(conj _(conj Journal
(owning_state_frame x y bs tx msg fence first _ Frame Group))))).
- change(cache_placed(state_frame y)world bs);rewrite Frame;exact Place.
- exact(live_cache_same x y world item Live (f_equal (fun s=>(memory s,globals s)) Frame)
(f_equal (@memaddrs 64 _) Frame)(f_equal (@be 64 _) Frame)).
Qed.

Lemma allocation_heap_frame (s x y:S) packet stop:
table_heap_frame s x packet stop ->state_frame y=state_frame x ->
table_heap_frame s y packet stop.
Proof.
intros H E;destruct H;constructor;try assumption.
all:match goal with |- ?Z => let app := eval pattern y in Z in lazymatch app with ?P _ => change(P(state_frame y));rewrite E;assumption end end.
Qed.

End ClearArea.
End Qz3b82.

Module Qz3b83.
Import Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qzd65 Qz8b7 Qzd4 Qz1 Qz1e6f Qzd62 Qz19d2 Qz2df7 Qz23 Qz18 Qz3b3 Qz1fe2 Qzdbd Qz2df9 Qz382 Qz164a Qz1e08 Qz2e5c Qz2e5b Qz2ac Qz5d5 Qz81 Qz3510 Qz3512 Qz352b Qz3511 Qz348c Qz1620 Qz1d2a Qzd66 Qzf7 Qz5 Qz1e Qz8f2 Qz159 Qz1615 Qz19d1 Qz1e5d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz352c Qz1659 Qz17c Qz6ad Qzfda Qzd54 Qz1776 Qzf0d.

Import alignment.

Import HostMemory.
Import Qz352d Qz3220 Qz3513 Qz351d Qz3218 Qz321a Qz44f.
Import Qz3b80.
Import Qz3b81.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz1e Qze1 Qze3 Qz54 Qz1 Qz382 Qz175 Qz164a Qz1d27 Qz1659 Qz1d28 Qzd65 Qzf0d Qzd66 Qzd62 Qz3b3 Qz4a2 Qz8b7 Qz13ac Qz118e Qz15bc Qz1394 Qz140e Qzd57 Qzd5d Qzd4f Qzd5e Qz378 Qzddd Qz159 Qz81 Qz8f2 Qzd52 Qzd4 Qz1656 Qz1615 Qzccc Qz1da Qz1393.
Import Qz1620 Qz4a Qz6ac Qz8b8 Qz23 Qzf7.
Import Qz18 Qz2ac Qz173 Qz4f Qz5fa.
Import Qz1d29 Qz15c3.
Import Qz670 Qz107e.
Open Scope N_scope.


Import Qz352e Qz3b80 Qz3301 Qz1398 Qz3325 Qzd77 Qz26ba Qz3b82.
Section Children.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition process_cache_child (entry:S) msg tx log buf dir floor fence first (regions:word 64->N->Prop):=forall en mid frame packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
(FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals entry)(strlit "journal_n")) ->
(forall p z,reached process_body en p z ->creation_journal_names z log) ->
wrapper_packet_origin start lower process_body en msg packet ->reached Qz1e.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->
creation_cache en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
process_cache_exit start mid bs arr tx msg fence first packet.

Definition creation_cache_child (entry:S) msg tx log buf dir floor fence first (regions:word 64->N->Prop):=forall route last packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached Qz1e.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->

table_heap_frame entry route packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
(forall key,List.In key storage_globals ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached message_wrapper entry route_site route ->registered route ->
creation_cache route bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start route bs arr tx msg fence first packet ->
process_cache_exit start last bs arr tx msg fence first packet.


Definition wrapper_cache_children site ls ret val:=
payment_children_for start lower bo arr pl rows n bs ws site ls ret val
(fun entry ptr msg tx log buf dir floor fence first owns watch=>
creation_cache site bs pl rows n bo arr tx log buf msg fence first ->
entry_cache start entry bs arr ->area_ready tx entry ->
(sourceBase<=w2n ptr ->process_cache_child entry msg tx log buf dir floor fence first owns) /\
(ptr=n2w 0 ->creation_cache_child entry msg tx log buf dir floor fence first owns)).

(* The exit fact, with the region clear of the cache, at the wrapper's return. *)
Definition wrapper_clear_cases site ls ret val:=
payment_children_for start lower bo arr pl rows n bs ws site ls ret val
(fun entry ptr msg tx log buf dir floor fence first owns watch=>
creation_cache site bs pl rows n bo arr tx log buf msg fence first ->
entry_cache start entry bs arr ->area_ready tx entry ->
exists packet,val=ValWord packet /\process_cache_exit start ret bs arr tx msg fence first packet).

Theorem wrapper_children_cache site ls ret val:
mapped start ->wrapper_cache_children site ls ret val ->
wrapper_clear_cases site ls ret val.
Proof.
intros M Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache Ready.
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache Ready)as(Process & Create).
destruct Layout as(Named & Region & Cell & Low & _ & _ & _ & _ & Cat).
assert(Visit:reached Qz1e.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(message_buffer_allocated s ret val (proj1 Ms) Run)as(packet & -> & Hp & _).
assert(Origin:forall p en,reached message_wrapper s p en ->wrapper_packet_origin start lower p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct(payment_registered_route s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)
as(route & last & stop & To & End & Frame & Msg & Target & Out & Room & Span & Heap & Keys & Globals & Init).
pose proof(reached_return_time _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Visit To)as AtRoute.
destruct(packet_cache_seed start s route bs pl rows n bo arr tx log buf msg fence first packet stop owns
(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)
Cache Ready Tables (fun b len Own=>or_introl(or_introl Own)) Heap Span
(Globals (strlit "ws") ltac:(unfold storage_globals;cbn;tauto)))as(Placed & ColdCache).
exists packet;split;[reflexivity|].
destruct Low as[->|Low].
- apply(process_exit_frame start last ret bs arr tx msg fence first packet Frame).
exact(Create eq_refl route last packet stop (Origin _ _ To) AtRoute
End ltac:(lia) Msg Target Out Room Span Heap Keys Globals To Init ColdCache Placed).
- pose proof(path_mapped _ _ _ _ M AtRoute)as Mr.
destruct(ordinary_route_result_path route last packet msg (proj1 Mr) Out Msg
(system_guard_on_return route last msg ptr _ Msg Target Low End) End)
as(en & mid & frame & post & Inside & Body & EnFrame & Message & ResultAt & Post & Bind & Result).
pose proof(reached_return_time _ _ _ _ Inside)as Time;rewrite End,Body in Time;cbn[snd]in Time.
apply(process_exit_frame start last ret bs arr tx msg fence first packet Frame).
refine(packet_cache_writes start post last bs arr tx msg fence first packet _ _
(path_mapped _ _ _ _ Mr ResultAt) Bind Room (or_introl eq_refl) Result
(process_exit_frame start mid post bs arr tx msg fence first packet Post _)).
assert(Names:forall p z,reached process_body en p z ->creation_journal_names z log).
{ intros p z R.
exact(creation_journal_reached message_wrapper s _ z log (proj1 Ms)
ltac:(split;vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ To (reached_trans _ _ _ _ _ _ Inside R)) (proj1 Journal)). }
assert(Count:FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ change(FLOOKUP(globals(state_frame en))(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
rewrite EnFrame;exact(Globals _ (or_introl eq_refl)). }
refine(Process Low en mid frame packet stop Count Names (Origin _ _ (reached_trans _ _ _ _ _ _ To Inside))
(reached_trans _ _ _ _ _ _ AtRoute Inside) Body ltac:(lia) Message Room Span
(allocation_heap_frame s route en packet stop Heap EnFrame) _
(registered_message_frame route en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ EnFrame Init)
(creation_cache_frame route en bs pl rows n bo arr tx log buf msg fence first EnFrame ColdCache)
(process_exit_frame start route en bs arr tx msg fence first packet EnFrame Placed)).
intros field I;change(FLOOKUP(globals(state_frame en))field=FLOOKUP(globals s)field);rewrite EnFrame;exact(Keys field I).
Qed.
End Children.

End ClearArea.
End Qz3b83.

Module Qz3b84.
Import Qz107e Qz114a.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qzed2 Qz6a5 Qze96.

Import Qz31e2 Qz3076 Qz3055 Qz1342 Qz15bf Qz22e7 Qzd5a Qz1f45.
Import Qz31e3 Qz31e0.
Import Qz1c74 Qz32ba Qz8b7 Qzd65 Qz1386.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzc08 Qz1432 Qz1c09 Qz1f0a Qz3218 Qz3b80 Qz20d6 Qz1f38 Qz11ce Qz3242 Qzc0d.
Import Parameters.

Section Interval.
Variables (s t:S) (bs tx msg fence first hp top:word 64).
Hypotheses (H:heap_ptr_at s hp) (End:heap_ptr_at t top) (Al:aligned 3 top)
(Grow:w2n hp<=w2n top<=w2n heap_limit)
(Dom:memaddrs t=memaddrs s) (Byte:be t=be s).
Lemma cache_in_interval world item:
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
live_cache s world item ->cache_placed s world bs ->w2n bs<=w2n hp ->
live_cache t world item /\cache_placed t world bs.
Proof.
intros W Keep (h & Ptr & A & Cap & Low & Ready) (lo & hi & Min & Forest) Bound.
pose proof(heap_fold s hp h H Ptr)as ->.
split.
- exists top;exact(conj End(conj Al(conj(proj2 Grow)(conj Low
(witness_cache_word_frame s t hp top world item Ready (proj1 Grow) Dom Byte W Keep))))).
- pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Ready as(_ & (_ & Slot) & Size & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia.
Qed.

Variables (pl rows n bo arr log buf:word 64).
Hypotheses (BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
(Mem:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).

Lemma owning_interval (owns:word 64->N->Prop) world item:
runtime_tables_owning s bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & Layout)(q & os & fs & ws & Target).
pose proof(heap_fold s hp h H(proj1 Layout))as ->.
pose proof(heap_fold s hp q H(proj1 Target))as ->.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & W & G & _).
pose proof Target as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B' & T' & W' & G' & _).
assert(E:old=os /\fresh=fs /\warm=ws).
{ split;[|split].
- refine(bound_reusable_rows_unique s hp hp bs _ _ _ B B' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now left.
- refine(bound_reusable_rows_unique s hp hp tx _ _ _ T T' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now right.
- refine(bound_reusable_rows_unique s hp hp msg _ _ _ W W' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;now right. }
destruct E as(<- & <- & <-).
assert(Lay:runtime_lookup_layout s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm).
{ destruct Layout as(P & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(or_introl O))]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(or_introl O)P0)]. }
assert(Keep:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a (lookup_layout_above_block s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)
(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
exact(keep_lookup_rows s bs tx msg fence first hp old fresh warm owns Target t top End Al Grow BG TG Dom Byte Keep).
Qed.
End Interval.

Import Qz21ab Qz11c8.

Theorem packet_interval (start s t:S) hp top bs pl rows n bo arr tx log buf msg fence first packet
(other:word 64->N->Prop) world:
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_tables_owning s bs tx msg fence first other ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
runtime_tables_owning t bs tx msg fence first other /\
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Name Mem More
(w & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s w item u q Live L)as(-> & ->).
pose proof Live as(h & Ptr & _ & _ & _ & Slot & (_ & Eq) & _ & Room & _).
rewrite Name in Slot;injection Slot as <-.
pose proof Group as(h0 & _ & _ & _ & Ptr0 & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(heap_fold s hp h0 H Ptr0)as ->.
assert(Low:w2n world<=w2n bs).
{ destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
destruct(cache_in_interval s t bs hp top H Top Al Grow Dom Byte world item W Mem Live Place ltac:(lia))as(New & P).
pose proof(owning_interval s t bs tx msg fence first hp top H Top Al Grow Dom Byte pl rows n bo arr log buf BG TG
ltac:(intros;apply Mem;lia))as Frame.
split;[exact(Frame other world item Group More)|split].
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ world item Group Group))))).
- exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart
(Frame _ world item Group Tables)))))))).
Qed.

End ClearArea.
End Qz3b84.

Module Qz3b85.
Import Qz32dd Qz32ba Qz1ef9 Qz1051 Qz107e Qz15bf Qzd65.
Import Qz30cc Qz30c9.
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
Import Qz2373 Qz23ec Qz26ba Qz23e6 Qz26ab Qz8b7 Qz2f2 Qz17c Qz1218 Qz450 Qz150a Qz44f Qzde Qz8b1 Qz23 Qz319 Qzd52 Qz455 Qz18 Qz616 Qz1956 Qz3dc Qze1 Qz31e Qz81 Qz479 Qz308e Qz30ce Qze3 Qz5 Qz12ab Qz1e Qz8b3.
Import Qz30cc Qz30c9.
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
Import Qz2373 Qz21fc Qz21fe Qz26ba Qz23e7 Qz23e6 Qz23e9 Qz8b7 Qze68 Qz3 Qz17c Qz1218 Qz150a Qz172e Qz4a Qzde Qz172f Qz8b1 Qz23 Qzd52 Qz473 Qz18 Qz2ac Qz123e Qz18bd Qz60d Qz3dc Qz197f Qze1 Qz31e Qz81 Qz479 Qz55 Qz308e Qz30b5 Qz30ce Qz1b5b Qze3 Qz5 Qz12ab Qz1e Qz8b3.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz3b84 Qz159 Qzd4 Qz4f Qz177f Qz165b Qz1f0a Qz8b7 Qz107e Qz3304 Qz3b80 Qz3218 Qz11c8 Qz1c09 Qz15bc Qzf0d Qz15bf Qze97.
Section Dispatch.
Variables (bo arr pl rows n bs cell msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Definition live_child_cache (start:S) (s:S):=
(runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)) /\
creation_cache s bs pl rows n bo arr tx log buf msg fence first /\process_cache_exit start s bs arr tx msg fence first packet.

Theorem dispatch_cache_writer input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=live_child_cache start in
reached Qz1e.entry_call start prologue p ->active_child p child ->frame_record child ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
cache_prologue_writer Reg p lower (strlit "run_precompile").
Proof.
intros D start Reg Root Ev Fr BsLo ArrLo site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in *.
pose proof Init as((Tables & Registered) & Cold & Cache).
pose proof Cache as(ws & item & _ & _ & _ & _ & _ & _ & (Front & _) & _ & (_ & _ & _ & _ & _ & W & _) & _).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
assert(Le:w2n ws<=w2n bs).
{ destruct Cache as(w & q & _ & _ & _ & _ & _ & _ & _ &
(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _) &
(_ & _ & _ & _ & _ & Name & (_ & Eq) & _ & Room & _) & _).
rewrite W in Name;injection Name as <-.
unfold gas_cell in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(top & End & Span).
assert(SB:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
assert(Range:heap_in_range en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Pure:writes_other_heap precompile_dispatch=true)by(vm_compute;reflexivity).
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(precompile_dispatch,en)Hit Pure _ _ Run (finish_resumes r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

assert(Mem:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Below;exact(world_dispatch_word input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim Above Below Run Flow). }
assert(All:forall key,List.In key storage_globals ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(run_keeps_key _ _ Cl (precompile_dispatch,en) C B _ _ Run). }
destruct(packet_interval start en y hp top bs pl rows n bo arr tx log buf msg fence first packet owns ws
Ptr End Align Span Dom Byte (All (strlit "bs") ltac:(cbn;tauto)) (All (strlit "ts") ltac:(cbn;tauto)) (All (strlit "ws") ltac:(cbn;tauto))
W Mem Tables Cold Cache)as(Group & New).
split;[split;[exact Group|]|exact New].
destruct Cold as(w0 & q0 & _ & _ & _ & _ & Own).
refine(proj2(registered_heap_owned_interval en y bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)
msg fence first hp top (w2n ws) (cache_ownership w0 q0 bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)
(or_introl(message_prefix_region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first))
(path_mapped _ _ _ _ M Hit) (conj Own Registered) Ptr End Align Span Le ltac:(lia) ltac:(lia) _ Dom Byte Mem)).
intros name [<-|[<-|[<-|[<-|[]]]]].
1,2:apply All;cbn;tauto.
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (precompile_dispatch,en) C _ _ _ Run);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (precompile_dispatch,en) C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Dispatch.

End ClearArea.
End Qz3b85.

Module Qz3b86.
Import Qz4f Qz378 Qzf0d.
Import alignment.
Import Qz8c Qz2c8 Qzc06.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.


Import Qz32fe Qz3301 Qze99 Qz81 Qz54 Qz2ac.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3b80 Qz3218 Qz3240 Qz3242 Qzd65 Qz8b7 Qzd66 Qzd62 Qzddd Qz22f1 Qzd52.


Import Qz1c51.
Import Qz2e36 Qz20d6 Qz1c09 Qz1f0a Qz4a Qzd4.

Lemma live_placed_message_write (s t:S) bs hp top world item msg i:
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->i<=168 ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
(forall b len,instance_segments item b len ->segment_apart msg 176 b len) ->
live_cache s world item ->cache_placed s world bs ->
live_cache t world item /\cache_placed t world bs.
Proof.
intros H Top Al Span Before Room Off W D B Keep Gap (h & Ptr & _ & _ & Low & Ready) (lo & hi & Min & Forest).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
pose proof Ready as(_ & (_ & Slot) & _ & Earlier & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
split.
- exists top;refine(conj Top(conj Al(conj(proj2 Span)(conj Low _)))).
refine(cache_regions_frame s t hp top world item Ready (proj1 Span) W D B _).
intros b len a Reg Cell;apply Keep.
+ pose proof(cache_regions_fit s hp world item Low Ready b len Reg);unfold contained_word in Cell;lia.
+ intros E;apply(f_equal w2n)in E;unfold contained_word in Cell.
destruct Reg as[(-> & ->)|Seg];[lia|destruct(Gap b len Seg);lia].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Earlier).
intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia].
Qed.

Theorem packet_cache_message_write (start s t:S) hp top bs pl rows n bo arr tx log buf msg fence first packet i:
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
i<=168 ->i<>152 ->i<>160 ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Span Off AA AK W G D B Keep (world & item & Gaps & Place & Live & Journal & Group)
(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Group as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr;auto);subst h.
destruct(live_placed_message_write s t bs hp top world item msg i H Top Al Span ltac:(lia) ltac:(lia) Off W D B Keep
(fun b len Seg=>proj2(proj2(Gaps b len Seg))) Live Place)as(New & P).
destruct(live_placed_message_write s t bs hp top w q msg i H Top Al Span ltac:(lia) ltac:(lia) Off W D B Keep MsgGap L Placed)as(NewQ & PQ).
split.
- exists world,item;refine(conj Gaps(conj P(conj New(conj Journal _)))).
exact(runtime_message_field_frame s t bs tx msg fence first _ hp top i Off AA AK Group
(or_introl(or_intror(conj eq_refl eq_refl))) H Top Al Span G D B Keep).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(runtime_message_field_frame s t bs tx msg fence first owns hp top i Off AA AK Tables Region H Top Al Span G D B Keep)))))))).
Qed.

End ClearArea.
End Qz3b86.

Module Qz3b87.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.


Import Qz32fe Qz3301 Qze99 Qz81 Qz54 Qz2ac.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3b80 Qz3218 Qz3240 Qz3242 Qzd65 Qz8b7 Qzd66 Qzd62 Qzddd Qz22f1 Qzd52.


Import Qz1c51.
Lemma live_placed_at_open (s t:S) bs hp top world item:
table_heap_frame s t hp top ->w2n bs<=w2n hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
live_cache s world item ->cache_placed s world bs ->
live_cache t world item /\cache_placed t world bs.
Proof.
intros Frame Bound W (h & Ptr & A & Cap & Low & Ready) Place.
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(placed_cache_frame s t hp top hp bs world item Frame (N.le_refl _) W Ready Place Bound)as(New & Placed).
split;[|exact Placed].
destruct Frame as[Before After Align Bounds Bs Ts D B Keep].
exists top;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame s t hp top world item Ready (proj1 Bounds) W D B _).
intros b len a Reg Cell;apply Keep.
pose proof(cache_regions_fit s hp world item Low Ready b len Reg);unfold contained_word in Cell;lia.
Qed.

Theorem packet_cache_open (start s t:S) hp top bs pl rows n bo arr tx log buf msg fence first packet:
table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Frame W (world & item & Gaps & Place & Live & Journal & Group)
(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Group as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(live_placed_at_open s t bs hp top world item Frame ltac:(lia) W Live Place)as(New & P).
destruct(live_placed_at_open s t bs hp top w q Frame ltac:(lia) W L Placed)as(NewQ & PQ).
split.
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal
(owning_heap_frame s t bs tx msg fence first _ hp top Group Frame))))).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(owning_heap_frame s t bs tx msg fence first _ hp top Tables Frame)))))))).
Qed.

End ClearArea.
End Qz3b87.

Module Qz3b88.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Theorem transfer_leaf_cache input ctxt s0 k lower p (s t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start p s ->lower<=clock t ->
((p=commit /\creation_journal_names s log) \/ (p=getter /\wrapper_packet_origin start lower getter s msg packet)) ->
mapped s ->has_word s(strlit "addr")key ->owned_query 20 owns key ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
commit_rows s tx fence ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
Live s ->commit_rows t tx fence /\Live t.
Proof.
intros D Start U P Root Time Kind M Addr (KeyFit & Query) Owned Room (BL & LB & BA & AT & AF) Rows Run
((Tables & Catalog) & (w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
assert(Q:owned_query 20 R key).
{ split;[exact KeyFit|intros a A;destruct(Query a A)as(b & len & O & C);exists b,len;split;[now left|exact C]]. }
pose proof Live0 as(h & H & A & Max & Base & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Size & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a /\exists b len,R b len /\contained_word b len a /\
~(w2n log<=w2n a<w2n log+journal_bytes)).
assert(Sub:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->R b len).
{ intros b len [B|(-> & ->)];[right;left;now left|now left]. }
assert(Cover:forall a,watch a ->exists b len,R b len /\contained_word b len a).
{ intros a (_ & b & len & O & C & _);exists b,len;auto. }
assert(Post:commit_rows t tx fence /\
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first R packet(w2n stop-w2n packet) /\
forall a,watch a ->memory t a=memory s a).
{ destruct Kind as[(-> & J & Cap)|(-> & Origin)].
- exact(registered_regular_commit_cells s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch key ret
M Addr Q Sub Room (fun a Seen=>or_intror(Cover a Seen))
ltac:(intros a (_ & _ & _ & _ & _ & Outside);exact Outside) BL ltac:(lia) ltac:(lia) ltac:(lia) J Cap (conj Full Catalog) Rows Run).
- destruct Work as(Front & _ & _ & nib & Nib & Early).
assert(Order:input_nibble_order start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
subst start.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s key w
D U P Order Front ltac:(lia) ltac:(lia) ltac:(lia) Origin Root (fun a Watch=>proj1 Watch) Sub Cover Addr Q)as Updates.
exact(transfer_read_frame getter w input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s t ret
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Order Front ltac:(lia) Origin Root Run Time Room Cover Sub
(ex_intro _ key(conj Addr Q)) Updates (conj Full Catalog) Rows). }
destruct Post as(Next & (New & Cat) & Keep).
split;[exact Next|].
pose proof New as(top & _ & _ & _ & After & Al & Limit & _).
destruct(returning_marked_heap_floor p s t (w2n h) ret (proj1 M) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity)
(ex_intro _ h(conj H(conj(N.le_refl _)Max))) Run)as(top' & Ptr & Grow & _).
unfold heap_ptr_at in After;rewrite After in Ptr;injection Ptr as <-.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists (n2w 88),(w2n bs+80-88).
split;[right;left;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cache:live_cache t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(cache_regions_frame s t h top w item Ready Grow
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (p,s) (proj1 M) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity) _ _ Run) Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low & _);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(instance_segment_after_header s h item (proj2(proj2(proj2(proj2 Ready)))) b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold contained_word in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(proj1 Gap b len Seg);lia. }
split;[split;[exact(runtime_table_restriction t bs tx msg fence first R owns (fun _ _ O=>or_introl O) New)|exact Cat]|split].
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).
Qed.
End Transfer.

End ClearArea.
End Qz3b88.

Module Qz3b89.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzddd Qz15b0 Qz15be Qzf0d Qz15bc Qz1394 Qz107e Qz18 Qz5 Qz3 Qze63 Qz139d Qz139b Qzd78 Qzde Qz4a Qz2c2 Qz670.
Open Scope N_scope.

Import Qz15bf Qz55.
Import Qz1ec6 Qz54 Qz8b8 Qz479 Qz31e Qz150a Qz81 Qze1 Qze3 Qze89 Qz123e Qz173 Qz2ac Qz159 Qz4f Qz1.
Import panProps.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Example get_returns:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\evm_quiet_fn(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.

Import Qz330a Qz3b87 Qz3b85 Qz3304 Qz3218 Qz3b80 Qz1218 Qz3dc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3b88 Qz1eb8 Qz1ec3 Qz2e2f Qz1e6f Qz1e73 Qz1d2a Qz5d5 Qz673 Qz1f0a Qz165b Qz8b7 Qz1e.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Strong s:=(commit_rows s tx fence /\Live s).
Definition move_seed (s:S):=
commit_rows s tx fence /\
exists sender recipient,has_word s(strlit "sender")sender /\has_word s(strlit "recipient")recipient /\
owned_query 20 owns sender /\owned_query 20 owns recipient.

Theorem transfer_seed_return input ctxt s0 k (en t:S) lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start move en ->wrapper_packet_origin start lower move en msg packet ->
(forall s,reached move en commit s ->creation_journal_names s log) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Live en ->move_seed en ->Live t.
Proof.
intros D Start U P Root Origin Journal Geo M Owned Room Run Cut Init (Rows & sender & recipient & Sender & Recipient & QS & QR).
set(R:=fun x:S=>exists y,mapped y /\Strong y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros x(y & My & (_ & (Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->Strong v).
{ intros u v h top Mu (Initial & Ru & Cold & Cache) Frame W Names Ix.
split.
{ destruct Cold as(world & item & _ & _ & _ & _ & Tables).
exact(commit_rows_heap_frame u v bs tx msg fence first _ h top Tables (or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _)) Frame Initial). }
split;[exact(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
exact(packet_cache_open start u v h top bs pl rows n bo arr tx log buf msg fence first packet Frame W Cold Cache). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D0 & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;pose proof(Extract u Ru)as State.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct Kind as[->| ->].
- destruct(transfer_getter_address en u sender recipient (proj1 M) At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
assert(Route:(b=commit /\creation_journal_names u log) \/ (b=getter /\wrapper_packet_origin start lower getter u msg packet)).
{ destruct Kind as[->| ->];[right|left;exact(conj eq_refl (Journal _ At))].
destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
split;[reflexivity|exists o,ls,ret0].
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower b u v key value D Start U P (reached_trans _ _ _ _ _ _ Root At) ltac:(lia)
Route (path_mapped _ _ _ _ M At) Addr Operand Owned Room Geo (proj1 State) Ex (proj2 State))as End.
apply(Intro v (mapped_preserved _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact End. }
apply(fun Rt=>proj2(Extract t Rt));refine(transfer_workspace en t R ret M (Intro en M (conj Rows Init)) Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame W A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y _ args body ls rt r C(proj2 get_returns)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C(proj1 get_returns)L)as ->.
exact(Act getter _ y value (or_introl eq_refl)(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x (set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.


Definition move_seeds (p:S) lower:=
forall site x args ls rt v y,
reached prologue p site x ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call x(strlit "move_ether")args move ls rt ->
reached prologue p move (set_locals ls(dec_clock x)) ->
evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->
Live(set_locals ls(dec_clock x)) ->move_seed (set_locals ls(dec_clock x)).

Lemma move_writer_from_seeds input ctxt s0 k (p:S) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet ->
(forall s,reached prologue p commit s ->creation_journal_names s log) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
move_seeds p lower ->cache_prologue_writer Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(B:b=move)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(quiet_call_finishes_as_return x y (strlit "move_ether") args move ls rt r C ltac:(vm_compute;reflexivity) Enter Run Flow)as(value & ->).
assert(O:wrapper_packet_origin start lower move (set_locals ls(dec_clock x)) msg packet).
{ destruct Origin as(o & ls0 & ret0 & V & E & Ex0 & C0 & N & Hp & Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(transfer_seed_return input ctxt s0 k _ _ lower value D Start U P (reached_trans _ _ _ _ _ _ Root Visit) O
(fun s Path=>Journal s (reached_trans _ _ _ _ _ _ Visit Path)) Geo (path_mapped _ _ _ _ Mp Visit) Owned Room Run Time Init
(Sites site x args ls rt value y At Here Enter Visit Run Time Init)).
Qed.
End Transfer.

End ClearArea.
End Qz3b89.

Module Qz3b8a.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd65 Qz22e9 Qz8b7 Qzd4 Qz3 Qz60f Qz1e6f Qz1c6d Qz1952 Qz2e20 Qz150a Qzd62 Qz172e Qz44f Qz4a Qzde Qz2e31 Qz2e33 Qz172f Qz8c Qze50 Qz8b1 Qz23 Qzd52 Qz3de Qz473 Qz18 Qze89 Qz6b4 Qz2ac Qz5d5 Qz3d2 Qz673 Qzd5d Qz123e Qz3dc Qz12a1 Qze1 Qz31e Qz81 Qz2e2e Qz54 Qz2348 Qz3308 Qz3309 Qz1e68 Qz15bf Qz15c3 Qz18ba Qz1d2a Qz2e2f Qz2e30 Qz1b5b Qze3 Qz5 Qz670 Qz1e Qz159 Qzddd Qz1732 Qz173 Qz18b9 Qz1631 Qz22e7.
Open Scope N_scope.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import Qz3b85 Qz3b89 Qz3218 Qz165b Qz1e73 Qz1f0a Qzd65 Qzf0d Qz54.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Definition transfer_fields (s:S) msg tx fence frame owns:=
commit_rows s tx fence /\gas_cell s frame 112=Word msg /\
(exists src,gas_cell s msg 16=Word src /\owned_query 20 owns src) /\
(exists dst,gas_cell s msg 32=Word dst /\owned_query 20 owns dst).

Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma transfer_fields_move (p:S) child lower:
mapped p ->active_child p child ->frame_record child ->Live p ->
transfer_fields p msg tx fence child owns ->
move_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p lower.
Proof.
intros Mp Ap Fr (RegP & (world & item & _ & _ & _ & _ & Tables) & _) (Rows & LinkP & (src & From & QS) & dst & Dst & QD)
site x args ls rt v y Caller Here Enter At Run Time Init.
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(scalar_frame_access p child 112 Mp Fr ltac:(lia) eq_refl)).
destruct(returning_transfer_fields p x site args move ls rt child msg src dst Mp Caller Here Ap Dp LinkP From Dst Enter)
as(_ & Sender & Recipient).
set(en:=set_locals ls(dec_clock x)).
split;[|exists src,dst;auto].
pose proof(proj1 RegP)as(h & old & fresh & warm & Ptr & Al & Max & _).
pose proof(prologue_move_memory p x site args (proj1 Mp) Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|
exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
exact(commit_rows_heap_frame p en bs tx msg fence first _ h h Tables
(or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _)) F Rows).
Qed.

Lemma transfer_fields_launch (post launch p:S) hp child:
Live post ->table_heap_frame post launch hp hp ->state_frame p=state_frame launch ->
gas_cell p child 112=gas_cell post child 112 ->
transfer_fields post msg tx fence child owns ->transfer_fields p msg tx fence child owns.
Proof.
intros (_ & (world & item & _ & _ & _ & _ & Tables) & _) HF Eq Link
(Rows & Msg & (src & From & QS) & dst & Dst & QD).
pose proof Tables as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & MF & FH & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ HF))as E;injection E as ->.
split.
- change(commit_rows(state_frame p)tx fence);rewrite Eq.
exact(commit_rows_heap_frame post launch bs tx msg fence first _ hp hp Tables
(or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _)) HF Rows).
- split;[exact(eq_trans Link Msg)|].
assert(Keep:forall off,off<=32 ->gas_cell p msg off=gas_cell post msg off).
{ intros off Bound;rewrite(f_equal(fun z=>gas_cell z msg off)Eq:gas_cell p msg off=gas_cell launch msg off).
unfold gas_cell;apply(table_older_words _ _ _ _ HF);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exists src;rewrite Keep by lia|exists dst;rewrite Keep by lia];auto.
Qed.
End Transfer.

End ClearArea.
End Qz3b8a.

Module Qz3b8b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzaaf Qzd4 Qz3 Qz17c Qz4e8 Qze11 Qz1 Qz618 Qzdc0 Qz150a Qzd62 Qz3e4 Qz4a Qzde Qze50 Qz15bc Qz8b1 Qz170b Qz473 Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz1d2b Qz1d30 Qz2ac Qz3d2 Qze01 Qze45 Qzd78 Qz31e Qz81 Qz8b8 Qz479 Qz55 Qz170e Qz16af Qz1d2a Qz3b4 Qze3 Qzf0d Qz5 Qz1e Qz899 Qz159 Qz1c7 Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2d07 Qz3b86 Qz330f Qz3b8a Qz3218 Qz3b80 Qz3b85 Qz4f.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).

Definition depth_data (s:S):=
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\
index_message_separation s msg) /\
(creation_cache s bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start s bs arr tx msg fence first packet) /\
transfer_fields s msg tx fence ev addresses.

Lemma depth_data_live (s:S):depth_data s ->
live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start s /\
transfer_fields s msg tx fence ev addresses.
Proof.
intros(((Gr & hp & parts & records & zones & old & fresh & index & H & Dir & B & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX) & _) & Cache & Fields).
split;[split;[split;[exact Gr|]|exact Cache]|exact Fields].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.

Lemma depth_data_frame (s t:S):
frame_record ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_data s ->depth_data t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep ((Gr & Ix) & (Cold & Cache) & Fields).
pose proof(proj1 Gr)as(hp & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & Msg & End & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)
by(intros;apply Keep;[assumption|lia]).
split.
- exact(registered_scan_handler_field s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Ms Gr Ix Region Ptr Top Al (conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)Gl) Dom Byte W).
- split.
+ refine(packet_cache_message_write start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al (conj(N.le_refl _)Max) ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom Byte W Cold Cache);intros;now rewrite Gl.
+ refine(transfer_fields_message_write s t bs tx msg fence first addresses hp hp 48 ev owns (proj1 Gr) Region
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) Dom Byte _ W _ Fields);[now rewrite Gl|].
destruct Rec as(_ & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
unfold gas_cell;apply Keep;[intros E;apply(f_equal w2n)in E;repeat rewrite frame_slot_offset in E by lia;lia|
rewrite frame_slot_offset by lia;lia].
Qed.

Theorem depth_data_calls (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
depth_data en ->owns fence(w2n first-w2n fence) ->
evaluate(depth_prepare,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare en site x ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->depth_data call ->depth_data y) ->
depth_data z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:preserves_phrase depth_prepare en depth_data depth_prepare).
{ refine(depth_prepare_from_two_calls_hi en ev msg depth_data M A R C (proj1(proj2(proj2(proj2 Seed))))
(fun s t=>depth_data_frame s t R Own) _).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(entry_reached depth_prepare en site x f args body ls rt At Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia) _).
exact(depth_data_frame x (set_locals ls(dec_clock x)) R Own (path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl (fun _ _ _=>eq_refl) Dx). }
apply(Plan en r z (reached_root _ _) Seed Exec);destruct r;exact Flow || contradiction.
Qed.
End Depth.

End ClearArea.
End Qz3b8b.

Module Qz3b8c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz473 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz81 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qz4f Qz159 Qzc09 Qzc0c Qz4a Qz1 Qz17a Qz2ac Qz23 Qz5 Qz3 Qzab4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzaa2 Qz1d35 Qz4f5 Qz55 Qz54 Qz1c6c Qz31e Qz8b8 Qz2b5 Qz17c ProtectedGlobal Qz1d45 Qz709 Qz31b Qz123e Qz16f7 Qz173.
Import Qz8d7 Qz477 Qz873 Qz1d2f.

Import Qz1d47 Qz1d46 Qz3b8b Qz2d13 Qz330f Qz3b86 Qz1e Qzde Qzd4 Qz4a Qze50 Qz150a Qze3.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_data_sites (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->Qz81.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem account_data_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
calls_here site f args ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz1e.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->account_data_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial (Witness & Calls).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t
Rec Region Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold dispatch_data_writer in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(checked_callee_tree x z f args body ls rt r P lower account_atom account_leaf 5 M _ _ _ Non
(account_writer_checked f W NC NB) Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply account_witness_site_exact in A;subst a;exact(Witness u o t At Run Out Time Prior).
+ destruct(dispatch_set_site_exact a A)as[tab ->].
destruct(dispatch_set_exit tab u t o (proj1(path_mapped _ _ _ _ (M:mapped call) At)) Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
refine(Same fin (set_locals(locals u)fin) (mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl _).
exact(Calls (dispatch_set_call tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl))) ltac:(discriminate) At (conj eq_refl eq_refl) En SetRun I Time
(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t (or_introl Good) Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root (entry_reached body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as((Gr & Ix) & (Cold & Cache) & Fields).
destruct(quiet_call_finishes_as_return u t (strlit "acct_empty") xs p loc sh o (proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(empty_account_floor (w2n h)sub t _ Mu (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run I)as(top & Top & Grow).
destruct(empty_account_alignment sub t _ Mu (ex_intro _ h(conj Ptr Al)) Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(full_globals_sound name _ (preserves_key_sound name 5) (function_body guestFn_acct_empty) (Check name K) sub t _ (proj1 Mu) Run). }
split.
+ exact(registered_scan_handler_field sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_ws sub t _ (proj1 Mu) Run).
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub t bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(empty_account_high input ctxt s0 k sub t (ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.

End ClearArea.
End Qz3b8c.

Module Qz3b8d.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qzde Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).
Theorem mark_data (s t:S) side row dst key value ret:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
List.In row(mark_schedule side) ->
(match side with Some false=>record_offset row<>32 /\row<>modified_account_spec|_=>True end) ->
gas_cell s (mark_holder side bs tx msg)(record_offset row)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->Scan s R ->Scan t R) ->
P s ->P t.
Proof.
intros M Rec Sub Member Diff MarkSlot T K V Run Post (((Tables & Cat) & Ix) &
((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)) &
((Storage & bound & Hb & Acct) & Link & Src & Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & Bind & _ & Gr & _).

destruct(Post R (fun _ _ O=>or_introl O)(conj(conj Full Cat) Ix))as((New & Catalog) & Sep).
destruct(mark_keeps_regions s t bs tx msg fence first R side row dst key value ret Full Member MarkSlot M T K V Run)as(Keep & High).
split;[split;[exact(conj(runtime_table_restriction t bs tx msg fence first R owns (fun _ _ O=>or_introl O) New) Catalog)|exact Sep]|].
split.
- destruct Live0 as(h0 & H & Al & Cap & From & Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Span & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.

pose proof New as(top & _ & _ & _ & After & Aligned & Limit & _).
destruct(returning_marked_heap_floor (function_body guestFn_htab_set) s t (w2n h) ret (proj1 M)
eq_refl eq_refl eq_refl (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(top' & Pt & Grow & _).
unfold heap_ptr_at in After;rewrite After in Pt;injection Pt as <-.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Span).
intros a Low HighA;apply(Keep (n2w 88)(w2n bs+80-88));[right;left;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in From;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cache:live_cache t w item).
{ exists top;refine(conj After(conj Aligned(conj Limit(conj From _)))).
refine(cache_regions_frame s t h top w item Ready Grow
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_htab_set,s) (proj1 M) eq_refl _ _ Run) Dom Byte _).
intros b len a Reg C;apply(Keep b len);[right;left;now right|exact C]. }
split.
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).

- assert(Tx:forall j,j+8<=72 ->gas_cell t tx j=gas_cell s tx j).
{ intros j J;unfold gas_cell;apply(Keep tx 72);[left;apply Sub;left;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
assert(Msg:forall j,j+8<=176 ->gas_cell t msg j=gas_cell s msg j).
{ intros j J;unfold gas_cell;apply(Keep fence (w2n first-w2n fence));[left;apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split.
+ split.
* exact(mark_keeps_storage s t bs tx msg fence first R side row dst key value ret Full Member
ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto) MarkSlot M T K V Run Storage (Tx 32 ltac:(lia))).
* pose proof New as(top & _ & _ & _ & After & _);exists top;split;[exact After|].
apply(account_row_at_heap t bs tx msg fence first R bound top New After).
exact(mark_keeps_account_at s t bs tx msg fence first R bound side row dst key value ret Full Member
ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto) MarkSlot M T K V Run Acct (Tx 16 ltac:(lia))).
+ split.
* unfold gas_cell;rewrite High;[exact Link|].
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* rewrite (Msg 16 ltac:(lia)),(Msg 32 ltac:(lia));auto.
Qed.
End Storage.

End ClearArea.
End Qz3b8d.

Module Qz3b8e.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qzde Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import extra.
Import Qz874 Qz6a5 Qzc08 Qz1e0e Qz1e12 Qz873 Qz1d2f Qz662 Qzd5e Qz8c5 Qz6aa Qz6a8 Qzd60 Qz184 Qz8c2 Qz8c Qz6ac Qz17c.
Import Qz1e13 Qz1e0f Qz3b8d.
Import Qz3314 Qze97 Qz3315 Qze2a Qz1e09.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).




Theorem warm_body_data (call z:S) dst actual v:
(forall b len,base b len ->owns b len) ->frame_record ev ->mapped call ->
has_word call(strlit "t")dst ->has_word call(strlit "key")actual ->has_word call(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,call)=(Some(panSem.Return v),z) ->P call ->
ordinary_warm_target call msg dst ->owned_query 20 owns actual ->P z.
Proof.
intros Sub Rec M D K V Eval Seed (Bind & Free) (Fit & Query).
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z None (Build_record_table 152 20 24 4) dst actual (n2w 1) v M Rec Sub ltac:(left;reflexivity) I Bind D K V Eval _ Seed).
intros R Inc ((Old & Cat) & Sep).
assert(Strong:forall hp row,heap_ptr_at call hp ->reusable_instance_ready call hp row ->table_address row=dst ->instance_ready call hp row).
{ intros hp row Ptr Ready Name;apply(instance_ready_without_free_nodes call hp row Ready);now rewrite Name. }
assert(Q:owned_query 20 R actual).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b & len & O & C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(registered_warm_insertion call z bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first dst actual (n2w 1)v R
(conj Old Cat) Sep
ltac:(apply Inc,Sub;left;left;left;left;auto) ltac:(apply Inc,Sub;left;left;right;auto)
ltac:(apply Inc,Sub;left;right;auto) Bind Strong Q M D K V Eval)as(((New & Catalog) & Ix) & _).
exact(conj(conj New Catalog) Ix).
Qed.
End Storage.

End ClearArea.
End Qz3b8e.

Module Qz3b8f.
Import Qz1e1b Qz1e1a.
Import Qz1d2e Qz1864 Qzd62 Qz1659 Qz9d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf31 Qze50 Qz4a Qz8b1 Qz54 Qze3 Qz4f Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz55 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qz81 Qz31e Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d2b Qz170e Qz16af Qz170b Qzf0d Qz1d2a Qz140e Qz670 Qz621 Qz870 Qz620 Qz1d2c Qz150a Qz123e Qz16f7 Qz19d2 Qz107e Qz36e Qz2b5 Qz159 Qzc09 Qzc0c Qzaa4 Qzaa5.
Import Qzaa3 Qz1d2d.
Import Qz4f5 Qz2025 Qz3 Qz201c Qzcf7 Qzaa2 Qz17b Qz8b1 Qz477 Qz18 Qz1c6c Qz2ac Qz81 Qz55 Qz60c Qz5 Qz86 Qz173.

Import extra.
Local Opaque evaluate guest_table.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qz86.global_env F (arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd (arithmetic_reader_sound 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check (arithmetic_reader 12) b=true).
{ unfold fee_entry in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "charge_state_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.


Import Qz3b8b Qz330f Qz3b86 Qz1d34 Qz3218 Qz3b80 Qz8b8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation Live R:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Definition dispatch_phase (en:S) (R:word 64->N->Prop) site f x :=
(R=owns /\dispatch_outer_site site f=true) \/
(exists key top mid,R=add_interval owns key top /\dispatch_buffer_site site f=true /\
reached dispatch_body en dispatch_copy_rest mid /\reached dispatch_copy_rest mid site x /\
has_word mid(strlit "daddr")key /\aligned 3 key /\w2n key+24<=w2n top /\copied_warm_header mid ev msg).
Theorem phased_dispatch_calls (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(dispatch_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall gate,reached dispatch_body en dispatch_alloc gate ->P gate ->dispatch_warm_header gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase en R site f x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->calls_here site f args ->
reached dispatch_body en site x ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2 Initial))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses s t
Rec Reg Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k (strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
gas_cell t ev 112=gas_cell s ev 112 ->Live R t).
{ intros R Reg s t Ms ((Gr & Ix) & (Cold & Cache) & Fields) hp top i Hi AA AK A B Ptr Top Al Span Keys Dom Byte Keep L.
split.
- exact(registered_scan_message_field s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i
Hi AA AK Ms Gr Ix Reg Ptr Top Al Span (fun k I=>Keys k(or_intror I)) Dom Byte Keep).
- split.
+ refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i
Ptr Top Al Span Hi AA AK (Keys _ (or_introl eq_refl)) _ Dom Byte Keep Cold Cache).
intros k [-> | ->];apply Keys;cbn;tauto.
+ refine(transfer_fields_message_write s t bs tx msg fence first addresses hp top i ev R (proj1 Gr) Reg
Ptr Top (proj1 Span) Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall (R:word 64->N->Prop) initial root extra mark,
R fence(w2n first-w2n fence) ->
reached dispatch_body en root initial ->
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase en R site f x) ->
(forall q,extra q=true ->preserves_phrase root initial (Live R) q) ->
site_invariant_check (fun q=>extra q ||dispatch_scan_leaf q)(fun q f=>outside_copy f &&mark q f)root=true ->
preserves_phrase root initial (Live R) root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(mapped_site_invariant_check root initial (Live R) _ _ root (path_mapped _ _ _ _ M Origin) Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply orb_true_iff in Test as[Pure|Store].
+ exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound q Pure s t o (proj1 Ms)Run) Dom Byte Prior).
+ pose proof(proj1(proj1(proj1 Prior)))as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(SiteEv:active_child s ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
* destruct q;try discriminate Msg;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_message_offset _ _ Msg)as(i & Inside & ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(dispatch_message_store_argument en s ev msg _ (proj1 M) Active Slot Link At Msg)as Named.
destruct(Qz1d2c.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body FEMPTY dispatch_message_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Msg v V)as[w ->].
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al (conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a _;exact(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))a).
-- unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1 Prior)))as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Room & Top & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as <-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite frame_slot_offset in E by lia;lia.
* destruct q;try discriminate Frame;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_frame_offset _ _ Frame)as(i & Inside & ->).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr _ Al (conj(N.le_refl _)Max)
(fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(store_above s t _ _ (ev+n2w i)%w scratchStart Ms (gas_address_eval s _ ev i SiteEv)
ltac:(rewrite frame_slot_offset by(destruct Cells;lia);pose proof(proj1 Rec);lia) Run a ltac:(lia)).
-- destruct(Qz1d2c.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Frame v V)as(w & ->).
unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (gas_address_eval s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite frame_slot_offset in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Prior)))as(hp & os & fs & warm & Ptr & Al & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cur:active_child x ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs & Args & Lookup & Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx (arithmetic_reader_sound 8 f Reader vs body ls rt Lookup (set_locals ls(dec_clock x)) y o (proj1 Mx) Run) Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(quiet_call_finishes_as_return x y _ args body ls rt o (proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(alloc_call_frame x y args body ls rt ret (proj1 Mx) Enter Run)as(h & nb & Hp & _ & _ & Mem & D & B & _ & G & Top & Fit & End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as <-.
refine(Move x y Mx Prior h (heap_next h nb) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hp Top (aligned_heap_next h nb)
ltac:(pose proof(Fit Max);lia) _ D B (fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m (ev+n2w 112)%w)Mem)).
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(dispatch_writer_classes f Mut)as[Fee|Data].
+ pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look (set_locals ls(dec_clock x)) y o (proj1 Mx) Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:heap_ptr_at y hp)by(unfold heap_ptr_at;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top Al(conj(N.le_refl _)Max)
(fun k _=>f_equal(fun g=>FLOOKUP g k)Eq) Dom Byte _ _).
* intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(run_memory_cell body(set_locals ls(dec_clock x))a (proj1 Mx)
(below_frame_fee_footprint x _ _ _ _ _ ev a (proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
* exact(run_memory_cell body(set_locals ls(dec_clock x))(ev+n2w 112)%w (proj1 Mx)
(separated_fee_writes x _ _ _ _ _ ev _ (proj1 Mx)Cur (message_outside_fee_words ev Rec) Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
+ pose proof(entry_reached dispatch_body en site x f args body ls rt At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y (Phase site f x Visit0 Mark) Data NoCopy Here At Enter Run Good ltac:(lia) Cur
(Same x (set_locals ls(dec_clock x)) Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:preserves_phrase dispatch_body en P dispatch_alloc).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1 Prior)))as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & FloorH & _).
destruct(dispatch_allocated_copy s t h o Ms Ptr Max Run Good)
as(mid & last & Visit & Named & Tail & End & Top & Fit & G & Dom & Byte & Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h (heap_next h(n2w 24)) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top (aligned_heap_next _ _) ltac:(lia) _ Dom Byte (fun a Bound _=>Words a (or_introl Bound)) _).
2:{ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(mapped_preserved _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml (f_equal (@memory_globals _) End) (f_equal (@memaddrs _ _) End) (f_equal (@be _ _) End)).
set(top:=heap_next h(n2w 24))in *.
set(R:=add_interval owns h top).
assert(Expanded:runtime_tables_owning mid bs tx msg fence first R).
{ refine(reserved_tables_across_fresh_region s mid bs tx msg fence first h top owns _ _ (proj1(proj1(proj1 Prior))) Ptr Top (aligned_heap_next _ _) ltac:(lia)
(G (strlit "bs") ltac:(discriminate)) (G (strlit "ts") ltac:(discriminate)) Dom Byte (fun a Bound=>Words a(or_introl Bound))).
intros b len [Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as(((_ & Cat) & Sep) & Rest);exact(conj(conj(conj Expanded Cat) Sep)Rest). }
assert(Copied:copied_warm_header mid ev msg).
{ exact(allocated_warm_header s mid ev msg bs tx fence first h owns (proj1(proj1(proj1 Prior)))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached dispatch_copy_rest mid site x ->dispatch_buffer_site site f=true ->dispatch_phase en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid dispatch_copy_rest (fun _=>false) dispatch_buffer_site (or_introl Region) To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans) mid o last (reached_root _ _) Stage Tail Good)
as(((Rt & Cat) & Sep) & Rest).
exact(conj(conj(conj(runtime_table_restriction last bs tx msg fence first R owns (fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest). }
assert(Plan:preserves_phrase dispatch_body en P dispatch_body).
{ refine(Check owns en dispatch_body copy_leaf dispatch_outer_site Region (reached_root _ _) _ _ (proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z (reached_root _ _) Initial Exec);destruct r;exact Flow || contradiction.
Qed.
End Dispatch.

End ClearArea.
End Qz3b8f.

Module Qz3b90.
Import Qz1e1a Qz870 Qz3e4.
Import Qz8b1 Qz3d2 Qzaa2 Qz1e10 Qz1e1d Qz1e24 Qz1d30 Qz1d31 Qz1d34 Qz3b8f Qz1d33 Qz621 Qzaa3 Qz1e09 Qze2a Qz1e19.
Import Qz3b8e.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qzde Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import extra.
Import Qz874 Qz6a5 Qzc08 Qz1e0e Qz1e12 Qz873 Qz1d2f Qz662 Qzd5e Qz8c5 Qz6aa Qz6a8 Qzd60 Qz184 Qz8c2 Qz8c Qz6ac Qz17c.
Import Qz1e13 Qz1e0f Qz3b8d.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).



Theorem code_mark_data x z body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
mapped start ->reached Qz1e.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
Qz81.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->P call ->P z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments transaction_code) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & _).
destruct(account_setter_entry x transaction_code body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z (Some false) (Build_record_table 40 52 56 8) dst actual (n2w 1) v Mx Rec Sub
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(split;discriminate) Slot Dst Key Val Eval _ Seed).
intros R Inc Scan.
exact(proj1(owned_dispatch_code_set start x z _ ls rt _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
(fun b len Own=>Inc b len (Sub b len Own)) M At KeyAt En Eval Flow Scan)).
Qed.

Theorem address_mark_data x z field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->mapped x ->
(field=Qz873.transaction_reads \/field=block_reads) ->
(exists key,has_word x(strlit "addr")key /\owned_query 20 owns key) ->
Qz81.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->P call ->P z.
Proof.
intros Sub Rec M Cases (key & Name & Fit & Query) En call Eval Flow Seed.
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg in
scan call ->scan z).
{ intros R Inc scan ((Old & Cat) & Sep).
assert(Q:owned_query 20 R key).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b & len & O & C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(owned_dispatch_address_set x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
(fun b len Own=>Inc b len(Sub b len Own)) M Cases (ex_intro _ key(conj Name Q)) En Eval Flow
(conj(conj Old Cat)Sep))as(((New & Catalog) & Ix) & _).
exact(conj(conj New Catalog) Ix). }
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & First & End & Bs & Ts & _).
destruct(account_setter_entry x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z (Some false) (Build_record_table 8 20 24 32) dst actual (n2w 1) v M Rec Sub
ltac:(left;reflexivity) ltac:(split;discriminate) Slot D K V Eval Post Seed).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z (Some true) account_index_table dst actual (n2w 1) v M Rec Sub
ltac:(apply in_or_app;right;now left) I Slot D K V Eval Post Seed).
Qed.

Theorem read_phase_query (en u a:S) q f args p ls rt tab:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=Word msg ->
ordinary_recipient_cells en msg bs ->dispatch_phase msg addresses ev en owns q f u ->
(forall b len,base b len ->owns b len) ->
dispatch_data_writer f=true ->f<>strlit "compute_jumpdests" ->calls_here q f args ->
reached dispatch_body en q u ->Qz81.entry_call u f args p ls rt ->
reached p(set_locals ls(dec_clock u))(dispatch_set_call tab)a ->
(tab=Qz873.transaction_reads \/tab=block_reads) ->
exists key,has_word a(strlit "addr")key /\owned_query 20 owns key.
Proof.
intros M A Rec Link Cells [(_ & Outer)|(key & top & mid & Ext & Mark & Path & At & Word & Al & Size & _)] Sub Writer Other Here V Enter Inside Read.
- assert(Dom:memaddrs en(ev+n2w 112)%w)by(apply(scalar_frame_access en ev _ M Rec);[lia|reflexivity]).
pose proof(ordinary_creation_read_excluded en u ev msg bs q f args (proj1 M) A Dom Link Cells V Here)as Cold.
change(plain_dispatch_read q=false)in Cold;unfold dispatch_outer_site in Outer;rewrite Writer,Cold in Outer.
destruct(bool_decide(f=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
assert(Primary:recipient_call_mark q=true)by(destruct(recipient_call_mark q);auto;discriminate).
destruct(primary_dispatch_read_key en u a ev msg bs q f args p ls rt tab (proj1 M) A Dom Link Cells V Here Primary Enter Inside Read)
as(key & Named & Lo & Hi).
exists key;split;[exact Named|refine(low_address_query bs key owns _ Lo Hi)].
apply Sub;left;apply message_prefix_region.
- rewrite Ext;exists key;exact(copied_account_set_query mid u a q f args p ls rt key top addresses tab
(proj1(path_mapped _ _ _ _ M Path)) Al Size Word At Writer Mark Here Enter Inside Read).
Qed.

Theorem warm_phase_data (en u z:S) q args p ls rt o lower:
mapped en ->frame_record ev ->dispatch_phase msg addresses ev en owns q (strlit "warm_address") u ->
(forall b len,base b len ->owns b len) ->
dispatch_data_writer (strlit "warm_address")=true ->calls_here q (strlit "warm_address") args ->
reached dispatch_body en q u ->Qz81.entry_call u(strlit "warm_address")args p ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->finish_or_error o ->
lower<=clock z ->active_child call ev ->P call ->
active_child en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_ & Outer)|(key & top & mid & Eq & Mark & Path & At & Name & Al & Size & Copied)].
{ exfalso;exact(outer_dispatch_cold q _ args W Outer Here eq_refl). }
unfold dispatch_buffer_site in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(delegated_read_shape q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(copied_warm_shape q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(copied_warm_preserves mid u z q key ev p ls rt o lower P (fun _=>False)
(proj1(path_mapped _ _ _ _ M Path)) Name At Warm Enter Ac Run Flow Time Seed _ (path_mapped _ _ _ _ M V) _)).
- intros s t Ms Same.
exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms
(f_equal (@globals _ _) Same) (f_equal (@memaddrs _ _)Same) (f_equal (@be _ _)Same)
(fun a _ _=>f_equal (fun m=>m a)(f_equal (@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec (path_mapped p call _ _ (path_mapped _ _ _ _ M V) Hit) T K Val Exec Old _ _).
+ assert(EvMid:active_child mid ev).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev Path));exact Active. }
exact(copied_warm_target_before_set mid u s q ev msg dst (proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot).
+ rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(allocated_message_query key top addresses Al Size)].
Qed.
End Storage.

End ClearArea.
End Qz3b90.

Module Qz3b91.
Import Qz3b4 Qz55 Qz6b4 Qz60f.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Qz5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2e0c Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1e6e Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qzd5d Qz1e60 Qz1e64 Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz1d35 Qz1c6c Qz60c Qz479.
Import Qz1e63 Qz1e68 Qz1e5e Qzc08 Qzc06.
Local Opaque evaluate guest_table guestAst.

Import Qz2e0e Qz1e68 Qz1e73 Qz2e0f.

Import Qz3b8b Qz3b8a Qz3b84 Qz1c54 Qz16af Qz17ef Qzdf7 Qz621 Qz1d48 Qzd08 Qz8af Qz36d Qzde Qz4f Qz2e2f Qz1e63 Qz4a Qz1631.
Section Witness.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Theorem witness_data input ctxt s0 k lower after depth en (s t:S) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->opened_child_layout after ev ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
reached depth_prepare depth dispatch_body en ->reached dispatch_body en after_block_read s ->
(forall b len,base b len ->owns b len) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(after_block_read,s)=(r,t) ->launch_flow r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root (Rec & _ & rec0 & Cur & Ahead) At Same Entry Visit Sub BA AF AB BT Run Flow Cut
((Gr & Ix) & (Cold & Cache) & (Q & Link & Src & Dst)).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=guest_table)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(path_code _ _ C _ _ Hit)as Code.
destruct(witness_flow_return s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & _).
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & Early).
assert(Order:input_nibble_order (set_clock k s0) w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read s w D Origin
(reached_trans _ _ _ _ _ _ At Rel) Order)as(nib & Bound & Gap).
pose proof Live0 as(h0 & H & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
pose proof(account_witness_registered_owned input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns
Prefix D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Top & Al & Lim & _ & _ & _ & _ & _ & BsT & TsT & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(witness_word_kept s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
- split;[exact Grt|].
refine(account_witness_index_separation input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v
D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa _ ltac:(lia) BT Ix Run Cut).
exact(conj(runtime_table_restriction s bs tx msg fence first owns _ Sub (proj1 Gr))(proj2 Gr)).
- split.
+ destruct(returning_marked_heap_floor after_block_read s t (w2n h) v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Top;rewrite Top in Hn;injection Hn as <-.
exact(proj2(packet_interval (set_clock k s0) s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w
Ptr Top Al Grow Dom Byte (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (after_block_read,s) Code eq_refl _ _ Run)
Name Keep (proj1 Gr) Cold Cache)).
+ split.
* destruct(regular_rows_older s t bs tx msg fence first owns h (proj1 Gr) Prefix Ptr Q Dom Byte (eq_trans TsT(eq_sym Ts))
(fun a Low High=>Keep a ltac:(lia) High))as(Storage & Rows).
exact(conj Storage(ex_intro _ top(conj Top(account_row_at_heap t bs tx msg fence first owns h top (proj1 Grt) Top Rows)))).
* destruct(reached_depth_record_order _ depth C To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(depth_witness_order depth s _ (path_code _ _ C _ _ To)Order0 Rel)as(fp & sp & Fp & Sp & Range).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite frame_slot_offset by lia;reflexivity).
split.
-- exact(eq_trans(witness_high_cell input ctxt s0 k en s t v nib (ev+n2w 112)%w h sp lower D Dispatch Visit
ltac:(lia) Ptr Max Sp ltac:(lia) U Pa Cut Bound ltac:(lia) Run) Link).
-- assert(Eq:forall i,i<=168 ->gas_cell t msg i=gas_cell s msg i).
{ intros;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.

End ClearArea.
End Qz3b91.

Module Qz3b92.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz8c5 Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qzde Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Theorem storage_data (s t:S):
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros M Rec Sub Early Tx G D B W (((Tables & Cat) & Ix) &
((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)) &
((Storage & bound & Hb & Acct) & Link & Src & Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & Bind & _ & Gr & _).
set(key:=block_key_address bs)in *;assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
assert(O:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Ord:storage_key_order bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
assert(Frame:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R).
{ exact(registered_scan_scratch_frame s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R key 52 M (conj Full Cat)
(or_intror(conj eq_refl(conj eq_refl Size))) Low ltac:(lia) (or_introl O) G D B W). }
destruct Frame as(New & NewCat).
split.
- split.
+ exact(conj(runtime_table_restriction t bs tx msg fence first R owns (fun _ _ O=>or_introl O) New) NewCat).
+ refine(storage_key_index_separation s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix
Ord Size G D B W).
exact(conj(runtime_table_restriction s bs tx msg fence first owns _ Sub Tables) Cat).
- split.
+ destruct Live0 as(h0 & H & Al & Cap & From & Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Span & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Span);intros;apply W;left;lia. }
assert(Cache:live_cache t w item).
{ exists h;split;[unfold heap_ptr_at;now rewrite G|].
refine(conj Al(conj Cap(conj From _))).
refine(cache_regions_frame s t h h w item Ready (N.le_refl _) ltac:(now rewrite G) D B _).
intros b len a Reg C;apply W;unfold contained_word in C.
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(proj1 Gap b len Seg);[left|right];lia]. }
split.
* exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
* exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).
+ split.
* split.
-- refine(carried_storage_before s t tx fence Storage D ltac:(now rewrite G) _);intros;apply W;right;lia.
-- exists bound;split;[unfold heap_ptr_at;now rewrite G|].
apply(creation_account_row_frame s t tx bound Acct D B).
++ unfold gas_cell;apply W;right;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
++ intros r Cell Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Bind Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++wm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Avoid).
assert(Same:q=r).
{ apply(reusable_address_unique s h bound q r Rq (fresh_instance_is_reusable s bound r Ready)).
change(gas_cell s tx 16=Word(table_address q))in Field;congruence. }
subst q;apply W;destruct(Avoid _ _ _ _ O Seg);[right|left];lia.
* assert(Eq:forall a j,w2n tx<=w2n a ->w2n a+j<dimword 64 ->gas_cell t a j=gas_cell s a j).
{ intros;unfold gas_cell;apply W;right;rewrite frame_slot_offset by lia;lia. }
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite (Eq ev 112 ltac:(lia) ltac:(lia)),(Eq msg 16 ltac:(lia) ltac:(lia)),(Eq msg 32 ltac:(lia) ltac:(lia));auto.
Qed.

Definition read_set_sites lower (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call (dispatch_set_call tab) u ->
calls_here (dispatch_set_call tab) (strlit "htab_set") xs ->
Qz81.entry_call u (strlit "htab_set") xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem storage_data_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
read_set_sites lower body call ->
account_data_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx (Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & tab & ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin
(reached_trans _ _ _ _ _ _ At Visit))as(bs0 & Name & Key).
pose proof(proj1(proj1(proj1 Seed)))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args p ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range en z (block_key_address bs) v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
exact(storage_data en z M Rec Sub Early Tx G Dom B W Seed).
Qed.
End Storage.

End ClearArea.
End Qz3b92.

Module Qz3b93.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz473 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz81 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qz4f Qz159 Qzc09 Qzc0c Qz4a Qz1 Qz17a Qz2ac Qz23 Qz5 Qz3 Qzab4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3b8b Qz330f Qz3b86 Qzd0e Qz621 Qze3 Qz31e Qz8c Qzde Qzd4 Qzddd Qze50.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap (en x z:S) site args body ls rt r:
mapped en ->dispatch_order en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached dispatch_body en site x ->calls_here site(strlit "compute_jumpdests")args ->
Qz81.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow ((Gr & Ix) & (Cold & Cache) & Fields).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At (observe_call _ _ _ Here (or_introl eq_refl)))
as((fp & sp & Fp & Sp & Range & Upper) & (h & fp0 & sp0 & (_ & Fp0 & Sp0) & _ & _ & Floor & _)).
rewrite Fp in Fp0;injection Fp0 as <-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look call z ex (proj1 Mx) Eval). }
destruct(bitmap_call_length x z args body ls rt v Mx Enter Eval)as(len & -> & N & Fit).
destruct(compute_jumpdest_footprint call z len fp sp v (proj1 Mx) N Fit Fp Sp Range Eval)as(bm & _ & Base & End & G & Keep).
pose proof(proj1 Gr)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Top:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)
by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
- refine(registered_scan_handler_field call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al (conj(N.le_refl _)Max) _ D B W).
intros k [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+ refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al (conj(N.le_refl _)Max) ltac:(lia) ltac:(lia) ltac:(lia) _ _ D B W Cold Cache).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* intros k [-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+ refine(transfer_fields_message_write call z bs tx msg fence first addresses hp hp 48 ev owns (proj1 Gr) Region
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) D B _ W _ Fields).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* unfold gas_cell;apply Keep;right;lia.
Qed.
End Dispatch.

End ClearArea.
End Qz3b93.

Module Qz3b94.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.


Import Qz32fe Qz3301 Qze99 Qz81 Qz54 Qz2ac.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz13cc Qzf3f Qzf40 Qzf3e Qzf41 Qze45 Qz36d Qz8b1 Qz5d5 Qzde Qz2b5 ProtectedGlobal Qz17c Qz64e Qz1 Qz1c6 Qz1e Qz18 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz55 Qz54 Qze3.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz3b80 Qz13ce Qz2e36.
Local Definition handler_cache_keys:=map strlit ["ws";"heap_ptr";"bs";"ts"].
Lemma handler_cache_keys_ok:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)handler_cache_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_cache_return (start h t:S) lower child msg rv bs arr tx fence first packet:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
process_cache_exit start h bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run
(world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place &
(hp & Ptr & A & Cap & Low & Ready) & Gap & Apart & Tables).
destruct(matched_handler_footprint start h t lower child msg rv handler_cache_keys handler_cache_keys_ok
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof Tables as(top & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory h a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite frame_slot_offset in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame h t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+ exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(cache_regions_frame h t hp hp world item Ready (N.le_refl _) (Keys _ (or_introl eq_refl)) Dom Byte _).
intros b len a Reg Cell;pose proof(cache_regions_fit h hp world item Low Ready b len Reg)as Fit.
unfold contained_word in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold segment_apart in MsgGap;lia.
+ split;[exact Gap|split;[exact Apart|]].
refine(runtime_message_field_frame h t bs tx msg fence first owns hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia)
Tables Region Ptr Top A (conj(N.le_refl _)Cap) _ Dom Byte Keep).
intros k [-> | ->];apply Keys;cbn;tauto.
Qed.

End ClearArea.
End Qz3b94.

Module Qz3b95.
Import Qz1e1b Qzaa3.
Import Qz1d30 Qz1e24.
Import Qz3b8e Qz1e09.
Import Qz1e15 Qz3b90 Qz873 Qz673.
Import Qz3b91 Qz1d2f.
Import Qz3b92 Qzd65 Qz8b7 Qz8f2.
Import Qz3b8c.
Import Qz3b93 Qze44 Qz8af Qzd0e Qz450 Qz1dc1 Qz4a.
Import Qz150a.
Import Qz3b8f Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3b8b Qz170e Qz16af Qz170b Qz618 Qz81 Qz479 Qz4e8 Qze01.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz3b8a.
Import Qz3b85.
Import Qz3b89 Qz1e6f.

Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3b87 Qz3b82 Qz3b80 Qz3218.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3304 Qz3329 Qz473 Qz3dc Qz3b94 Qz670 Qzde.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma child_cache_same (s t:S):
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
live_child_cache s ->live_child_cache t.
Proof.
intros Owned Room Ms Eq Dom Byte ((Group & Cat) & Cold & Cache).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split.
- refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms
(conj Group Cat) Owned Room Fr _ _);now rewrite Gl.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr ltac:(now rewrite Gl) Cold Cache).
Qed.

Lemma live_child_older:
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k (strlit "ws"::startup_catalog_keys) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->live_child_cache x ->live_child_cache y.
Proof.
intros Owned Room x y M Dom Byte Keys Mem ((Group & Cat) & Cold & Cache).
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame x y hp hp).
{ constructor;try assumption.
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)High).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Mem;change(w2n hp<=scratchStart)in High;lia. }
split.
- refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M
(conj Group Cat) Owned Room Fr _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr
(Keys _ (or_introl eq_refl)) Cold Cache).
Qed.

Lemma fields_same (s t:S) frame:
live_child_cache s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros(_ & (world & item & _ & _ & _ & _ & Group) & _).
exact(transfer_fields_same s t bs tx msg fence first frame owns _ Group
(or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _))).
Qed.

Definition prepared_cache_sites (post:S) (frame:word 64):=
(forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Done finish).

Lemma live_child_frame (x y:S):
state_frame y=state_frame x ->live_child_cache x -> live_child_cache y.
Proof.
intros Frame (Reg & Cold & Cache).
exact(conj(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Reg)
(conj(creation_cache_frame x y _ _ _ _ _ _ _ _ _ _ _ _ Frame Cold)
(process_exit_frame start x y _ _ _ _ _ _ _ Frame Cache))).
Qed.

Theorem prepared_post_return (Post:S->Prop) input ctxt s0 k post last frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower prepared post msg packet ->
(forall z,reached prepared post (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached Qz1e.entry_call start prepared post ->lower<=clock last ->active_child post frame ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live_child_cache post ->transfer_fields post msg tx fence frame owns ->
(forall x y,state_frame y=state_frame x ->Post x ->Post y) ->
(forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Post finish) ->Post last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev (Reg & Cold & Cache) Fields PostFrame DriveSite.
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
assert(M:mapped start)by(rewrite Eq;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
pose proof(registered_prepared_driver input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)
D)as Step.
rewrite <-Eq in Step.
destruct(Step U' P' Root Cut Active Reg Owned Room Ev)
as(launch & en & mid & rv & head & finish & out & Visit & Entry & In & InitRun & Head & Fh & Drive & T & Fend & (h & HF & Cells) & RegEn & Older & Link & Geometry & Quiet).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF
ltac:(now rewrite(proj1 Cells)) Cold Cache)as(CL & PL).
assert(Initial:live_child_cache en).
{ exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL)
(process_exit_frame start launch en _ _ _ _ _ _ _ In PL))). }
pose proof(reached_trans _ _ _ _ _ _ Visit Entry)as AtStart.
pose proof(reached_trans _ _ _ _ _ _ Visit Head)as AtHead.
assert(Time:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ AtStart)as A;rewrite Ev,InitRun in A;cbn[snd]in A;lia. }
apply(PostFrame finish last Fend).
apply(DriveSite head finish out AtHead Drive T).
destruct(classic(quiet_system_message en frame))as[Silent|ActiveStart].
- destruct Geometry as(EvEn & Fr & Empty & rec & Name & Low & Gap).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root AtStart))as Me.
pose proof(proj1 RegEn)as(hp & os & fs & ws0 & Ptr & Align & High & _).
destruct(quiet_start_heap_frame en mid frame rec rv hp (strlit "ws"::startup_catalog_keys)
ltac:(vm_compute;reflexivity) ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr Align High InitRun)as(Framed & K).
destruct(packet_cache_open start en mid hp hp bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _ (or_introl eq_refl)) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm & Pm).
exact(conj(proj1(Quiet Silent))(conj(creation_cache_frame mid head _ _ _ _ _ _ _ _ _ _ _ _ Fh Cm)
(process_exit_frame start mid head _ _ _ _ _ _ _ Fh Pm))).
- apply(live_child_frame mid head Fh).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root AtStart))as Me.
pose proof Geometry as(EvEn & Fr & Empty & rec & Name & Low & Gap).
refine(cache_start_from_prologue live_child_cache live_child_frame (live_child_older Owned Room)
en mid frame rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
intros u z r Site Same Body Finished.
pose proof(reached_return_time _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame en u Same Initial)as LiveU.
assert(ActiveU:active_child u frame).
{ unfold active_child;rewrite(f_equal (@globals 64 _) Same:globals u=globals en);exact EvEn. }
assert(Slot:gas_cell u frame 112=gas_cell post frame 112).
{ exact(eq_trans(f_equal(fun z=>gas_cell z frame 112)Same)Link). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
post launch u h frame (conj Reg(conj Cold Cache)) HF (eq_trans Same In) Slot Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u frame lower (path_mapped _ _ _ _ Me Site) ActiveU Fr LiveU Inputs)as Reads.
assert(O:wrapper_packet_origin start lower prologue u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp
(reached_trans _ _ _ _ _ _ Earlier (reached_trans _ _ _ _ _ _ AtStart Site)))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u lower D Eq U P (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Root AtStart) Site) O
(fun z0 R=>JournalAt z0 (reached_trans _ _ _ _ _ _ AtStart (reached_trans _ _ _ _ _ _ Site R)))
Geo (path_mapped _ _ _ _ Me Site) Owned Room Reads)as Move.
pose proof Geo as(BL & LB & BA & AT & ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u frame lower D)as StepDispatch.
rewrite <-Eq in StepDispatch.
pose proof(StepDispatch (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Root AtStart) Site)
ActiveU Fr ltac:(lia) ArrLo)as Dispatch.
refine(cache_prologue_from_writers live_child_cache u z r lower _ (path_mapped _ _ _ _ Me Site)
LiveU Body Finished ltac:(lia) (conj Move(conj Dispatch _))).
+ intros x y Mx (Gl & Dom & Byte & Words).
refine(live_child_older Owned Room x y Mx Dom Byte _ Words).
intros;now rewrite Gl.
+ assert(Tlaunch:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Visit)as A;rewrite Ev in A.
destruct(evaluate(process_launch_tail,launch))as[rr zz]eqn:E;cbn[snd]in A;pose proof(evaluate_clock _ _ _ _ E);lia. }
assert(Evx:FLOOKUP(globals launch)(strlit "ev")=Some(ValWord frame))by(rewrite <-(f_equal (@globals 64 _) In:globals en=globals launch);exact EvEn).
assert(Curx:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-(f_equal (@globals 64 _) In:globals en=globals launch);exact Name).
pose proof(launched_cache_emitter input ctxt s0 k lower launch u r z frame rec live_child_cache D)as Emit.
rewrite <-Eq in Emit.
refine(Emit U P Seeds Tlaunch (reached_trans _ _ _ _ _ _ Root Visit) Evx Curx
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Root AtStart) Site) (eq_trans Same In)
Body Finished ltac:(lia) _ _).
* intros y ((Group & _) & _).
destruct Group as(hp & os & fs & ws0 & Ptr & Align & High & _);exists hp;auto.
* intros x y hp top Mx Framed Keys (Registered & ColdX & CacheX).
split.
-- refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mx Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
-- exact(packet_cache_open start x y hp top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _ (or_introl eq_refl)) ColdX CacheX).
Qed.

Theorem prepared_cache_return input ctxt s0 k post last frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower prepared post msg packet ->
(forall z,reached prepared post (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached Qz1e.entry_call start prepared post ->lower<=clock last ->active_child post frame ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live_child_cache post ->transfer_fields post msg tx fence frame owns ->prepared_cache_sites post frame ->Done last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields Sites.
exact(prepared_post_return (fun x=>Done x) input ctxt s0 k post last frame
D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields
(fun x y=>process_exit_frame start x y bs arr tx msg fence first packet) Sites).
Qed.

Definition prepared_data (s:S) frame (raised:bool):=
live_child_cache s /\(raised=false ->transfer_fields s msg tx fence frame owns).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet) msg fence first owns /\index_message_separation s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,add_interval
(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len).
Definition depth_cache_sites (after:S) (frame:word 64):=
(forall depth,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
~(exists te,gas_cell depth msg 8=Word te /\gas_cell depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,calls_here site (strlit "set_delegation") args ->
reached depth_prepare depth site x ->Qz81.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->Data frame call ->Data frame y) /\
(forall depth en,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->reached depth_prepare depth dispatch_body en ->
active_child en frame ->Data frame en ->
ordinary_recipient_cells en msg bs /\
forall gate,reached dispatch_body en dispatch_alloc gate ->Data frame gate ->dispatch_warm_header gate frame msg).

Lemma depth_cache_return input ctxt s0 k (after depth finish:S) frame raised v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1e.entry_call start process_child_tail after ->
wrapper_packet_origin start lower process_child_tail after msg packet ->Covered ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->active_child after frame ->mapped depth ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
evaluate(depth_prepare,depth)=(preparation_outcome raised v,finish) ->
lower<=clock finish ->live_child_cache depth ->transfer_fields depth msg tx fence frame owns ->
owns fence(w2n first-w2n fence) ->Scan depth ->
(forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w) ->
depth_cache_sites after frame ->prepared_data finish frame raised.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq Body Time L F Region Scan0 Order (Auth & Plain).
pose proof(proj1 Layout)as Rec.
assert(Ev:active_child depth frame)by(unfold active_child;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 M);
apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
assert(Flow:finish_or_error(preparation_outcome raised v))by(destruct raised;reflexivity).
enough(End:Data frame finish).
{ destruct(depth_data_live start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns finish End)
as(G & Fields);exact(conj G(fun _=>Fields)). }
refine(depth_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
depth finish _ M Ev Rec Cells (conj Scan0(conj (proj2 L) F)) Region Body Flow Time _).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:active_child call frame).
{ unfold active_child;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare depth site x (proj1 M)depth_keeps_active Visit));exact Ev. }
unfold depth_helper in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te & Env & Zero).
pose proof(empty_depth_no_delegation depth x frame msg te site (proj1 M) Ev Dom (proj1(proj2 F)) Env Zero Visit)as Bad.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
pose proof(entry_reached depth_prepare depth site x _ args dispatch_body ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur Data0)as(Recipient & Warm).
refine(phased_dispatch_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
call y o (path_mapped _ _ _ _ M Entry) Cur Rec Cells Data0 Region Eval Good Cut
Warm _).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> & _)|(k0 & t0 & m0 & -> & _)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,add_interval (message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->R b len)
by(intros b len O;exact(Inc b len (Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+ exact(dispatch_bitmap start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
call u z leaf xs p loc sh r (path_mapped _ _ _ _ M Entry) (Order call Entry) RegionR V H E Run Valid Init).
+ pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(entry_reached depth_prepare depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf) Writer NotCopy Other H E Run Valid Bound
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Sub)) Rec RegionR Init
(storage_data_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k lower process_child_tail after p sub Decls Begin Origin (reached_trans _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub) Rec CoverR Early TxEnd
(conj _ _))).
* intros d res last Inside Exec Flow0 Budget Start.
pose proof(entry_reached dispatch_body call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(reached_trans _ _ _ _ _ _ FromCall Inside) CoverR BA AF AB BT Exec Flow0 Budget Start).
* intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_ <-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA (or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec (proj1(proj2(proj2(proj2 Data0)))) Recipient Phase CoverR Writer Other H V E Inside (or_intror eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last Qz873.transaction_reads fn setloc out result CoverR Rec MapA (or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qz873.transaction_reads
Mc Cur Rec (proj1(proj2(proj2(proj2 Data0)))) Recipient Phase CoverR Writer Other H V E Inside (or_introl eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(declaration_domain guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0 (reached_trans _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(dispatch_warm_set_caller u a name xs p loc sh (proj1(path_mapped _ _ _ _ M Leaf)) Writer E Inside).
Qed.

Definition child_cache_sites (after last:S) (frame:word 64):=
depth_cache_sites after frame /\
(forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live_child_cache post ->prepared_cache_sites post frame) /\
(forall handler done,reached process_child_tail after prep_handler handler ->
evaluate(prep_handler,handler)=(Some(panSem.Return(ValWord frame)),done) ->
lower<=clock done ->has_word handler(strlit "msg")msg ->active_child handler frame ->
saved_reservoir after handler msg ->~snapshot_matches handler ->
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) ->live_child_cache handler ->
forall depth finish v,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
mapped depth ->active_child depth frame ->frame_record frame ->handler_frame_cells frame ->
Data frame depth ->evaluate(depth_prepare,depth)=(preparation_outcome true v,finish) ->
lower<=clock finish ->state_frame handler=state_frame finish ->
(forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w) ->Done done).

Theorem child_cache_return input ctxt s0 k (after last:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall z,reached process_child_tail after (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached Qz1e.entry_call start process_child_tail after ->opened_child_layout after frame ->gas_cell after frame 112=Word msg ->
mapped after ->has_word after(strlit "msg")msg ->active_child after frame ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->
lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
live_child_cache after ->transfer_fields after msg tx fence frame owns ->owns fence(w2n first-w2n fence) ->Scan after ->Covered ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->child_cache_sites after last frame ->Done last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields Region ScanInit Cover Early AB BT (DepthSite & PreparedSites & HandlerSite).
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live_child_cache post ->transfer_fields post msg tx fence frame owns ->Done last).
{ intros post To Ev Ac Live Inputs.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_cache_return input ctxt s0 k post last frame D Init U P Seeds Geo O (fun z R=>JournalAt z (reached_trans _ _ _ _ _ _ To R)) (reached_trans _ _ _ _ _ _ Root To)
Cut Ac Owned Room Ev Live Inputs (PreparedSites post To Ev Ac Live)). }
destruct(saved_child_preparation_path after last (ValWord frame)msg(proj1 Ma) Named Run)as[Skip|(raised & depth & finish & v & Prep & To & Eq & Body & Result)].
- destruct Skip as(post & At & Same & Normal).
apply(Prepared post At Normal).
+ unfold active_child;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+ exact(child_cache_same after post Owned Room Ma Same (reached_domain _ _ _ _ At)
(Qze50.reached_byte_order _ _ _ _ At) Initial).
+ exact(fields_same after post frame Initial Same (reached_domain _ _ _ _ At)
(Qze50.reached_byte_order _ _ _ _ At) Fields).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(reached_domain _ _ _ _ Depth)as Dom;pose proof(Qze50.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(reached_return_time _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w).
{ intros en Hit.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Pp).
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
refine(opened_slot_order_at_dispatch start after depth en lower frame _ M0 _ Up Pp
(reached_trans _ _ _ _ _ _ Root Prep) _ Layout0 To Eq Hit _).
- rewrite Init;exact(Qz450.declaration_base _ _ _ D).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_ & High & _);change(w2n frame+280<=2965299200)in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(BA:w2n bs+80<=w2n arr+128)by(unfold creation_journal_bounds in Geo;lia).
pose proof(depth_cache_return input ctxt s0 k after depth finish frame raised v D Init Root Origin Cover Early (proj1(proj2(proj2(proj2 Geo)))) U P BA (proj2(proj2(proj2(proj2 Geo)))) AB BT Layout0 Active Md Depth Eq Body ltac:(lia)
(child_cache_same after depth Owned Room Ma Eq Dom Byte Initial)
(fields_same after depth frame Initial Eq Dom Byte Fields) Region
(registered_scan_same_data after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq) Dom Byte Region ScanInit) Order DepthSite)as(Gf & Ff).
assert(Live:active_child finish frame).
{ unfold active_child;rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+ destruct Result as(handler & done & Entry & Same & Handler & End & Msg & SavedBank & Snap).
pose proof(reached_return_time _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(process_exit_frame start done last bs arr tx msg fence first packet End).
assert(N:has_word handler(strlit "msg")msg)by(unfold has_word;rewrite Msg;exact Named).
assert(L:active_child handler frame)by(unfold active_child;rewrite(f_equal (@globals _ _) Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame finish handler Same Gf)as Current.
destruct(classic(snapshot_matches handler))as[Yes|No].
* destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
refine(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet
M _ Up Sp (reached_trans _ _ _ _ _ _ Root Entry) _ Rec L N Yes Handler (proj2(proj2 Current))).
-- rewrite Init;exact(declaration_base _ _ _ D).
-- pose proof(evaluate_clock _ _ _ _ Handler);lia.
* assert(Auth:~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0))).
{ intros(te & Env & Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.

assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & Fit & EndHeap & _).
change(w2n h<=scratchStart)in Max.
rewrite <-Gl;refine(empty_depth_keeps_journal depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia) _ _ Body _);
[rewrite Gl;exact Active|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|reflexivity]. }
refine(HandlerSite handler done Entry Handler ltac:(lia) N L SavedBank No Auth Current depth finish v
Depth Eq Md _ Rec _ _ Body ltac:(lia) Same Order).
-- unfold active_child;rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
-- apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity].
-- exact(conj(registered_scan_same_data after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq) Dom Byte Region ScanInit)
(conj(proj2(child_cache_same after depth Owned Room Ma Eq Dom Byte Initial))
(fields_same after depth frame Initial Eq Dom Byte Fields))).
+ destruct Result as(post & At & Same & Normal).
apply(Prepared post At Normal).
* unfold active_child;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(child_cache_same finish post Owned Room (mapped_preserved _ _ _ _ Body Md) Same);[rewrite Df,Dom;exact(reached_domain _ _ _ _ At)|
rewrite Bf,Byte;exact(Qze50.reached_byte_order _ _ _ _ At)|exact Gf].
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
refine(fields_same finish post frame Gf Same _ _ (Ff eq_refl)).
-- rewrite Df,Dom;exact(reached_domain _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qze50.reached_byte_order _ _ _ _ At).
Qed.
End Tail.

End ClearArea.
End Qz3b95.

Module Qz3b96.
Import Qz3c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz17c Qz175d Qz1bc Qz2c2 Qz8b1 Qz18 Qz1da Qz10 Qz15af Qz54 Qz234e Qz2348 Qz1576 Qz1759 Qz15bf Qz15c3 Qz2e4 Qz5 Qzc Qz159 Qzddd Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import HostMemory.
Import Qz3b95 Qz3b85 Qz1ef9 Qz3b87.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma cache_root_finish (s t:S):
mapped s ->evaluate(root_finish,s)=(None,t) ->G s ->G t.
Proof.
intros M Run (Reg & Cold & Cache).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(run_keeps_key k (fun _=>false) _ (root_finish,s)(proj1 M) Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(root_restore_memory _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split.
- apply(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Heap
(Keys (strlit "ws") eq_refl) Cold Cache).
Qed.

Theorem ordinary_cache_active (s t:S) rv:
mapped s ->G s ->(~settled_root_entry s ->~matched_empty_root s ->Done t) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->Done t.
Proof.
intros M Initial Sites Run.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Same.
destruct(source_work_total statement_steps driver s)as(k & Work).
destruct(classic(settled_root_entry s))as[Stopped|More].
{ destruct(proj2(finished_root_result s t rv k M Stopped Run Work))as[E|(ep & fin & E & Root & Back)].
- exact(proj2(proj2(Same s t E Initial))).
- assert(Me:mapped ep)by(change(mapped(state_frame ep));now rewrite E).
exact(proj2(proj2(Same fin t Back(cache_root_finish ep fin Me Root (Same s ep E Initial))))). }
destruct(classic(matched_empty_root s))as[Ready|Other].
2:exact(Sites More Other).
refine(proj2(proj2(proj2(matched_empty_root_driver s t rv k G M Ready Run Work Same _ _ Initial)))).
- intros x y Mx Root;exact(cache_root_finish x y Mx Root).
- intros en last err v Eq Arg Body (Re & Cold & Cache).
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
split.
+ refine(registered_table_heap_frame en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(packet_cache_open start en last hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (exception_fn,en) (proj1 Me) eq_refl _ _ Body) Cold Cache).
Qed.
End Driver.

End ClearArea.
End Qz3b96.

Module Qz3b97.
Import Qz33ae Qz30bb Qz3395.
Import Qz1 Qz5.
Import Qz1a9 Qz1b3 Qz81 Qz2ac.
Import Qz3c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz17c Qz175d Qz1bc Qz2c2 Qz8b1 Qz18 Qz1da Qz10 Qz15af Qz54 Qz234e Qz2348 Qz1576 Qz1759 Qz15bf Qz15c3 Qz2e4 Qz5 Qzc Qz159 Qzddd Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import HostMemory.
Import Qz3b95 Qz3b85 Qz1ef9 Qz3b87.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3b96.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_sites (s:S) :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin G s a lower ->G a ->
(has_word b(strlit "go")(n2w 0) /\Done b) \/G b) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~(priced_stack_at a op /\driver_stack_placed a) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
history_dispatch_edge G s a b lower ->payment_origin G s a lower ->G a ->G b).

Theorem ordinary_cache_return(s t:S)rv:
mapped s ->G s ->(~settled_root_entry s ->~matched_empty_root s ->ordinary_cache_sites s) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Done t.
Proof.
intros M Init Sites Run Time.
refine(ordinary_cache_active start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t rv M Init _ Run).
intros More Other0;destruct(Sites More Other0)as(Finish & Other).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
pose proof(process_exit_frame start)as FrameAny.
assert(Gf:forall x y,state_frame y=state_frame x ->Done x ->Done y)
by(intros x y E;exact(FrameAny x y bs arr tx msg fence first packet E)).
apply(history_continuing_invariant G (fun x=>Done x) s t rv lower Lf Gf Init (proj2(proj2 Init)));[|exact Run|exact Time].
intros x y j (pre & Prefix & History & On0 & ->) At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(frame_loop_enter _ On0)as(w & _ & _ & Pos);lia. }
destruct(history_iteration_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done0 & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
- assert(Origin:payment_origin G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj Frame History))))).
destruct(Finish _ _ Site Done0 End Cut Origin (Lf _ _ Frame Before))as[(Stop & Z)|Next].
+ split;[eapply(Gf fin);[reflexivity|exact Z]|].
intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word (dec_clock pre) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ split;[eapply(Gf fin);[reflexivity|exact(proj2(proj2 Next))]|].
intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Origin:payment_origin G s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj eq_refl History))))).
pose proof(returning_dispatch_edge s pre out t pc rv lower G Run Time Prefix History On0 Iter Body Pc NC)as Edge.
assert(Next:G out).
{ destruct(classic(priced_stack_at a op /\driver_stack_placed a))as[(Test & ev & rec & Fr & Low & Gap & St)|No];[|exact(Other a out op Site Fetch No Body Cut Edge Origin La)].
destruct La as(Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(priced_dispatch_footprint a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(F:table_heap_frame a out hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W]. }
split.
- refine(registered_table_heap_frame a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room F _ _);apply K;cbn;tauto.
- exact(packet_cache_open start a out hp hp bs pl rows n bo arr tx log buf msg fence first packet F
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 Ma) eq_refl _ _ Body) Cold Cache). }
split;[eapply(Gf out);[reflexivity|exact(proj2(proj2 Next))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.

End ClearArea.
End Qz3b97.

Module Qz3b98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.


Import Qz32fe Qz3301 Qze99 Qz81 Qz54 Qz2ac.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz13cc Qzf3f Qzf40 Qzf3e Qzf41 Qze45 Qz36d Qz8b1 Qz5d5 Qzde Qz2b5 ProtectedGlobal Qz17c Qz64e Qz1 Qz1c6 Qz1e Qz18 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz55 Qz54 Qze3.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz3b80 Qz13ce Qz2e36.
Import Qz8b7 Qz3 Qz1e6f Qz167f Qz16f5 Qz1684 Qz473 Qz18 Qz2ac Qz123e Qz31e Qz81 Qz31b5 Qz3073 Qz2485 Qz15bf Qz5 Qz670 Qz159 Qz173 Qzf41 Qz22e7.
Open Scope N_scope.

Import alignment.

Import Qz2011 Qz1833 Qz182f Qz1683 Qz3ab Qz184b Qz1eda Qz32fd.

Local Example restore_ws:
call_global_check (strlit "ws")(preserves_key (strlit "ws") 9)(function_body guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

(* Only journal targets outside the fixed transaction rows need an
   additional separation proof, and only for arrays above the record. *)
Definition cache_journal_clear (s:S) (bs arr tx log:word 64) :=
forall world item,live_cache s world item ->cache_placed s world bs ->
forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->w2n tx<w2n b+len ->
journal_separated s tx log b len.

Theorem restore_process_cache (start s t:S) bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor (w2n tx) prior ->cache_journal_clear s bs arr tx log ->
evaluate(function_body guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run
(world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place & Cache & Gap & Apart & Tables).
pose proof(full_globals_sound (strlit "ws") _ (preserves_key_sound (strlit "ws") 9) _ restore_ws s t _ (proj1 M) Run)as Ws.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(restore_exit s t _ Run)as(last & W & _ & ->).
destruct(payment_restore_iterations s last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds (rollback_live_p_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & (_ & _ & _ & Grow) & Reserve & Pass).
pose proof(Reserve owns Tables)as New.
pose proof New as(top & _ & _ & _ & Ht & At & Ct & _).
pose proof Cache as(hp & Ptr & A & Cap & Low & Ready).
pose proof Tables as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(warm_heap_unique s h hp H Ptr)as Eq;subst h.
destruct(Grow (w2n hp)(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Cap))))as(h1 & P1 & Le & _).
pose proof(warm_heap_unique last h1 top P1 Ht)as E1;subst h1.
assert(Below:forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->
contained_word b len a ->memory last a=memory s a).
{ intros b len a L Size Before C.
refine(proj2(Pass b len (fun _=>False)L Size _
(Qz3073.journal_before_transaction s bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior b len Live Floor Links Before))a C).
intros ht Ph;rewrite(warm_heap_unique s ht hp Ph Ptr);lia. }
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Low88:88<=w2n world)by(unfold sourceBase in Low;lia).
apply(process_exit_frame start last (empty_locals last) bs arr tx msg fence first packet eq_refl).
exists world,item,owns,bytes.
do 5(split;[assumption|]).
split.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s last world bs lo hi (table_address item) Forest Eq Room).
intros a L U;apply(Below world (w2n bs-w2n world));unfold contained_word;lia.
- split;[|exact(conj Gap(conj Apart New))].
exists top;refine(conj Ht(conj At(conj Ct(conj Low _)))).
refine(cache_regions_frame s last hp top world item Ready Le Ws Dom Byte _).
intros b len a Reg Cell.
destruct(cache_regions_fit s hp world item Low Ready b len Reg)as(L & Size & Fit).
destruct(N.le_gt_cases(w2n b+len)(w2n tx))as[Early|Late].
+ exact(Below b len a L Size Early Cell).
+ destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(proj1 Gap b len Seg)as[Bad|Up];[lia|].
pose proof(proj2(Apart b len Seg Up))as O.
pose proof(tracked_from_live s bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior owns b len
(fun _=>False)Live Tables O (Clear world item Cache Place b len Seg Up Late)
ltac:(intros;contradiction) ltac:(intros;contradiction))as Track.
refine(proj2(Pass b len (fun _=>False)L Size _ Track)a Cell).
intros ht Ph;rewrite(warm_heap_unique s ht hp Ph Ptr);lia.
Qed.

End ClearArea.
End Qz3b98.

Module Qz3b99.
Import Qz1e46.
Import Qz248d Qz21ab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.


Import Qz32fe Qz3301 Qze99 Qz81 Qz54 Qz2ac.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz13cc Qzf3f Qzf40 Qzf3e Qzf41 Qze45 Qz36d Qz8b1 Qz5d5 Qzde Qz2b5 ProtectedGlobal Qz17c Qz64e Qz1 Qz1c6 Qz1e Qz18 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz55 Qz54 Qze3.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz3b80 Qz13ce Qz2e36.
Import Qz8b7 Qz3 Qz1e6f Qz167f Qz16f5 Qz1684 Qz473 Qz18 Qz2ac Qz123e Qz31e Qz81 Qz31b5 Qz3073 Qz2485 Qz15bf Qz5 Qz670 Qz159 Qz173 Qzf41 Qz22e7.
Open Scope N_scope.

Import alignment.

Import Qz2011 Qz1833 Qz182f Qz1683 Qz3ab Qz184b Qz1eda Qz32fd.

Import Qz3b98 Qz267a Qz3b82 Qz3218 Qz1ef9.
Theorem restore_ordinary_cache_clear (start s t:S) bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor (w2n tx) prior ->cache_journal_clear s bs arr tx log ->
evaluate(function_body guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
cache_journal_clear t bs arr tx log /\
(forall w q,live_cache s w q ->live_cache t w q) /\
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit (world & item & Gaps & Place & Cache & Sep & Tables).
pose proof(restore_process_cache start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior
M Links Bounds Live Floor Clear Run Exit)as New.
enough(Both:cache_journal_clear t bs arr tx log /\ (forall w q,live_cache s w q ->live_cache t w q) /\
creation_cache t bs pl rows n bo arr tx log buf msg fence first).
{ destruct Both as(C & W & Created);exact(conj C(conj W(conj Created New))). }
destruct New as(w & next & owns & bytes & _ & _ & _ & _ & _ & Loc & Curr & _).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_state_restore,s)
(proj1 M) eq_refl _ _ Run)as Ws.
pose proof Cache as(hp & Ptr & A & Cap & Low & Ready).
pose proof Curr as(_top & _ & _ & _ & _ & Key & _).
pose proof Ready as(Key0 & (_ & Slot) & _ & Room & _).
assert(EqW:world=w)by(assert(EqWs:FLOOKUP(globals t)(strlit "ws")=Some(ValWord world))by(exact(eq_trans Ws Key0));rewrite Key in EqWs;now injection EqWs). subst world.
destruct(restore_exit s t _ Run)as(last & W & _ & ->).
destruct(payment_restore_iterations s last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds (rollback_live_p_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & _ & Reserve & Pass).
assert(Same:item=next).
{ apply(descriptor_same s (empty_locals last) w item next Cache Curr).
destruct Place as(lo & hi & Min & tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Below:w2n bs<=w2n tx)by(unfold creation_journal_bounds in Bounds;lia).
assert(Bound:w2n tx<=w2n hp).
{ destruct Tables as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
rewrite(warm_heap_unique s hp h Ptr H);lia. }
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->
gas_cell (empty_locals last) b i=gas_cell s b i).
{ intros b i L U;unfold gas_cell.
refine(proj2(Pass w (w2n bs-w2n w) (fun _=>False) _ _ _
(Qz3073.journal_before_transaction s bs pl rows n bo arr tx log address (BuilderKeyBuffer buf)
msg fence first prior w (w2n bs-w2n w) Live Floor Links ltac:(lia))) (b+n2w i)%w _).
- unfold sourceBase in Low;lia.
- lia.
- intros ht Ph;rewrite(warm_heap_unique s ht hp Ph Ptr);lia.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i & I & Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst next.
split.
{ intros other row C _ b len Seg Up Late.
destruct(live_cache_unique _ w item other row Curr C)as(-> & ->).
intros count i h row0 J I Slot0 Hp Ready0 Ne.
exact(replay_separation_end s last bs pl rows n bo arr tx log buf address msg fence first _ b len
(rollback_live_p_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Live)
Tables (or_intror(or_intror Seg)) (Clear w item Cache Place b len Seg Up Late) Pass count i h row0 J I Slot0 Hp
(reusable_ready_frame (empty_locals last) last h row0 eq_refl Ready0) Ne). }
split.
{ intros other row C;destruct(live_cache_unique s w item other row Cache C)as[-> ->];exact Curr. }
apply(creation_cache_frame last (empty_locals last) bs pl rows n bo arr tx log buf msg fence first eq_refl).
exists w,item;exact(conj Gaps(conj Loc(conj Curr(conj Sep(Reserve _ Tables))))).
Qed.

Theorem restore_ordinary_cache (start s t:S) bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor (w2n tx) prior ->cache_journal_clear s bs arr tx log ->
evaluate(function_body guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit Cold.
exact(proj2(proj2(restore_ordinary_cache_clear start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior
M Links Bounds Live Floor Clear Run Exit Cold))).
Qed.

End ClearArea.
End Qz3b99.

Module Qz3b9a.
Import Qz33ae Qz30bb Qz3395.
Import Qz33ab Qz3068.
Import Qz31e.
Import Qz1 Qz5.
Import Qz1a9 Qz1b3 Qz81 Qz2ac.
Import Qz3c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz17c Qz175d Qz1bc Qz2c2 Qz8b1 Qz18 Qz1da Qz10 Qz15af Qz54 Qz234e Qz2348 Qz1576 Qz1759 Qz15bf Qz15c3 Qz2e4 Qz5 Qzc Qz159 Qzddd Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import HostMemory.
Import Qz3b95 Qz3b85 Qz1ef9 Qz3b87.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3b96.
Import Qz46d Qz2e2a Qz1727 Qz464 Qz46c Qz46e Qz3b97 Qz3b5 Qz2e2c.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_branches (s:S) :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin G s a lower ->G a ->
(forall q args x body ls rt v z,reached Qz46d.epilogue_call a q x ->
calls_here q(strlit "state_restore")args ->Qz81.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->state_frame call=state_frame a ->G call ->G z) /\
(forall ep,evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->G b)) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~(priced_stack_at a op /\driver_stack_placed a) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
history_dispatch_edge G s a b lower ->payment_origin G s a lower ->G a ->G b).

Lemma ordinary_cache_split (s:S):
mapped s ->ordinary_cache_branches s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M (Branches & Other);split;[|exact Other].
intros a b At D E Cut Origin Ga.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Branches a b At D E Cut Origin Ga)as(Restore & Child).
destruct(finish_branches_root a b D E)as(ep & _ & Epi & Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_ & Run)|(_ & _ & Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
pose proof(epilogue_restore_at_entry a ep G lower (proj1 Ma)
(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)
Restore Epi Time Ga)as Ge.
destruct Exit as[(_ & Run)|(Kind & Path & Arm)].
- left;split;[exact(root_finish_clears_go ep b Run)|].
exact(proj2(proj2(cache_root_finish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep b (mapped_preserved _ _ _ _ Epi Ma) Run Ge))).
- right;exact(Child ep Epi Kind Path Arm Ge).
Qed.
End Driver.

End ClearArea.
End Qz3b9a.

Module Qz3b9b.
Import Qzd4.
Import Qz33ab Qz3068.
Import Qz31e.
Import Qz1 Qz5.
Import Qz1a9 Qz1b3 Qz81 Qz2ac.
Import Qz3c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz17c Qz175d Qz1bc Qz2c2 Qz8b1 Qz18 Qz1da Qz10 Qz15af Qz54 Qz234e Qz2348 Qz1576 Qz1759 Qz15bf Qz15c3 Qz2e4 Qz5 Qzc Qz159 Qzddd Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import HostMemory.
Import Qz3b95 Qz3b85 Qz1ef9 Qz3b87.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3b96.
Import Qz46d Qz2e2a Qz1727 Qz464 Qz46c Qz46e Qz3b97 Qz3b5 Qz2e2c.
Import Qzd65 Qz22e9 Qz8b7 Qz3 Qz1e6f Qzd62 Qz167f Qz16f5 Qz1684 Qz18 Qz2ac Qz123e Qz31e Qz81 Qz2c04 Qz3074 Qz3071 Qz3072 Qz3059 Qz2485 Qz15bf Qz15c3 Qz5 Qz173 Qzf41 Qz22e7.
Open Scope N_scope.

Import alignment.
Import Qz3b99 Qz3b98 Qz3b9a Qz31b5.

Import Qz1e46 Qz1f38 Qz2c04 Qz159 Qz3218 Qz1c09 Qz2011 Qz31dc Qz33aa Qz3b82 Qz3b80 Qz31b8 Qz22e9.
Import ListNotations.
Lemma cache_clear_same (x y:S) bs arr tx log:
state_frame y=state_frame x ->cache_journal_clear x bs arr tx log ->cache_journal_clear y bs arr tx log.
Proof.
intros E Old w row Live Place b len Seg Up Late count i hp r J I Slot Hp Ready NotTx.
assert(X:cache_placed x w bs).
{ change(cache_placed(state_frame x)w bs);rewrite <-E;exact Place. }
pose proof(live_cache_same y x w row Live (f_equal (fun s=>(memory s,globals s)) (eq_sym E))
(f_equal (@memaddrs 64 _) (eq_sym E))(f_equal (@be 64 _) (eq_sym E)))as C.
assert(G:globals y=globals x)by exact(f_equal (@globals 64 _) E).
assert(M:memory y=memory x)by exact(f_equal (@memory 64 _) E).
unfold gas_cell in Slot,NotTx;unfold heap_ptr_at in Hp;rewrite G in J,Hp;rewrite M in Slot,NotTx.
exact(Old w row C X b len Seg Up Late count i hp r J I Slot Hp
(reusable_ready_frame y x hp r (eq_sym E) Ready) NotTx).
Qed.

Lemma epilogue_cache_clear (start a ep:S) bs pl rows n bo arr tx log buf dir msg fence first floor packet frames:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
history_read_limit a dir (w2n tx) ->
creation_cache a bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start a bs arr tx msg fence first packet ->
evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
cache_journal_clear ep bs arr tx log /\(forall w q,live_cache a w q ->live_cache ep w q).
Proof.
intros M Ca Bounds Head Limit Cold Exit Epi.
refine(epilogue_restore_at_entry a ep (fun x=>cache_journal_clear x bs arr tx log /\
forall w q,live_cache a w q ->live_cache x w q) 0 (proj1 M) _ _ Epi (N.le_0_l _)
(conj(proj1(storage_replay_input a bs pl rows n bo arr tx log buf msg fence first frames Head))(fun _ _ C=>C))).
{ intros x y E (C & Keep);split;[exact(cache_clear_same x y bs arr tx log E C)|].
intros w q L;exact(live_cache_same x y w q (Keep w q L) (f_equal (fun s=>(memory s,globals s)) E)
(f_equal (@memaddrs _ _) E) (f_equal (@be _ _) E)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same (Clear & Keep).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Lookup)as ->.
destruct(ordinary_replay_at_entry a call bs pl rows n bo arr tx log buf msg fence first frames dir Same Ca Limit Head)
as(Links & _ & _ & address & prior & Live & Floor).
destruct(restore_ordinary_cache_clear start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior
Mx Links Bounds Live Floor Clear Ev (process_exit_frame start a call bs arr tx msg fence first packet Same Exit)
(creation_cache_frame a call bs pl rows n bo arr tx log buf msg fence first Same Cold))as(C & Transfer & _).
exact(conj C(fun w row L=>Transfer w row(Keep w row L))).
Qed.

End ClearArea.
End Qz3b9b.

Module Qz3b9c.
Import Qz159 Qz3b80 Qz170f Qz4a Qz44f.
Import Qz4f Qzde Qzc Qz10.
Import Qzef6 Qzf0c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz46c Qz150a Qz1713 Qz16f3 Qz325 Qz1b3 Qz2c2 Qzde Qz8b1 Qz3de Qz473 Qz477 Qz18 Qze7a Qze67 Qz2ac Qz15af Qz31e Qz81 Qz8b8 Qz479 Qz54 Qz55 Qz3054 Qz234e Qz15bf Qze3 Qz5 Qz1710 Qz101f Qz17a Qz22e7.
Import Qz1716 Qz1483 Qz1010 Qz1b3d Qz1ea0 Qz2926.
Import Qz234a Qz234b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qz3056 Qz2349 Qz18c9 Qz1e.
Import Qz3 Qz1 Qz1336 Qz2027 Qz3057 Qz201a Qz3058 Qz1718 Qz123e Qz1719.
Import extra.
Import Qz3b95 Qz3b80 Qz3b85 Qz1ef9 Qz3b87.
Import Qz17c Qzddd Qz170f.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3b96.
Import Qz46d Qz2e2a Qz1727 Qz464 Qz46c Qz46e Qz3b97 Qz3b5 Qz2e2c.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Lemma ordinary_keep (x y:S) hp:
mapped x ->heap_ptr_at x hp ->memaddrs y=memaddrs x ->be y=be x ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
scratch_frame x y ->step x y.
Proof.
intros M H Dom Byte Ws (Keys & Words) (Re & Cold & Cache).
pose proof(proj1 Re)as(top & os & fs & warm & Ptr & Al & Max & _).
assert(Eq:hp=top)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia]. }
split.
- refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Re Owned Room Frame _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame Ws Cold Cache).
Qed.

Lemma ordinary_scratch_step (p:prog 64)(x y en:S) o:
mapped en ->reached Qz325.finish_body en p x ->
scratch_frame x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M At Frame E R.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(proj1(proj1 R))as(hp & os & fs & warm & Ptr & _).
refine(ordinary_keep x y hp Mx Ptr Dom Byte _ Frame R).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (p,x) (proj1 Mx)
(proj1(reached_keeps_key _ _ (proj1 ws_pointer_after_init) Qz325.finish_body en p x (proj1 M) eq_refl At)) _ _ E).
Qed.

Definition ordinary_finish_writers(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz325.finish_body en site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
match classify_finish f with
|finish_other=>step call z
|finish_stack|finish_copy=>G call ->finish_layout x f args
|_=>True end.

Theorem ordinary_finish_effects(en z:S) r:
mapped en ->empty_word en ->
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) ->
ordinary_finish_writers en ->
evaluate(Qz325.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->step en z.
Proof.
intros M EmptyAtEntry (kid & rec & parent & Active & Cur & Par & Fk & Fp) Calls Run Flow Cut Init.
set(P:=fun x:S=>exists y,mapped y /\G y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B (u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y & My & (Ry & W) & E & D & B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
apply(ordinary_keep y x h My Ptr D B);[now rewrite Gl|split;intros;[now rewrite Gl|now rewrite Mem]|exact(conj Ry W)]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qz325.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0068.Qz1483.preserves_lexical_phrase Qz325.finish_body en P Qz325.finish_body).
{ refine(lexical_finish_effects Qz325.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals HostMemory.HostMemory) E)|exact(f_equal (@memaddrs 64 HostMemory.HostMemory) E)|exact(f_equal (@be 64 HostMemory.HostMemory) E)].
- intros k e K x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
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
- right;exact Site. }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(ordinary_scratch_step body (set_locals ls(dec_clock x)) y en o M Inside
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _ (lr0 _ _)(Intro en M Init) Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End Driver.

End ClearArea.
End Qz3b9c.

Module Qz3b9d.
Import Qz2348 Qz22e7.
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
Import Qz662 Qz233c Qz2345 Qz2346 Qz2025 Qzd4 Qz3 Qz1 Qz4a Qzde Qze50 Qz8b1 Qz473 Qz18 Qz15b0 Qz2ac Qz673 Qz81 Qz8b8 Qz55 Qz2348 Qz15bf Qze3 Qzf0d Qz670 Qz233a Qz159 Qzddd Qz22e7 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import Qz33b6 Qz2349 Qz3b9c Qz3b85 Qz3b87 Qz17c Qz1ef9.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Definition ordinary_publications (entry:S):=forall x fin hp len v,
reached (function_body guestFn_create_finish) entry(function_body guestFn_set_code)x ->
payment_code_target bs tx msg fence first x ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
caller_table_links x ->G x ->G fin.

Theorem ordinary_deposit (entry last:S) child r:
mapped entry ->owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
active_child entry child ->frame_record child ->
(forall v,r=Some(panSem.Return v) ->payment_deposit_targets entry bs tx msg fence first child /\caller_table_links entry /\ordinary_publications entry) ->
evaluate(function_body guestFn_create_finish,entry)=(r,last) ->
finish_or_error r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Targets Run Flow Time (Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Cap & _).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as((pm & key & Ch & Ms & Cell & Above & Held) & Links & Publish).
destruct(normal_install_prefix entry last child pm ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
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
assert(Rx:registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
{ refine(registered_table_heap_frame entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(payment_runtime_frame entry x bs tx msg fence first owns _ _ (proj1 Reg) Step Links)
(conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
assert(Eq:memory_globals last=memory_globals y)by(rewrite <-Back;exact(f_equal (@memory_globals _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top & _ & _ & _ & Top & _).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room y last top (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M Hit)) Top _ _ _ _ Py).
+ rewrite D,<-(f_equal (@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+ rewrite B,<-(f_equal (@be _ _)Close:be done_=be y),Bi,(Qze50.reached_byte_order _ _ _ _ Visit);reflexivity.
+ now rewrite Globals.
+ split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_deposit_heap entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step & A & I & W).
split.
+ exact(registered_table_heap_frame entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+ exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.

End ClearArea.
End Qz3b9d.

Module Qz3b9e.
Import Qz33ab Qz3068.
Import Qz31e.
Import Qz1 Qz5.
Import Qz1a9 Qz1b3 Qz81 Qz2ac.
Import Qz3c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz17c Qz175d Qz1bc Qz2c2 Qz8b1 Qz18 Qz1da Qz10 Qz15af Qz54 Qz234e Qz2348 Qz1576 Qz1759 Qz15bf Qz15c3 Qz2e4 Qz5 Qzc Qz159 Qzddd Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import HostMemory.
Import Qz3b95 Qz3b85 Qz1ef9 Qz3b87.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3b96.
Import Qz46d Qz2e2a Qz1727 Qz464 Qz46c Qz46e Qz3b97 Qz3b5 Qz2e2c.
Import Qzd65 Qz22e9 Qz8b7 Qz3 Qz1e6f Qzd62 Qz167f Qz16f5 Qz1684 Qz18 Qz2ac Qz123e Qz31e Qz81 Qz2c04 Qz3074 Qz3071 Qz3072 Qz3059 Qz2485 Qz15bf Qz15c3 Qz5 Qz173 Qzf41 Qz22e7.
Open Scope N_scope.

Import alignment.
Import Qz3b99 Qz3b98 Qz3b9a Qz31b5.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition replay_data (call:S):=
caller_table_links call /\history_read_limit call dir (w2n tx) /\cache_journal_clear call bs arr tx log /\
exists address,floored_live call bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).

Theorem ordinary_replay_call (call z:S) v:
mapped call ->
(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
creation_journal_bounds bs tx log bo arr floor ->
evaluate(function_body guestFn_state_restore,call)=(Some(panSem.Return v),z) ->
G call ->
(FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->replay_data call) ->
G z.
Proof.
intros Ms Base Bounds Ev Gc Replay.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z v Eq Ev)as ->.
exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call (empty_locals call) eq_refl Gc).
- pose proof(Replay Ne)as Direct.
destruct Direct as(Links & Limit & Clear & address & Live).
destruct Gc as(R & Cold & Cache).
split.
+ pose proof(frozen_replay_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call z address Ms Links Bounds Live (proj2 R) Limit)as Separate0.
destruct(restore_exit call z _ Ev)as(last & W & _ & ->).
destruct(history_replays_from_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call (empty_locals last) (fun b len K=>Base b len(or_introl K)) Separate0 call last eq_refl eq_refl W)
as(addr & prior & Seed & Steps).
apply(registered_message_frame last (empty_locals last) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
exact(history_journal_packets bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call last addr prior Base Room Ms Links Bounds Seed W R Steps).
+ destruct Live as(prior & Live & Floor).
exact(restore_ordinary_cache start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior
Ms Links Bounds Live Floor Clear Ev Cache Cold).
Qed.
End Driver.

End ClearArea.
End Qz3b9e.

Module Qz3b9f.
Import Qzc Qz10.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.


Import Qz32fe Qz3301 Qze99 Qz81 Qz54 Qz2ac.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz13cc Qzf3f Qzf40 Qzf3e Qzf41 Qze45 Qz36d Qz8b1 Qz5d5 Qzde Qz2b5 ProtectedGlobal Qz17c Qz64e Qz1 Qz1c6 Qz1e Qz18 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz55 Qz54 Qze3.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz3b80 Qz13ce Qz2e36.
Import Qz8b7 Qz3 Qz1e6f Qz167f Qz16f5 Qz1684 Qz473 Qz18 Qz2ac Qz123e Qz31e Qz81 Qz31b5 Qz3073 Qz2485 Qz15bf Qz5 Qz670 Qz159 Qz173 Qzf41 Qz22e7.
Open Scope N_scope.

Import alignment.

Import Qz2011 Qz1833 Qz182f Qz1683 Qz3ab Qz184b Qz1eda Qz32fd.

Import Qz3b98 Qz267a Qz3b82 Qz3218 Qz1ef9.
Import Qz1b41 Qzef6 Qzf0c Qz21ab Qzd65.

Theorem ordinary_access_cache (start s t:S) bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s h child ac sk ->child_message_links s child msg ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Ch Fr Access Links Run (world & item & Gaps & Place & Cache & Sep & Tables)
(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Loc & Live & Gap & Apart & Old).
destruct(live_cache_unique s world item w q Cache Live)as(<- & <-).
set(X:=cache_ownership w q bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
assert(Bs:X bs 80)by(left;left;left;left;auto).
assert(Tx:X tx 72)by(left;left;right;auto).
assert(Msg:X fence(w2n first-w2n fence))by(left;right;auto).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)s)as(k & Eff).
destruct(owned_access_rollback s t bs tx msg fence first X child h ac sk rv k
M Ch Fr Access Links Tables Bs Tx Msg Run Eff)as(_ & New & Keep & _).
set(Both:=fun b len=>X b len \/owns b len).
pose proof(join_reservations s bs tx msg fence first X owns Tables Old)as All.
pose proof(proj1(proj2(owned_access_rollback s t bs tx msg fence first Both child h ac sk rv k
M Ch Fr Access Links All (or_introl Bs)(or_introl Tx)(or_introl Msg) Run Eff)))as NewAll.
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ s t _ (proj1 M) Run);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Cache as(hp & Ptr & Al & Max & Low & Ready).
assert(Current:live_cache t w q).
{ exists hp;split;[unfold heap_ptr_at;now rewrite Keys|].
refine(conj Al(conj Max(conj Low(cache_regions_frame s t hp hp w q Ready (N.le_refl _) (Keys _) Dom Byte _)))).
intros b len a C A;exact(Keep b len a (or_intror C) A). }
assert(Placed:cache_placed t w bs).
{ destruct Place as(lo & hi & Minimum & Forest).
exists lo,hi;split;[exact Minimum|].
apply(cache_bounded_writes s t w bs lo hi hp q Forest Ready).
intros a A B Diff;exfalso;apply Diff.
apply(Keep (n2w 88)(w2n bs+80-88)a).
- left;left;left;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split.
- exists w,q;exact(conj Gaps(conj Placed(conj Current(conj Sep New)))).
- exists w,q,Both,bytes;refine(conj (or_intror Region)(conj MsgGap(conj (or_intror Owned)
(conj End(conj Work(conj Placed(conj Current(conj Gap(conj _ NewAll))))))))).
intros b len Reg Up;destruct(Apart b len Reg Up)as(Safe & O);exact(conj Safe(or_intror O)).
Qed.

End ClearArea.
End Qz3b9f.

Module Qz3ba0.
Import Qz159 Qz3b80 Qz170f Qz4a Qz44f.
Import Qz4f Qzde Qzc Qz10.
Import Qzef6 Qzf0c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz46c Qz150a Qz1713 Qz16f3 Qz325 Qz1b3 Qz2c2 Qzde Qz8b1 Qz3de Qz473 Qz477 Qz18 Qze7a Qze67 Qz2ac Qz15af Qz31e Qz81 Qz8b8 Qz479 Qz54 Qz55 Qz3054 Qz234e Qz15bf Qze3 Qz5 Qz1710 Qz101f Qz17a Qz22e7.
Import Qz1716 Qz1483 Qz1010 Qz1b3d Qz1ea0 Qz2926.
Import Qz234a Qz234b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qz3056 Qz2349 Qz18c9 Qz1e.
Import Qz3 Qz1 Qz1336 Qz2027 Qz3057 Qz201a Qz3058 Qz1718 Qz123e Qz1719.
Import extra.
Import Qz3b95 Qz3b80 Qz3b85 Qz1ef9 Qz3b87.
Import Qz17c Qzddd Qz170f.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3b96.
Import Qz46d Qz2e2a Qz1727 Qz464 Qz46c Qz46e Qz3b97 Qz3b5 Qz2e2c.
Import Qz3 Qz712 Qz1 Qz150a Qz2c2 Qzde Qz131e Qz131f Qz8c Qz8b1 Qz473 Qz18 Qz1326 Qze67 Qz10 Qz123e Qzef Qz81 Qz3055 Qz2347 Qz201a Qz15bf Qz171e Qz131d Qz1342 Qze99 Qz5 Qz670 Qz1238 Qzc Qz159 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import alignment.
Import Qz3b9c.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Definition reuse_case (call:S):=exists len cap,has_word call(strlit "n")len /\
eval call(gas_load(strlit "ev")216)=Some(ValWord cap) /\len<>n2w 0 /\w2n len<=w2n cap.

Lemma ordinary_retdata (x z:S) args body ls rt r ev:
mapped x ->active_child x ev ->frame_record ev ->empty_word x ->
Qz81.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z) ->
evaluate(body,call)=(r,z) ->finish_or_error r ->step call z.
Proof.
intros M Ev Fr Ew Enter call Reuse Run Flow (Reg & Cold & Cache).
destruct Ew as(empty & Empty).
pose proof(proj1 Reg)as(hp & os & fs & warm & Layout).
change(owned_rollback_layout call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr & Al & Max & BsEnd & TxEnd & Fence & Msg & FF & _ & _ & _ & _ & _ & Gr & _).
pose proof(ep_entry_body x _ args body ls rt (proj1 M) Enter)as B.
assert(Decl:ep_bodyof(strlit "set_retdata")=function_body guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(Qz1238.entry_sok x _ args _ ls rt (proj1 M) Enter (strlit "n") One ltac:(vm_compute;reflexivity))as(val & N & Shape).
destruct(shaped_one val Shape)as(len & ->).
destruct(quiet_call_finishes_as_return x z (strlit "set_retdata") args (function_body guestFn_set_retdata) ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Run Flow)as(rv & ->).
assert(Arg:has_word call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(scratch_frame_slot_disjoint ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(decide(len=n2w 0))as[->|Nonzero].
+ destruct(clear_return_footprint call z ev empty rv Arg Ev Empty Run)as(Gl & W).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room call z hp M Ptr Dom Byte _ _ (conj Reg(conj Cold Cache))).
* now rewrite Gl.
* split;[intros;now rewrite Gl|intros a Low;apply W;apply Away;exact Low].
+ destruct(active_frame_read call ev 216 M Fr Ev ltac:(lia) eq_refl)as(cap & Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ refine(Reuse _ (ex_intro _ len(ex_intro _ cap(conj Arg(conj Cap(conj Nonzero ReuseCase))))) (conj Reg(conj Cold Cache))).
intros ->.
destruct(Qz1bce.retdata_arguments x _ _ ls rt (proj1 M) Enter)as(src & size & Args & _ & N2).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg;exfalso;apply Nonzero;unfold ValWord in N2,Arg;congruence. }
pose proof(returned_retdata_body_length call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct(fresh_retdata_body call z ev hp len cap rv (proj1 M) Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia) Arg Cap Grow Small Run)
as(Keys & Bounds & Destination & Used & Capacity & W).
set(top:=grown_retdata_heap hp len)in *.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Keys,FLOOKUP_UPDATE|
unfold top,grown_retdata_heap,heap_next;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|
now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
split.
* refine(registered_table_heap_frame call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE.
* refine(packet_cache_open start call z hp top bs pl rows n bo arr tx log buf msg fence first packet Frame _ Cold Cache).
now rewrite Keys,FLOOKUP_UPDATE.
Qed.
End Driver.

End ClearArea.
End Qz3ba0.

Module Qz3ba1.
Import Qz159 Qz3b80 Qz170f Qz4a Qz44f.
Import Qz4f Qzde Qzc Qz10.
Import Qzef6 Qzf0c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz46c Qz150a Qz1713 Qz16f3 Qz325 Qz1b3 Qz2c2 Qzde Qz8b1 Qz3de Qz473 Qz477 Qz18 Qze7a Qze67 Qz2ac Qz15af Qz31e Qz81 Qz8b8 Qz479 Qz54 Qz55 Qz3054 Qz234e Qz15bf Qze3 Qz5 Qz1710 Qz101f Qz17a Qz22e7.
Import Qz1716 Qz1483 Qz1010 Qz1b3d Qz1ea0 Qz2926.
Import Qz234a Qz234b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qz3056 Qz2349 Qz18c9 Qz1e.
Import Qz3 Qz1 Qz1336 Qz2027 Qz3057 Qz201a Qz3058 Qz1718 Qz123e Qz1719.
Import extra.
Import Qz3b95 Qz3b80 Qz3b85 Qz1ef9 Qz3b87.
Import Qz17c Qzddd Qz170f.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3b96.
Import Qz46d Qz2e2a Qz1727 Qz464 Qz46c Qz46e Qz3b97 Qz3b5 Qz2e2c.
Import Qz3b9c Qz3ba0.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Definition ordinary_other (f:funname) (args:list(exp 64)) (call z:S) :=
if bool_decide(f=strlit "set_retdata") then
args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z
else if bool_decide(f=strlit "rollback_child_access") then
(~exists child,has_word call(strlit "child")child /\snapshot_covers(memory call)child 168 264 /\snapshot_covers(memory call)child 176 272) ->step call z
else if bool_decide(f=strlit "incorporate_child_on_success") then
forall parent,active_child call parent ->frame_record parent ->~empty_merge_input call parent ->step call z
else step call z.

Definition ordinary_heavy_writers(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz325.finish_body en site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
match classify_finish f with
|finish_other=>ordinary_other f args call z
|finish_stack|finish_copy=>G call ->finish_layout x f args
|_=>True end.

Theorem ordinary_writers_from_heavy (en:S):
mapped en ->empty_word en ->
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) ->
ordinary_heavy_writers en ->
ordinary_finish_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en.
Proof.
intros M Empty (kid & rec & parent & HeadActive & Cur & Par & Fk & Fp) Calls site f args x body ls rt r z Pick Lex Here Enter call Body End Time.
pose proof(Calls site f args x body ls rt r z Pick Lex Here Enter Body End Time)as Site.
destruct(classify_finish f);try exact Site.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
destruct(finish_frame_lexical en x site kid rec parent(proj1 M) HeadActive Cur Par Fk Fp Lex)as(ev & Active & Placed).
unfold ordinary_other in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
exact(ordinary_retdata start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room x z args body ls rt r ev Mx Active Placed (reached_global_word _ _ _ _ _ At Empty) Enter Site Body End).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+ apply bool_decide_spec in UndoAccess;subst f.
destruct(quiet_call_finishes_as_return x z (strlit "rollback_child_access") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with (~?P0 ->_)=>destruct(classic P0)as[Matched|Different] end.
* destruct Matched as(child & Ch & Ac & St).
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
_ call z en _ M Inside (matched_access_frame call z child rv Mx Ch Ac St Body) Body).
* exact(Site Different).
+ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success;[|exact Site].
apply bool_decide_spec in Success;subst f.
destruct(quiet_call_finishes_as_return x z (strlit "incorporate_child_on_success") args body ls rt r (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
destruct(classic(empty_merge_input call ev))as[Zero|Other].
2:{ exact(Site ev Active Placed Other). }
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
_ call z en _ M Inside (proj1(empty_registered_merge call z ev rv Mx Active Placed Zero Body)) Body).
Qed.
End Driver.

End ClearArea.
End Qz3ba1.

Module Qz3ba2.
Import Qz3076.
Import Qz22e9 Qz22e7.
Import Qzfd3.
Import Qz3b9d Qz234a.
Import Qzf41 Qz16f5 Qz173.
Import Qz3b9e Qz1e6f Qz8b7 Qzd65 Qzd62.
Import Qz3b9f Qz33ba Qz31e7 Qzf0c Qz1765 Qz2c04 Qz150a.
Import Qz1f4d Qzf46 Qz1b4 Qz55.
Import Qze6b Qz31e Qz477 Qze67 Qz1718 Qz123e.
Import Qz1713 Qz16f3 Qz1b3d Qz1ea0 Qz1010 Qz201a Qz3058 Qz3056 Qz18c9 Qz2027 Qz3057 Qz1336 Qz1719.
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
Import Qzd65 Qz22e9 Qz184b Qz21f7 Qz8b7 Qzd4 Qz46c Qz46d Qz1 Qz1e6f Qz467 Qz325 Qz464 Qzf2 Qz1b3 Qz1b4 Qz3d1 Qz473 Qzf Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz306f Qz31bc Qz3076 Qz31c5 Qz234e Qz3059 Qz234b Qz3061 Qz234d Qz2fe6 Qz306b Qz3068 Qz15bf Qze3 Qz5 Qz670 Qz22e7.
Import Qz31cf Qz31d0 Qz1e Qz44f Qzd62.
Import Qz31d1.
Import Qz31c3 Qz248e Qz1981 Qz1377 Qzde.
Import Qz2349 Qz2341 Qz8b8 Qz182f Qzf0d Qz4f Qzddd Qz8b1 Qz3.
Import Qz31ce.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz31e5 Qz31e6 Qz2049 Qz2014 Qz2017 Qz1b6b Qz1714 Qz2926 Qzf51 Qz2f72 Qz60f Qz5d5 Qz4f Qz23 Qze6f.
Local Opaque guestAst.
Import Qz3ba1 Qz3ba0 Qz3b85 Qz1327.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Definition ordinary_rows_with (pub:S->Prop)(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz325.finish_body en site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
classify_finish f=finish_other ->f<>strlit "set_retdata" ->
if bool_decide(f=strlit "rollback_child_access") then
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
G call ->covered_reads dir (w2n arr+128) (w2n tx) owns call /\
(forall kid,active_child en kid ->child_message_links call kid msg)
else if bool_decide(f=strlit "incorporate_child_on_success") then
forall ev,active_child call ev ->frame_record ev ->~empty_merge_input call ev ->G call ->
G z
else if bool_decide(f=strlit "state_restore") then
G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first call
else f=strlit "create_finish" ->G call ->forall v,r=Some(panSem.Return v) ->
(forall kid rec,active_child en kid ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
payment_creation_record en bs tx msg fence first kid rec) /\
caller_table_links en /\pub call.

Definition ordinary_row_writers :=
ordinary_rows_with (ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

Lemma ordinary_rows_resolve (pub:S->Prop) (en:S):
mapped en ->ordinary_rows_with pub en ->
(forall call,reached Qz325.finish_body en (function_body guestFn_create_finish) call ->pub call ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->
ordinary_row_writers en.
Proof.
intros M Rows Resolve site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"));[exact Req|].
destruct(bool_decide(f=strlit "incorporate_child_on_success"));[exact Req|].
destruct(bool_decide(f=strlit "state_restore"));[exact Req|].
intros Name Live v Ret;destruct(Req Name Live v Ret)as(Rec & Links & Pub).
split;[exact Rec|split;[exact Links|];apply Resolve;[|exact Pub]].
subst f;pose proof(lreach_reached _ _ _ _ Lex)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;exact(reached_child _ _ _ _ _ _ Visit (site_child site _ args x _ ls rt Here Enter)).
Qed.

Definition ordinary_parent_layout (fin:S) child rec parent prev:=
finish_entry_facts fin child rec parent prev /\gas_cell fin parent 216=panSem.Word(n2w 0) /\
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid parent 216=panSem.Word(n2w 0)).

Lemma ordinary_writers_from_rows fin child rec parent prev:
(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
creation_journal_bounds bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
ordinary_parent_layout fin child rec parent prev ->
ordinary_row_writers fin ->
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns fin.
Proof.
intros Base Bounds Room (Facts & Zero & Creation) Rows.
assert(Bs:owns bs 80)by(apply Base;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Base;left;left;right;auto).
assert(Msg:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
pose proof Facts as(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut.
destruct(classify_finish f)eqn:Kind;try exact Logic.I.
- pose proof(classify_stack _ Kind)as Name;subst f;intros _;unfold finish_layout;rewrite Kind.
destruct(finish_push_writable_room fin x site args rec parent prev hp ew H1 H3 H5 H7 H11
(or_introl Zero) H10 H9 H15 H16 H17 H31 H32
(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap) end)
H34 H35 Lex Here)as(Parent & _ & Write).
exists parent;auto.
- pose proof(classify_copy _ Kind)as Name;subst f;intros _;unfold finish_layout;rewrite Kind.
exact(finish_copy_extent x z args body ls rt r (path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex)) Enter Eval End
(saved_finish_copy_above fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- destruct(decide(f=strlit "set_retdata"))as[->|Diff].
2:{ pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
2:{ assert(Name:f=strlit "create_finish").
{ apply NNPP;intro No.
assert(Other:f<>strlit "state_restore")by(intros ->;discriminate Undo).
pose proof(other_light f Allow Kind Other No)as Light.
unfold light_call in Light;rewrite Roll,Merge in Light.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret;[apply bool_decide_spec in Ret;contradiction|discriminate]. }
subst f;change(G call ->G z);intro Live.
pose proof(path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex))as Mx.
destruct(finish_frame_lexical fin x site child rec parent (proj1 H1) H2 H3 H4 H6 H7 Lex)as(ev & Active & Placed).
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
refine(ordinary_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
call z ev r Mx (Base _ _ (or_intror(conj eq_refl eq_refl))) Room Active Placed _ Eval End Cut Live).
intros v Ret;destruct(Req eq_refl Live v Ret)as(Record & Links & Publish).
destruct(payment_creation_at_finish fin x site args rec child bs tx msg fence first _ ls rt
(proj1 Mx) H3 H2 (Record child rec H2 H3) Lex Here Enter)as(Child & Key).
change(active_child x child)in Child;unfold active_child in Active,Child.
rewrite Active in Child;injection Child as <-;refine(conj Key(conj _ Publish)).
destruct(Record ev rec H2 H3)as(kind & pm & Tag & Field & _).
destruct(payment_creation_caller fin x site args rec kind ev pm H3 Tag H2 Field Lex Here)
as(_ & _ & Frame & _).
exact(caller_table_links_frame fin call Frame Links). }
apply bool_decide_spec in Undo;subst f.
pose proof(path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex))as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "state_restore") args body ls rt r
(proj1 Mx) restore_quiet Enter Eval End)as(rv & ->).
assert(B:body=function_body guestFn_state_restore)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;change(G call ->G z);intro Live.
exact(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Room call z rv Mx Base Bounds Eval Live (Req Live)). }
apply bool_decide_spec in Merge;subst f;exact Req. }
apply bool_decide_spec in Roll;subst f.
change((~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->G call ->G z).
intros Different Live.
destruct(Req Different Live)as(Limit & Links).
destruct(rollback_site_rows fin x child rec parent prev site args body ls rt Facts Lex Here Enter Different)
as(Ch & _ & h & ac & sk & Access & _).
pose proof(path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex))as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "rollback_child_access") args body ls rt r
(proj1 Mx) ltac:(vm_compute;reflexivity) Enter Eval End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;destruct Live as(Reg & Cold & Cache).
split.
- exact(ordinary_rollback_catalog call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (w2n arr+128) (w2n tx) z rv child h ac sk Mx Bs Tx Msg Ch H6 Access (Links child H2) Limit Eval Reg).
- exact(ordinary_access_cache start call z bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv
Mx Ch H6 Access (Links child H2) Eval Cold Cache). }
change(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->G call ->G z).
intros Nonliteral (len & room & Arg & Read & NZ & Fits).
destruct(finish_frame_lexical fin x site child rec parent (proj1 H1) H2 H3 H4 H6 H7 Lex)as(ev & Active & Placed).
pose proof(nonliteral_capacity fin x site args rec parent ev H1 H3 H5 H7 Zero H31
(fun ds a T E R=>proj1(H32 ds a T E R)) Creation H34 Lex Here Active Nonliteral)as Empty.
pose proof(path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex))as Mx.
rewrite(Qz1327.retdata_parent_read call ev 216 _ Mx Placed Active ltac:(cbn;auto) Empty)in Read.
injection Read as <-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia.
Qed.
End Driver.

End ClearArea.
End Qz3ba2.

Module Qz3ba3.
Import Qz21ab.
Import Qz107e Qz114a.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qzed2 Qz6a5 Qze96.

Import Qz31e2 Qz3076 Qz3055 Qz1342 Qz15bf Qz22e7 Qzd5a Qz1f45.
Import Qz31e3 Qz31e0.
Import Qz1c74 Qz32ba Qz8b7 Qzd65 Qz1386.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzc08 Qz1432 Qz1c09 Qz1f0a Qz3218 Qz3b80 Qz20d6 Qz1f38 Qz11ce Qz3242 Qzc0d.
Import Parameters.


Import Qz33c4 Qz2d24 Qz182f Qz1659.
Import Qz165a.
Import Qz33c2.
Lemma success_cache_kept (start s t:S) hp top bs pl rows n bo arr tx log buf msg fence first packet
:
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,extra_cache_word s bs a ->memory t a=memory s a) ->
preserves_reservations s t bs tx msg fence first ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Keep Frame
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h & Ptr & _ & _ & Low & Old).
pose proof(heap_fold s hp h H Ptr)as ->.
assert(New:live_cache t world item).
{ exists top;refine(conj Top(conj Al(conj(proj2 Grow)(conj Low
(cache_regions_frame s t hp top world item Old (proj1 Grow) W Dom Byte _))))).
intros b len a Reg C;apply Keep;right;exists world,item,b,len;auto. }
assert(P:cache_placed t world bs).
{ destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Old as(_ & (_ & Slot) & Size & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;left;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.

End ClearArea.
End Qz3ba3.

Module Qz3ba4.
Import Qz12fe.
Import Qz31bb Qz1321 Qz1342.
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
Import Qz2ef Qz1f47 Qz1f45 Qz1f46 Qz3 Qz1 Qz1719 Qz150a Qz2b2 Qzde Qz1376 Qz8b1 Qz2037 Qz1305 Qz473 Qz1323 Qz18 Qze67 Qz1350 Qz123e Qz1353 Qz31e Qz81 Qz3059 Qz15bf Qz1981 Qz5 Qz1010 Qz135b Qz134d Qz486 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qze93 Qz2fe7 Qz2fcd.
Import extra.
Import SourceSemantics.

Import Qzd65 Qz22e9 Qz182f Qz8b7 Qz2c2 Qze6f Qz248f Qz2fd9 Qz1659 Qz8f2 Qz6a5.
Import Qz33c3 Qz3ba3 Qz3068 Qz3218 Qz3b80 Qz1ef9 Qz107e.
Import Qz1318 Qz18c2 Qz18c3 Qz165a Qz18c4 Qz15bf Qze97 Qzc08 Qz670 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz2ac Qz31e Qz1010 Qz1 Qz150a Qzd4 Qzde Qz4f Qz378 Qz159 Qz3.
Open Scope N_scope.
Import Qz165a Qz134c Qz76 Qz1d0 Qz8b1 Qz2b2 Qz17c Qz18c1.
Import Qz18c8 Qz135b Qz135a Qz486 Qz4a Qz318 Qz18c5.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++success_heap_helpers).
Local Example body_checks:arena_check success_heap_table success=true /\
forallb(fun key=>forallb(Qz17c.entry_ok key merge_allow)(functions guestAst) &&
Qz17c.keeps_key key merge_allow success)log_registered_keys=true.
Proof. vm_compute;split;reflexivity. Qed.


Import Qz31bb Qz31e3 Qz3076 Qze3 Qz4f Qz31bc Qz2049 Qz1ea2 Qz3de Qz12fe Qz1342 Qz1659.
Section Body.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma ordinary_success (start en x z:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt r:
finish_entry_facts en child rec parent prev ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
lreach (function_body guestFn_finish_child) en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
Qz81.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links call ->
covered_reads dir (w2n arr+128) (w2n tx) owns call ->
forall ev,active_child x ev ->
(frame_record ev ->history_parent_packet bs tx msg fence first x ev) ->
(forall previous,packet_cache_gap msg x [(ev,previous)]) ->
creation_cache call bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start call bs arr tx msg fence first packet ->
registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
creation_cache z bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Facts Cover KeyGap Lex Here Enter call Body End R Reads ev Active Packet Clear Cold Exit.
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
pose proof(ordinary_success_cells bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles (Packet Placed) Clear Cold L Cover Visit Body)as Keep.
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intros key Inc;pose proof(proj1(forallb_forall _ _)(proj2 body_checks)key Inc)as OK.
apply andb_true_iff in OK as(Closed & Check);exact(Qz17c.run_keeps_key key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body). }
split.
- exact(proj1(success_registered_cells call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent
Mx L (proj1 R) (proj2 R) Reads Stop Align Grow Keys Dom Byte (fun a A=>Keep a (or_introl A)))).
- refine(success_cache_kept start call z hp top bs pl rows n bo arr tx log buf msg fence first packet
H Stop Align Grow Dom Byte (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) _
(fun a A=>Keep a (or_intror A)) _ Cold Exit).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (success,call) (proj1 Mx) eq_refl _ _ Body).
+ refine(layout_reservations call z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp top old fresh warm _
Stop Align Grow (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) Dom Byte _).
* destruct L as(Ptr & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
unfold runtime_lookup_layout;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros q I0;destruct(proj1 Gr q I0)as(Ready & Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg).
* intros a A;apply Keep;left;left;left;left;exact A.
Qed.
End Body.

End ClearArea.
End Qz3ba4.

Module Qz3ba5.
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
Import Qzd65 Qz21bc Qz280c Qz2544 Qz27f8 Qz2345 Qz182f Qz184b Qz236a Qz21f7 Qz1f4d Qz8b7 Qzd4 Qz3 Qz1 Qz1e6f Qz467 Qz325 Qz4a Qzde Qz8b1 Qz18 Qz81 Qz54 Qz55 Qz31c4 Qz31c6 Qz31c1 Qz31c3 Qz2349 Qz234b Qz2348 Qz248e Qz1981 Qz1377 Qze97 Qz1828 Qz5 Qz670 Qz3b9 Qz3c3 Qz233a Qz159 Qzddd Qz22e7 Qz4f.
Import Qz8f2 Qz2fd0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qz662 Qz233c Qz2345 Qz2346 Qz2025 Qzd4 Qz3 Qz1 Qz4a Qzde Qze50 Qz8b1 Qz473 Qz18 Qz15b0 Qz2ac Qz673 Qz81 Qz8b8 Qz55 Qz2348 Qz15bf Qze3 Qzf0d Qz670 Qz233a Qz159 Qzddd Qz22e7 Qz4f.

Import Qz31d2 Qz31ce.
Import Qz33d8 Qz11c8 Qz2fd0.
Import Qz33d9 Qz2fe2 Qz3076 Qz31e0 Qz267a Qz1c09 Qz3b80 Qz3068 Qz1f38 Qz1ef9 Qz107e ProtectedGlobal Qz17c Qz467 Qz1051.
Lemma returned_merge_inputs (start en sn mid last:T) parent child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->active_child en child ->frame_record child ->history_order en child ->
caller_table_links en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (history_setter_heap bs arr tx msg fence first) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (ordinary_setter_low start bs) ->
evaluate(Qz325.finish_body,en)=(result,last) ->lower<=clock last ->
returned_deposit en en mid child message ->
(exists target,gas_cell en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\reserved_address_key en bs tx msg fence first target) ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
process_cache_exit start en bs arr tx msg fence first packet ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
(forall t:T,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) ->
(forall w q,live_cache t w q ->live_cache en w q) ->
forall previous,packet_cache_gap msg t [(parent,previous)]) ->
(forall previous,packet_cache_gap msg mid [(parent,previous)]) /\
caller_table_links mid /\covered_reads dir (w2n arr+128) (w2n tx) owns mid.
Proof.
intros M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target Eq Exec Exit Read Gap.
destruct(normal_creation_words start en mid last child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target)as(Caller & Below & Band & High).
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
assert(Gl:globals sn=globals en)by exact(f_equal (@globals _ _) Eq).
split.
- refine(Gap mid High _).
intros other row Curr.
destruct Exit as(w & item & region & bytes & _ & _ & _ & _ & Space & Place & Cache & _).
pose proof Cache as(_ & _ & _ & _ & _ & Key & (_ & Slot) & _ & RoomW & _).
pose proof Curr as(_ & _ & _ & _ & _ & Key0 & _).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(creation_finish_prefix,sn)(proj1 Ms) eq_refl _ _ Exec)as Ws.
change(FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals sn)(strlit "ws"))in Ws.
rewrite Ws,Gl,Key in Key0;injection Key0 as <-.
assert(Same:item=row).
{ apply(descriptor_same en mid w item row Cache Curr).
destruct Place as(lo & hi & Min & tab & _ & _ & _ & _ & EqTab & Limit & _).
unfold gas_cell in Slot;rewrite EqTab in Slot;injection Slot as ->.
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->
gas_cell mid b i=gas_cell en b i).
{ intros b i L U;unfold gas_cell;apply(Below w Space);
rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i & I & Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst row;exact Cache.
- split;[exact Caller|].
destruct(deposit_prefix_growth en sn mid M Eq Exec)as(Dom & Grow).
destruct(evaluate_invariants _ _ _ _ Exec)as(_ & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) owns en mid M Read _ Dom (eq_trans Byte(f_equal (@be _ _)Eq)) _ _ Band).
+ intros h H;destruct(proj1 Reg)as(h0 & _ & _ & _ & P & _ & Max & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Grow (w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top & Ptr & G & _).
exists top;auto.
+ rewrite <-Gl;refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Exec);vm_compute;reflexivity.
+ rewrite <-Gl;refine(run_keeps_key (builder_index_name false) after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Exec);vm_compute;reflexivity.
Qed.

End ClearArea.
End Qz3ba5.

Module Qz3ba6.
Import Qz33b5 Qz1b3c Qz31b8.
Import Qz3076 Qz31e1 Qz31ea Qz2035 Qze50 Qzf04.
Import Qz3ba2.
Import Qz22e9 Qz22e7.
Import Qzfd3.
Import Qz3b9d Qz234a.
Import Qzf41 Qz16f5 Qz173.
Import Qz3b9e Qz1e6f Qz8b7 Qzd65 Qzd62.
Import Qz3b9f Qz33ba Qz31e7 Qzf0c Qz1765 Qz2c04 Qz150a.
Import Qz1f4d Qzf46 Qz1b4 Qz55.
Import Qze6b Qz31e Qz477 Qze67 Qz1718 Qz123e.
Import Qz1713 Qz16f3 Qz1b3d Qz1ea0 Qz1010 Qz201a Qz3058 Qz3056 Qz18c9 Qz2027 Qz3057 Qz1336 Qz1719.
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
Import Qzd65 Qz22e9 Qz184b Qz21f7 Qz8b7 Qzd4 Qz46c Qz46d Qz1 Qz1e6f Qz467 Qz325 Qz464 Qzf2 Qz1b3 Qz1b4 Qz3d1 Qz473 Qzf Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz306f Qz31bc Qz3076 Qz31c5 Qz234e Qz3059 Qz234b Qz3061 Qz234d Qz2fe6 Qz306b Qz3068 Qz15bf Qze3 Qz5 Qz670 Qz22e7.
Import Qz31cf Qz31d0 Qz1e Qz44f Qzd62.
Import Qz31d1.
Import Qz31c3 Qz248e Qz1981 Qz1377 Qzde.
Import Qz2349 Qz2341 Qz8b8 Qz182f Qzf0d Qz4f Qzddd Qz8b1 Qz3.
Import Qz31ce.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz31e5 Qz31e6 Qz2049 Qz2014 Qz2017 Qz1b6b Qz1714 Qz2926 Qzf51 Qz2f72 Qz60f Qz5d5 Qz4f Qz23 Qze6f.
Local Opaque guestAst.
Import Qz3ba1 Qz3ba0 Qz3b85 Qz1327.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz33c1 Qz31d2.
Import Qz3ba4 Qz31bb Qz3068 Qz8b7 Qzd65 Qz8f2.
Import Qz33c8.
Import Qz31bc.
Import Qz33c9.
Import Qz33ca Qz2544 Qz234a Qz233a.
Import Qz3ba5 Qz33d8 Qz3b80 Qz1c09.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma child_rows_at_entry en child rec parent prev result last:
evaluate(Qz325.finish_body,en)=(result,last) ->lower+1<=clock last ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_start bs pl rows n bo arr tx log buf dir msg fence first en ->
(forall b len,owns b len ->88<=w2n b /\24<=len) ->
finish_entry_facts en child rec parent prev ->
payment_finish_frames en bs tx msg fence first ->history_order en child ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
caller_table_links en ->
child_message_links en child msg ->
history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower ->
(forall t:S,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) ->
(forall w q,live_cache t w q ->live_cache en w q) ->
forall previous,packet_cache_gap msg t [(parent,previous)]) ->
process_cache_exit start en bs arr tx msg fence first packet ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (history_setter_heap bs arr tx msg fence first) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (ordinary_setter_low start bs) ->
(forall site x args ls,lreach Qz325.finish_body en site x ->calls_here site(strlit "state_restore")args ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first (set_locals ls(dec_clock x))) ->
ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns (fun _=>True) en.
Proof.
intros Body Time Covered Bounds Seed Sizes Facts Frames Order Owned Room Reg Publish Cover KeyGap Links Child Packed Through Exit Heap LowKeep Replay
site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
{ apply bool_decide_spec in Roll;subst f.
intros Changed Live.
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & Active & _).
pose proof(lreach_reached _ _ _ _ Lex)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qze50.reached_byte_order _ _ _ _ Path)as Byte.
assert(Site:covered_reads dir (w2n arr+128) (w2n tx) owns x /\child_message_links x child msg).
{ destruct(finish_rollback_message_reach en x site args Lex Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
2:{ exact(conj(covered_switch dir tx _ owns en ds M X Byte Mem Keys Covered)
(child_message_links_frame en ds child msg Mem Child)). }
pose proof(rollback_creation_failed en x site args child Active Lex Here Arm)as Fail.
destruct(finish_rollback_creation en x site args Lex Here Arm)as(sn & mid & ds & v & At & Eq & Ch & Run & _ & Mem & _ & Keys & -> & _).
assert(Failed:gas_cell mid child 160<>panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite <-Mem;exact Fail. }
assert(After:covered_reads dir (w2n arr+128) (w2n tx) owns mid /\child_message_links mid child msg).
{ destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(skip_branch sn mid value Kind0 ltac:(congruence) Run).
- rewrite (proj1 Qz1b3c.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;exact(conj(covered_same _ _ _ _ en sn Eq Covered)
(child_message_links_frame en sn child msg (f_equal memory Eq) Child)). }
destruct(classic(gas_cell sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
- exact(clean_creation_covered en sn mid last child rec parent prev result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Facts Frames Order Bounds Links Child Seed Owned Room Reg Covered Publish Body ltac:(lia) At Eq K Zero (eq_trans Ch Active) Run Failed).
- pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
exact(proj2(failed_creation_covered en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Bounds Links Child Fr Seed Sizes Covered Eq K (eq_trans Ch Active) Dirty Run)). }
destruct After as(C & L).
split;[|exact(child_message_links_frame mid _ child msg Mem L)].
assert(Sn:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
refine(covered_switch dir tx _ owns mid _ (mapped_preserved _ _ _ _ Run Sn) X _ Mem Keys C).
rewrite Byte,(Qzf04.evaluated_byte_order _ _ _ _ Run).
exact(f_equal (@be _ _)(eq_sym Eq)). }
split;[exact(covered_same _ _ _ _ x call eq_refl (proj1 Site))|].
intros kid A;unfold active_child in A;rewrite Active in A;injection A as <-.
exact(proj2 Site). }
destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
{ apply bool_decide_spec in Merge;intros e Act Fr Pop Live.
pose proof(Through en (fun _ _=>eq_refl) (fun _ _ L=>L))as EntryGap.
subst f;pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & Active & Cur & _ & ReadParent & _).
assert(Prefix:forall sn mid,lreach Qz325.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->memory x=memory mid ->
(forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->gas_cell mid kid 160=panSem.Word(n2w 0)) ->
(forall previous,packet_cache_gap msg mid [(parent,previous)]) /\
caller_table_links mid /\covered_reads dir (w2n arr+128) (w2n tx) owns mid).
{ intros sn mid Path Eq Ch Run Mem Clean.
destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(skip_branch sn mid value Kind0 ltac:(congruence) Run).
- rewrite (proj1 Qz1b3c.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;split;[|exact(conj(caller_table_links_frame en sn Eq Links)(covered_same _ _ _ _ en sn Eq Covered))].
intro prev0;change(packet_cache_gap msg (state_frame sn) [(parent,prev0)]);rewrite Eq;apply EntryGap. }
destruct(successful_creation_return en sn mid child rec parent prev bs pl rows n bo arr tx log buf dir floor msg fence first owns
Facts Frames Bounds Links Child Seed (proj1 Reg) Sizes Covered Path Eq K (eq_trans Ch Active) Run (Clean child Active))
as(message & Ret & Target).
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fc & _).
exact(returned_merge_inputs start en sn mid last parent child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M Active Fc Order Links Owned Room Reg Publish Heap LowKeep Body ltac:(lia) Ret Target Eq Run Exit Covered Through). }
pose proof(success_packet_gap en x site args rec parent msg M Cur ReadParent EntryGap Lex Here
(fun sn mid Path Eq Ch Run Mem Cl=>proj1(Prefix sn mid Path Eq Ch Run Mem Cl)) e Act)as Gap.
destruct(success_switch dir tx (w2n arr+128) owns en x site args M Covered Links Lex Here
(fun sn mid Path Eq Ch Run Mem Cl=>proj2(Prefix sn mid Path Eq Ch Run Mem Cl)))as(Caller & Reads).
exact(ordinary_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns
start en x z child rec parent prev site args body ls rt r Facts Cover KeyGap Lex Here Enter Eval End
(conj(proj1 Live)(caller_table_links_frame x call eq_refl Caller)) (covered_same _ _ _ _ x call eq_refl Reads) e Act (fun _=>Packed site args x body ls rt r z Lex Here Enter Eval End Cut
(conj(proj1 Live)(caller_table_links_frame x call eq_refl Caller)) e Act Fr Pop)
Gap (proj1(proj2 Live)) (proj2(proj2 Live))). }
destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
{ apply bool_decide_spec in Undo;subst f;intros _ _;exact(Replay site x args ls Lex Here). }
destruct Frames as(ev & slot & p & Ev & Slot & _ & _ & _ & Record).
intros _ _ _ _;split;[|exact(conj Links I)].
intros kid k A K;unfold active_child in A,Ev;rewrite Ev in A;injection A as <-.
rewrite Slot in K;injection K as <-;exact Record.
Qed.
End Driver.

End ClearArea.
End Qz3ba6.

Module Qz3ba7.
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
Import Qz21bc Qz1c09 Qz1f38 Qz21ab Qz8b7 Qz184e Qz1f4a Qz54 Qz22f1 Qz306c Qz3068 Qz30b6 Qz1981 Qz159.
Open Scope N_scope.


Import Qz30b7 Qz3218 Qz32fd Qz1f0a Qz182f Qzf0d Qzc08 Qz670 Qz8f2 Qzd52 Qz1659.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3158 Qz30b8 Qz308e Qz26ec.
Lemma ordinary_pin_return (start a b:S) bs pl rows n bo arr tx log buf msg fence first packet:
launch_preserves_pins a b bs pl rows n bo arr tx log buf msg fence first ->
preserves_regions a b bs tx msg fence first ->
creation_cache a bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start a bs arr tx msg fence first packet ->
creation_cache b bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start b bs arr tx msg fence first packet.
Proof.
intros (ws & kb & X & Bundle & Keep) Pass
(world & item & Loc & _ & Live & Journal & Group)
(u & q & owns & bytes & Fence & Gap & Owned & Size & Work & _ & L & Clear & Other & Tables).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp & Pin).
pose proof(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp a Pin))as At.
destruct(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp b (Keep stamp Pin))
as((_ & next & addr & rows0 & (Place & Prefix) & _) & New).
destruct(live_cache_unique a u q world item L Live)as(-> & ->).
destruct(live_cache_unique a ws (fst stamp) u q At L)as(-> & ->).
destruct(Pass _ Group)as(more & T & Incl).
split.
- exists ws,(fst stamp);exact(conj Loc(conj Place(conj New(conj Journal
(runtime_subset b bs tx msg fence first _ _ T Incl))))).
- destruct(Pass _ Tables)as(wide & R & Sub).
exists ws,(fst stamp),owns,bytes.
exact(conj Fence(conj Gap(conj Owned(conj Size(conj Work(conj Place(conj New(conj Clear(conj Other
(runtime_subset b bs tx msg fence first _ _ R Sub)))))))))).
Qed.

End ClearArea.
End Qz3ba7.

Module Qz3ba8.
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
Import Qz21bc Qz1c09 Qz1f38 Qz21ab Qz8b7 Qz184e Qz1f4a Qz54 Qz22f1 Qz306c Qz3068 Qz30b6 Qz1981 Qz159.
Open Scope N_scope.


Import Qz30b7 Qz3218 Qz32fd Qz1f0a Qz182f Qzf0d Qzc08 Qz670 Qz8f2 Qzd52 Qz1659.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The cache can move during SLOAD or SSTORE. Preserve the two intervals
   that matter at return and join the new arrays with the old packet. *)
Lemma ordinary_cache_motion (start s t:S) bs pl rows n bo arr tx log buf msg fence first packet frames:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->
w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
process_cache_exit start s bs arr tx msg fence first packet ->
preserves_regions s t bs tx msg fence first ->
cache_motion s t ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Low BA AT MP Ws
(world & item & owns & bytes & Fence & _ & Owned & Size & Work & _ & Live & (Gap & Area) & Old & Group)
Pass Motion ((w & next & Loc & Place & New & NewGroup) & Journal & _).
pose proof Live as(_ & _ & _ & _ & _ & Name & _).
pose proof New as(_ & _ & _ & _ & _ & Name' & _).
rewrite Ws,Name in Name';injection Name' as <-.
split.
{ exists world,next; exact(conj Loc(conj Place(conj New(conj (Journal _ _ New) NewGroup)))). }
pose proof Group as(hp & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
specialize(Motion hp world item next H Live New).
destruct(Pass _ Group)as(more & T & Incl).
pose proof(join_reservations t bs tx msg fence first _ _ T NewGroup)as Joined.
exists world,next,(fun b k=>more b k \/cache_ownership world next bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b k),bytes.
refine(conj (or_introl(Incl _ _ Fence)) (conj _ (conj (or_introl(Incl _ _ Owned)) (conj Size
(conj Work(conj Place(conj New(conj _ (conj _ Joined))))))))).
- intros b len Seg;exact(proj2(proj2(Loc b len Seg))).
- split.
2:{ intros p len Piece;destruct(Area p len Piece)as((Lo & Fit & Hi) & Apart0).
split;[exact(conj Lo(conj Fit Hi))|].
exact(Motion p len Lo Fit ltac:(lia) Apart0). }
intros b len Seg.
assert(C:forall c k,instance_segments item c k ->segment_apart bs (w2n arr+128-w2n bs)c k).
{ intros c k Sg;specialize(Gap c k Sg);unfold segment_apart;lia. }
pose proof(Motion bs (w2n arr+128-w2n bs) Low ltac:(lia) ltac:(lia) C b len Seg)as Apart.
unfold segment_apart in Apart;lia.
- intros b len Seg Upper;split;[|right;right;right;exact Seg].
destruct(Bounds _ _ Owned)as(Plo & _ & Phi).
assert(C:forall c k,instance_segments item c k ->segment_apart packet 96 c k).
{ intros c k Sg;destruct(Gap c k Sg)as[Early|Late].
- right;lia.
- pose proof(proj1(Old c k Sg Late))as Sep;unfold segment_apart in *;lia. }
pose proof(Motion packet 96 Plo ltac:(lia) ltac:(lia) C b len Seg)as Apart.
unfold segment_apart in *;lia.
Qed.

End ClearArea.
End Qz3ba8.

Module Qz3ba9.
Import Qz3ba7 Qz3158.
Import Qz24e7 Qz3156 Qz2489 Qz2e95.
Import Qz3380.
Import Qz3381.
Import Qz3382 Qz480.
Import Qz3383 Qz24bc Qz1b65 Qz20b3.
Import Qz3384.
Import Qz3068 Qz3387 Qz31db.
Import Qz24eb Qz3388 Qz2fa5 Qz22eb Qz673.
Import Qz3392 Qz127b.
Import Qz10d5 Qzdf7.
Import Qz473.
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
Import Qz22e9 Qz208f Qz2090 Qz8b7 Qz1 Qz1e6f Qz114a Qz188a Qz189f Qz1a9 Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qz15aa Qzf Qz1da Qz1374 Qz248f Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz3394 Qz2c04 Qz339b Qz234e Qz3061 Qz234d Qz248c Qz15bf Qz15c3 Qz5 Qz670 Qzc08 Qz1e Qz3b9 Qz159 Qz22e7 Qz4f.
Import Qz1aac Qz8f2.
Import Qz2f9d BBCopy Qz127b.
Import Qz339d Qz31db Qz3068.
Import Qz339e Qz2332 Qz22eb Qz2fa5 Qz2faa Qz2fac Qzd65 Qzf0d Qzd52 Qz2fd9 Qz30bd Qz23.
Import Qz339f Qz46d Qz46c Qz464 Qz2ac Qz18.
Import Qzde Qz3395 Qz2f7a.
Import Qz33a5 Qz33a6 Qz304c Qz1cfc Qz1631 Qz44f Qzf26.
Import Qz3076.
Import Qz33a2 Qz33a4 Qz5f7 Qz450 Qz5d5.
Import Qzd62 Qze3.
Import Qz332c Qz3290 Qz2f01.
Import Qz31ef.
Import Qz31ee.
Import Qz31e5.
Import Qz31f2.
Import Qz26ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1f3e Qz208f Qz2090 Qz1f4d Qz8b7 Qzf0c Qz46c Qz46d Qz1 Qz1e6f Qz464 Qz44f Qz1a9 Qz1b3 Qz1b4 Qz8b1 Qz15aa Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz55 Qz2fba Qz305f Qz305d Qz2f9d Qz234e Qz3059 Qz3061 Qz234d Qz2467 Qz2f9a Qz303c Qz30e4 Qz30ea Qz30e9 Qz2faa Qz2fac Qz2e2c Qz15bf Qz1dc1 Qz60b Qzf0d Qz5 Qzd2a Qz1e Qz3b9 Qz8f2 Qz22e7.
Import Qz3193 Qz2f7a Qz316a.
Import Qz206a Qz31b2.
Import Qz31b3 Qz306b Qz3060.
Import Qz31f3 Qz31d9 Qz31f0 Qz4f Qz23 Qz2097 Qz2092 Qz20f8 Qzf46 Qz2ac.
Import Qz3 Qze97 Qz3264 Qz3265 Qz3266 Qz3268 Qz3269 Qz326b Qz3270 Qz328d Qzd52.
Import Qz328e Qz328f Qz189a.
Import Qz234c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1d10 Qz1aac Qz1aad Qz33a0 Qz33a1 Qz332c Qz1528 Qz30bd Qz1e Qzde Qz8f2 Qzd52 Qz54 Qz150a.
Import SourceSemantics.

Import Qz3ba8 Qz133c Qz1899 Qz182f Qz3d1 Qz188a Qz3b85 Qz3b95 Qz311f Qz311a Qz3040 Qz3114 Qz313d Qz313c Qz2332 Qz1ef9 Qz17c Qz248c Qz30b7 Qz303c Qz3060 Qz21bc Qz2fb9 Qz1377 Qz1981 Qz189f Qz205d Qz1374 Qz31db Qz3039 Qz2f99.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition ordinary_storage_entry (start head pre:S) bs pl rows n bo arr tx log buf dir msg fence first
(owns:word 64->N->Prop) (Live:S->Prop):=
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live pre /\
storage_chains bs pl rows n bo arr tx log buf msg fence first pre /\
receipt_root_query head msg owns /\
exists sel,covered_reads dir (w2n arr+128) (w2n tx) sel pre /\
cache_clear_of sel pre /\forall p len,sel p len ->owns p len.

Theorem ordinary_storage_dispatch input ctxt s0 k lower (head pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
Qzf46.driver_prefix head pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
state_frame a=state_frame pre ->driver_stack_placed a ->
((w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)launch_bytes) ->
(List.In(w2n op)launch_bytes ->runtime_tables_owning b bs tx msg fence first owns ->caller_table_links b ->
launch_preserves_pins a b bs pl rows n bo arr tx log buf msg fence first) ->
(w2n op=85 ->forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->store_memory lower a ev rec) ->
(w2n op=255 ->forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->destruct_fields a ev rec) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
ordinary_storage_entry start head pre bs pl rows n bo arr tx log buf dir msg fence first owns G ->
G a ->G b.
Proof.
intros D start M Site U P Out Nib Sp Pl Bounds Gap Base Room Prefix On Cut Eq Stack Kind Launch Writes Fields Fetch E Time G
(Heads & Storage & Query & sel & ReadSel & Clear & Pick) Live.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre (eq_sym Eq) Live)as Pre.
pose proof Heads as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & Order0) & (Targets & _) & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
pose proof(Journal Prefix Pre a Eq)as(Tables & Sponge & Bl & End & Warm & Core & Caller & Jname & Jcap).
pose proof Warm as(e & r & aa & ak & _ & _ & _ & Links).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(proj1(proj1 Pre))as Rt.
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Fresh].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg pre ev rec tail Targets Chain Fresh)). }
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(executing_stack_floor pre ev rec X)as Small.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(Order:storage_key_order bs tx).
{ pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & SizeM & First & _).
split;[apply block_key_above_record|];lia. }
assert(Handler:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
payment_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a op lower).
{ intros wide Incl.
destruct Kind as[Byte|Start].
2:{ assert(Cases:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/ (w2n op=244 \/w2n op=250)).
{ unfold launch_bytes in Start;cbn[List.In]in Start;intuition congruence. }
destruct Cases as[Paid|[Paid|Quiet]].
{ pose proof(registered_creation_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space (proj2 Links) U P
BufA (readable_target_frame bs tx msg fence first pre a ev Eq Target) Paid Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold payment_handler.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_create")=function_body(opcode_decl 240))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_create2")=function_body(opcode_decl 245))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(registered_paid_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space (proj2 Links) U P
BufA (readable_target_frame bs tx msg fence first pre a ev Eq Target) Paid Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold payment_handler.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_call")=function_body(opcode_decl 241))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_callcode")=function_body(opcode_decl 242))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(registered_quiet_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space (proj2 Links) U P
BufA Quiet Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold payment_handler.
destruct Quiet as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_delegatecall")=function_body(opcode_decl 244))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_staticcall")=function_body(opcode_decl 250))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
}
destruct Byte as[IsSload|[IsStore|IsDestruct]].
- assert(Fetch84:eval a frame_opcode_fetch=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
unfold payment_handler;rewrite IsSload;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter At Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_sload")=function_body guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(registered_load_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
ws dir floor packet stop wide sel D Site Fetch84 E Xa Fr Space (proj2 Links) U P Time BufA Old
Caller (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Gap Bounds Room (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
call z res At eq_refl Run Good Reg)as(St & Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )].
- assert(Fetch85:eval a frame_opcode_fetch=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
unfold payment_handler;rewrite IsStore;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter At Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_sstore")=function_body guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(registered_store_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
((ev,rec)::tail) ws dir floor packet stop wide sel D Site Fetch85 E Xa Fr Space (proj2 Links) U P
Caller (readable_target_frame bs tx msg fence first pre a ev Eq Target) Time Bl Gap End Old
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl call z res At eq_refl Run Good Reg)as(Rz & St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(Fetch255:eval a frame_opcode_fetch=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
unfold payment_handler;rewrite IsDestruct;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter At Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_selfdestruct")=function_body guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(registered_destruct_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch255 E Xa Fr Space (proj2 Links) U P
Caller (readable_target_frame bs tx msg fence first pre a ev Eq Target) Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
call z res At eq_refl Run Good Reg)as(Rz & St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)packet_writers).
{ destruct Kind as[[->|[->| ->]]|Start];try(cbn;tauto).
destruct Start as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];cbn;tauto. }
assert(Transfer:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
runtime_tables_owning a bs tx msg fence first wide ->
registered_heap b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\caller_table_links b).
{ intros wide Incl T0.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a op lower Ma Writer (Handler wide Incl))as Leaf.
exact(proj1(payment_selected_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a b op lower
Fetch Ma (Incl _ _ (Base _ _ (or_intror(conj eq_refl eq_refl)))) Room Leaf E Time
(conj(conj(conj T0(proj2(proj1 Live))) Caller) Stack))). }
assert(Move:preserves_regions a b bs tx msg fence first).
{ intros Q T0;pose proof(join_reservations a bs tx msg fence first owns Q (proj1(proj1 Live)) T0)as Both.
eexists;split;[exact(proj1(proj1(Transfer _ (fun _ _ H=>or_introl H) Both)))|intros;now right]. }
destruct(Transfer owns (fun _ _ H=>H)(proj1(proj1 Live)))as(Reg & Linked).
split;[exact Reg|].
destruct Kind as[Byte|Start].
2:{ exact(ordinary_pin_return start a b bs pl rows n bo arr tx log buf msg fence first packet
(Launch Start (proj1 Reg) Linked) Move (proj1(proj2 Live))(proj2(proj2 Live))). }
assert(Post:storage_head bs pl rows n bo arr tx log buf msg fence first b ((ev,rec)::tail) /\cache_motion a b).
{ destruct Byte as[IsRead|[Store|Destruct]].
- assert(ActiveAt:forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->
steady_live start head bs pl rows n bo arr tx log buf msg fence first G x ->
forall z,state_frame z=state_frame x ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first z).
{ intros x Past _ _ ((Lx & (_ & _ & _ & J) & _) & _) z F.
destruct(J Past Lx z F)as(_ & _ & _ & _ & Act & _);exact Act. }
pose proof(packet_load_step input ctxt s0 k head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(steady_live start head bs pl rows n bo arr tx log buf msg fence first G) D U P ActiveAt
(steady_load start head bs pl rows n bo arr tx log buf msg fence first G lower))as Step.
destruct(Step pre Prefix On ltac:(lia) (conj(conj Pre(conj Heads Storage))(conj Keys Targets)) a b op Eq Site Fetch E Time Move
ltac:(rewrite IsRead;cbn;intuition discriminate) root stack ev rec tail l Nest Chain AllRes Xa Buf IsRead)as(_ & Obs & Keep).
unfold w2w in Fetch;rewrite IsRead in Fetch.
exact(load_storage_head input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Fetch E Move Nest Xa Res Old
(stationary_back a b root stack ev rec tail l Nest Xa Obs Keep)).
- specialize(Writes Store ev rec Entry Fr Space).
unfold w2w in Fetch;rewrite Store in Fetch.
destruct(store_storage_packets input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Core Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old)as(_ & Obs & Keep).
exact(store_storage_head input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old
(stationary_back a b root stack ev rec tail l Nest Xa Obs Keep)).
- unfold w2w in Fetch;rewrite Destruct in Fetch.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
pose proof T as(hp & _ & _ & _ & Ptr & _).
destruct(destruct_storage_head input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch E Time Layout (proj2(proj2(proj2 Links))) (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Jname (Fields Destruct ev rec Entry Fr Space) Bl End Ca Nest Xa Ptr BufA Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(receipt_order_frame pre a Eq Order0)(packet_stack_frame pre a msg Eq Pack)
(packet_owner_frame pre a bs tx msg fence first Eq Owned) Move Old)as(_ & Post & Motion).
exact(conj Post Motion). }
pose proof Bounds as(_ & LB & BA & AT & _).
change(2701132496<=w2n bs)in Sponge.
exact(ordinary_cache_motion start a b bs pl rows n bo arr tx log buf msg fence first packet ((ev,rec)::tail)
ltac:(lia) ltac:(lia) AT Room (run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,a)(proj1 Ma)eq_refl _ _ E)
(proj2(proj2 Live)) Move (proj2 Post)(proj1 Post)).
Qed.

End ClearArea.
End Qz3ba9.

Module Qz3baa.
Import Qz21ab.
Import Qz107e Qz114a.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qzed2 Qz6a5 Qze96.

Import Qz31e2 Qz3076 Qz3055 Qz1342 Qz15bf Qz22e7 Qzd5a Qz1f45.
Import Qz31e3 Qz31e0.
Import Qz1c74 Qz32ba Qz8b7 Qzd65 Qz1386.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzc08 Qz1432 Qz1c09 Qz1f0a Qz3218 Qz3b80 Qz20d6 Qz1f38 Qz11ce Qz3242 Qzc0d.
Import Parameters.


Import Qz33c4 Qz2d24 Qz182f Qz1659.
Import Qz165a.

Import Qzc09 Qz11c8.
(* A preserving writer may change the heap pointer. The protected order
   array itself bounds the table at the new pointer. *)
Lemma cache_after_reserved_writes (start s t:S) bs pl rows n bo arr tx log buf msg fence first packet:
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
preserves_reservations s t bs tx msg fence first ->
(forall more,runtime_tables_owning s bs tx msg fence first more ->
forall b l watch,more b l ->w2n arr+128<=w2n b ->contained_word b l watch ->
memory t watch=memory s watch) ->
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->
witness_cache_after_workspaces start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory t a=memory s a) ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Dom Byte W Frame Upper Below
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h & Ptr & _ & _ & Low & Old).
pose proof Old as(Name & (_ & Slot) & _ & Fit & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
specialize(Below world Name Work).
assert(P:cache_placed t world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Fit).
intros;apply Below;lia. }
assert(New:live_cache t world item).
{ destruct(Frame _ Group)as(top & os & fs & ws & H & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Bound:w2n(array_order(table_arrays_at item))+(array_capacity(table_arrays_at item)+1)*8<=w2n top).
{ refine(proj2(proj2(Bounds (array_order(table_arrays_at item)) ((array_capacity(table_arrays_at item)+1)*8) _))).
right;right;right;right;right;auto. }
assert(R:witness_storage_cache s top world item).
{ destruct Old as(Nm & Slot0 & Size & Older & Base & Width & Wide & Half & Ak & An & Ao & _ & Shape).
exact(conj Nm(conj Slot0(conj Size(conj Older(conj Base(conj Width(conj Wide(conj Half(conj Ak(conj An(conj Ao(conj Bound Shape)))))))))))). }
exists top;refine(conj H(conj Al(conj Max(conj Low
(cache_regions_frame s t top top world item R (N.le_refl _) W Dom Byte _))))).
intros b len a Reg C.
destruct Reg as[(-> & ->)|Seg].
- apply Below;unfold contained_word in C;lia.
- destruct(proj1 Gap b len Seg)as[Early|Late].
+ pose proof(instance_span s h item b len Ready Seg).
apply Below;unfold contained_word in C;lia.
+ exact(Upper _ Group b len a (or_intror(or_intror Seg)) Late C). }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.

End ClearArea.
End Qz3baa.

Module Qz3bab.
Import Qz21ab Qz208f Qz15af Qz1c12 Qz1c09 Qz22e9.
Import Qze3.
Import Qz1899.
Import Qz1.
Import Qz3 Qz1376 Qz4a.
Import Qzf0d.
Import Qz2489.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2f01 BBCopy Qz20ab Qz20ae Qz20b3 Qz241d Qz182f Qz1f47 Qzd4 Qz1893 Qz189f Qzd7b Qz1a9 Qz3d1 Qz127b Qz18 Qz1374 Qz2ac Qz1b65 Qz1b67 Qz81 Qz54 Qz55 Qz3039 Qz248b Qz24bc Qz248c Qz2488 Qz1981 Qz1377 Qz5 Qz1e Qz159 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1f51 Qz20b3 Qz1f4d Qz150a Qz188a Qzde Qz8b1 Qz2c04 Qz31dc Qz33a3 Qz332c Qz2c.
Import lemmas.
Import asm.
Import list.
Import extra.


Import Qz33a4 Qz2f99 Qz3b85 Qz3068 Qz3115 Qz22f1 Qz3218 Qz1f0a Qz1c13 Qz1f34 Qz1f38 Qz26ec Qz3b80 Qz234e Qz15bf Qze97 Qz8b7 Qz8f2 Qzd65 Qz670 Qz159 Qz4f Qz3baa Qz2347 Qz22e7.
Import ListNotations.

Definition ordinary_log_entry (start pre:S)bs tx msg fence first dir:=
caller_table_links pre /\packet_full_head start pre /\receipt_packet_stack pre msg /\
packet_owner pre bs tx msg fence first /\guest_arenas pre /\
history_read_limit pre dir (w2n tx) /\
forall ev rec tail,current_chain pre ev rec tail ->packet_cache_gap msg pre ((ev,rec)::tail).

Theorem ordinary_log_dispatch (start pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (op:word 8) lower:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
List.In(w2n op)log_bytes ->state_frame a=state_frame pre ->
banked_buffer_head start pre ->ordinary_log_entry start pre bs tx msg fence first dir ->
copy_ready a ->driver_stack_placed a ->
owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n(block_key_address bs) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros M Site In Same Bank (Links & Full & Floor & Own & Arena & Limit & Gap) Copy Stack Owned Room Bound Fetch Call Cut G
(Reg & (world & item & Loc & Placed & Cache & Journal & Group) &
(u & q & more & bytes & Region & MsgGap & Packet & Size & Work & Place & L & Away & Clear & Tables)).
destruct(live_cache_unique a world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)packet_writers)by(destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto).
assert(Transfer:forall wide:word 64->N->Prop,wide packet(w2n stop-w2n packet) ->
runtime_tables_owning a bs tx msg fence first wide ->
registered_heap b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros wide P T.
pose proof(packet_log_handler start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide op lower
M Site In Same Bank Full Floor Own Arena Copy Limit)as Handler.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a op lower Ma Writer Handler)as Leaf.
exact(proj1(proj1(payment_selected_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a b op lower
Fetch Ma P Room Leaf Call Cut (conj(conj(conj T(proj2 Reg))(caller_table_links_frame pre a Same Links)) Stack)))). }
assert(Move:forall X,runtime_tables_owning a bs tx msg fence first X ->runtime_tables_owning b bs tx msg fence first X).
{ intros X T;pose proof(join_reservations a bs tx msg fence first owns X (proj1 Reg) T)as Both.
exact(runtime_subset b bs tx msg fence first X _ (proj1(Transfer _ (or_introl Owned) Both))(fun p k H=>or_intror H)). }
split;[exact(Transfer owns Owned(proj1 Reg))|].
assert(Key:cache_key_apart world item bs /\w2n world+40<=w2n bs).
{ pose proof Cache as(top & _ & _ & _ & _ & _ & (_ & Tab) & _ & Fit & _).
pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold gas_cell in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
split;[|lia].
intros p len [(-> & ->)|Seg];unfold segment_apart;[lia|].
destruct(Loc p len Seg)as([Low|High] & _);lia. }
destruct Key as(Apart & Small).
assert(Prefix:cache_prefix a world item (block_key_address bs) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ refine(cache_owned_return a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len R;specialize(Apart p len R);unfold segment_apart in *;lia. }
destruct Bank as(ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _).
assert(Chain:current_chain pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Inv) & _).
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Floor Own)
ev rec tail Chain ev rec (or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Ia:xinv ev rec tail l a)by(change(xinv ev rec tail l (state_frame a));now rewrite Same).
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Same).
assert(Aa:guest_arenas a)by(change(guest_arenas(state_frame a));now rewrite Same).
assert(Ga:packet_cache_gap msg a ((ev,rec)::tail)).
{ change(packet_cache_gap msg (state_frame a) ((ev,rec)::tail));rewrite Same;exact(Gap ev rec tail Chain). }
destruct(receipt_log_cache start a b root stack ev rec tail l (w2n op) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first world item (block_key_address bs)
M Site Range Fetch Nest Ia Ba Aa Copy (reserved_log_transfer pre a bs tx msg fence first ev Same Res) Ga Small Loc Prefix Placed Call)as(Pl & Li).
split.
- exists world,item;exact(conj Loc(conj Pl(conj Li(conj Journal(Move _ Group))))).
- exists world,item,more,bytes;exact(conj Region(conj MsgGap(conj Packet(conj Size(conj Work(conj Pl(conj Li(conj Away(conj Clear(Move _ Tables)))))))))).
Qed.

End ClearArea.
End Qz3bab.

Module Qz3bac.
Import Qze97 Qz1ef9.
Import Qz55 Qzdde Qz107e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qze6b Qz1cfc Qz21bc Qz21be Qz1eff Qz1f02 Qz1cfe Qz1f00 Qz8b7 Qze68 Qz1 Qz1c1f Qze05 Qz450 Qz44f Qz4a Qzde Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qz1374 Qze6a Qz2ac Qz5d5 Qze93 Qz81 Qz129a Qz54 Qz32c9 Qz32ca Qze3 Qzf0d Qz5 Qz1cf9 Qz1e Qz1577 Qz1c58 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz234e Qz3076 Qz32b5 Qz15bf Qz22e7 Qz1576 Qz670 Qz159.
Import Qz33dc Qz3b9c Qz3baa Qz3b95 Qz3b85 Qz338c Qz11c8 Qz17c Qz182f Qz170f.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma cache_frame s t:state_frame t=state_frame s ->Ready s ->Ready t.
Proof.
intros Same (A & C);split.
- exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same A).
- exact(live_child_frame initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t Same C).
Qed.

Lemma cache_stack stmt s t fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow (Init & C);split.
- exact(account_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room stmt s t fuel r Static M Fr Run Flow Init).
- destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr (proj2 Init) Run Flow)as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B
(stack_phrase_ws stmt s t fuel r Static M Run Flow) _ C).
split;[intros i I;apply Keys;apply in_or_app;now right|exact W].
Qed.

Lemma cache_operand s t:mapped s ->operand_heap s t ->startup_stack t ev rec ->Ready s ->Ready t.
Proof.
intros M Op St (R & C);split.
- exact(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t M Op St R).
- destruct Op as(K & D & B & W).
pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B _ _ C).
+ now rewrite K.
+ split;[intros;now rewrite K|exact W].
Qed.

Theorem cache_account_tail input ctxt s0 k fb T chg (ext:bool) h t r lower root stack tail l (builder:Qz8b7.builder_region) a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz1e.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->

(forall en z v aa ak,
reached fb h (account_lookup_body ext) en ->reached Qz1e.entry_call start (account_lookup_body ext) en ->lower<=clock z ->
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
as[(Final & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(cache_operand h t Ms Done (proj1(proj1(proj2(proj2 Final)))) Init)|apply(cache_frame l1 t F1)].
pose proof(cache_operand h u1 Ms Keep1 (proj1(proj1(proj2(proj2 B1)))) Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(cache_frame l2 l1 F2).
pose proof(cache_operand u1 u2 M1 Keep2 (proj1(proj1(proj2(proj2 B2)))) Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Final & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(cache_operand u2 l2 M2 Done (proj1(proj1(proj2(proj2 Final)))) Rows2)|apply(cache_frame l3 l2 F3)].
pose proof(cache_operand u2 u3 M2 Keep3 (proj1(proj1(proj2(proj2 B3)))) Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(cache_stack chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(cache_stack chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1e.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
assert(Rows5:Ready u5).
{ pose proof(registered_warm_local bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR (proj1(proj1 Rows4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(history_warm_keeps u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 Rows4)as(Reg & Cold & Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(bal_warm,u4)(proj1 M4)eq_refl _ _ E5)
(fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O) _ Cold Cache).
intros world _ (Front & _) addr Lo Hi.
assert(Base:runtime_message_tables u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88) addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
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
apply(cache_frame last l3 Ft).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia) Ben Kaddr Body (cache_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(cache_stack T u6 last 3 r Ct (path_mapped _ _ _ _ Ms Next) Fr Tail Lf
(cache_frame z u6 eq_refl HZ)).
Qed.
End Account.

End ClearArea.
End Qz3bac.

Module Qz3bad.
Import Qze1.
Import Qz33df.
Import Qz33cb Qz33d2 Qz3b84 Qz1ef9.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd65 Qz8b7 Qz1b0b Qz1e6f Qz450 Qzd62 Qz44f Qz23 Qz18 Qz5d5 Qz673 Qz81 Qz2349 Qz33d3 Qz33cf Qz304c Qz5 Qz1e Qz8f2 Qz1631.
Import Qz33d4 Qz33d5 Qz31d1 Qz31d0 Qz31cf Qz15bf Qzf0d Qz670 Qz1 Qz182f Qz1659.
Import Qz3 Qz22e7.
Import Qz159 Qz4f Qz2ac.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import Qz3baa Qz3b9d Qz3b85 Qz33d7 Qz1ef9 Qz11c8 Qz17c Qze3 Qz54.
Import finite_map.
Import HostMemory.

Import Qz33de Qz33ce Qz32c3 Qz32c2 Qz22eb Qz26ec Qz12bc Qz32c9 Qz1342.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start (function_body guestFn_get_account) en ->reached Qz1e.entry_call start (function_body guestFn_get_account) en ->
evaluate((function_body guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

has_word en(strlit "addr")key ->w2n(block_key_address bs)+59<=w2n tx ->w2n bs<=w2n arr+128 ->readable_key bs tx msg fence first en key ->
lookup_indexes en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
caller_table_links en ->G en ->caller_table_links mid /\G mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Base Query Ix G Links (Reg & Cold & Cache).
destruct(ordinary_getter_words input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links)as(R & L & Low).
split;[exact L|split;[exact R|]].
assert(Frame:preserves_reservations en mid bs tx msg fence first).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(join_reservations en bs tx msg fence first owns more (proj1 Reg) T)as Both.
destruct(ordinary_getter_words input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room (fun p l Q=>or_introl(Included p l Q)) Arg Gap Query
(conj Both(proj2 Reg)) Links)as(Rw & _).
exact(runtime_subset mid bs tx msg fence first more wide (proj1 Rw)(fun p l H=>or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Root)as M.
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_get_account,en) M eq_refl _ _ Run)
Frame _ (fun world _=>Low world) Cold Cache).
intros more T b len a O H (Lo & Hi).
pose proof(readable_key_reads bs tx msg fence first en key Query (proj2(proj2 Ix)))as Read.
refine(history_getter_tracked input ctxt s0 k en mid val lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Root U P Run Time ltac:(lia) key Read Arg Ix more T a _).
split;[lia|exists b,len;exact(conj O(conj Lo Hi))].
Qed.

End ClearArea.
End Qz3bad.

Module Qz3bae.
Import Qze1.
Import Qz33df.
Import Qz33cb Qz33d2 Qz3b84 Qz1ef9.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd65 Qz8b7 Qz1b0b Qz1e6f Qz450 Qzd62 Qz44f Qz23 Qz18 Qz5d5 Qz673 Qz81 Qz2349 Qz33d3 Qz33cf Qz304c Qz5 Qz1e Qz8f2 Qz1631.
Import Qz33d4 Qz33d5 Qz31d1 Qz31d0 Qz31cf Qz15bf Qzf0d Qz670 Qz1 Qz182f Qz1659.
Import Qz3 Qz22e7.
Import Qz159 Qz4f Qz2ac.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import Qz3baa Qz3b9d Qz3b85 Qz33d7 Qz1ef9 Qz11c8 Qz17c Qze3 Qz54.
Import finite_map.
Import HostMemory.

Import Qz33de Qz33ce Qz32c3 Qz32c2 Qz22eb Qz26ec Qz12bc Qz32c9 Qz1342.

Import Qz33e1.

Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem ordinary_get_code_cache (start en mid:state 64 HostMemory.HostMemory) val bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
evaluate(function_body guestFn_get_code,en)=(Some(panSem.Return val),mid) ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
caller_table_links en ->G en ->caller_table_links mid /\G mid.
Proof.
intros M Sk Early Bounds Room Included Run G Links (Reg & Cold & Cache).
destruct(ordinary_get_code_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Included Room Bounds en mid val M Sk Early (conj Reg Links) Run)as((R & L) & Low).
split;[exact L|split;[exact R|]].
assert(Both:forall more,runtime_tables_owning en bs tx msg fence first more ->
runtime_tables_owning mid bs tx msg fence first more /\
forall b len a,more b len ->contained_word b len a ->w2n arr+128<=w2n a ->memory mid a=memory en a).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(join_reservations en bs tx msg fence first owns more (proj1 Reg) T)as All.
destruct(ordinary_get_code_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p l Q=>or_introl(Included p l Q)) Room Bounds en mid val M Sk Early (conj(conj All(proj2 Reg)) Links) Run)
as((Rw & _) & Keep).
split;[exact(runtime_subset mid bs tx msg fence first more wide (proj1 Rw)(fun p l H=>or_intror H))|].
intros b len a O C H;exact(Keep b len a (or_intror O) C (or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_get_code,en) (proj1 M) eq_refl _ _ Run)
(fun more T=>proj1(Both more T)) _ _ Cold Cache).
- intros more T b len a O Hi C;exact(proj2(Both more T)b len a O C (N.le_trans _ _ _ Hi(proj1 C))).
- intros world _ (Front & _) a Lo Hi.
refine(Low (n2w 88)(w2n bs+80-88)a _ _ (or_introl Hi)).
+ apply Included;left;left;left;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia.
Qed.

End ClearArea.
End Qz3bae.

Module Qz3baf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1280 Qz1cfc Qz2221 Qz2a47 Qz182f Qz8b7 Qz3 Qz1 Qz1d01 Qz44f Qz23 Qz1299 Qz1296 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz54 Qz32cb Qz32cc Qz32c9 Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz173 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz32c1 Qz32ce Qz32b3 Qz32b7 Qz1e6f Qz15bf Qz22e7 Qz304c Qzd62 Qzd65 Qz1631.
Import Qz3bad Qz3bae Qz3b85 Qz3b95 Qz22e9 Qz2fd9 Qz26ec.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.

Theorem ordinary_external_cache input ctxt s0 k ex ef v lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
let Live:=fun x=>caller_table_links x /\Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start x in
Live ex ->Live ef.
Proof.
intros D start (out & Init & Path) U P Time Nib Sp Pl Early Addr Hi Fit Run Live Gex.
assert(Move:forall s t,state_frame t=state_frame s ->Live s ->Live t).
{ intros s t E (L & C);exact(conj(caller_table_links_frame s t E L)
(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t E C)). }
pose proof(Qze3.reached_trans _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Move ex en eq_refl Gex)as Gen.
pose proof(receipt_lookup_indexes en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(runtime_subset en bs tx msg fence first _ owns (proj1(proj1(proj2 Gen))) (fun p l Q=>Cover p l(or_introl Q))) (proj1 Gen) ltac:(lia))as Ix.
pose proof(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target
D U P Nib Sp Pl ltac:(lia) ltac:(lia)
(ex_intro _ out(conj Init(Qze3.reached_trans _ _ _ _ _ _ Path In)))
(Qze3.reached_trans _ _ _ _ _ _ At In) Body ltac:(lia) Room Cover eq_refl ltac:(lia) ltac:(lia) (or_introl(or_intror(conj Hi Fit))) Ix (proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(exists [(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.

pose proof(Move z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof(proj1(proj1(proj2 Ge2))) as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(ordinary_get_code_cache start en2 z2 v2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Me2 Sk Early Bounds Room Cover Body2 (proj1 Ge2) (proj2 Ge2))as G2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }

apply(Move u2 last2 Final).
exact(Move z2 u2 eq_refl G2).
Qed.
End Lookup.

End ClearArea.
End Qz3baf.

Module Qz3bb0.
Import Qze93.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz1f02 Qz1f04 Qz22ad Qz1f00 Qz12d2 Qz8b7 Qze68 Qzd4 Qz1 Qz450 Qzc14 Qz127b Qz23 Qz1305 Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qz1374 Qze6a Qz2ac Qz5d5 Qz81 Qz54 Qz32cb Qz32ca Qz679 Qze3 Qz5 Qz1e Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz338c.
Import Qz234e Qz3076 Qz32b5 Qz15bf Qz22e7 Qz1576 Qz670 Qz159.
Import Qz3bac Qz3b9c Qz3baa Qz3b85 Qz11c8 Qz17c Qz182f Qz170f Qze97 Qz1ef9 Qz32ca.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Theorem ordinary_copy_charge input ctxt s0 k q h t r lower root stack tail l (builder:builder_region) a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
{ left;exact(conj Done(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h t Ms H (proj1(proj1(proj2(proj2 Done)))) Init)). }
pose proof(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h u3 Ms H3 (proj1(proj1(proj2(proj2 B3)))) Init)as W3.
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec l3 t F3
(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_charge u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_charge u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1e.entry_call start copy_warm u4).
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
{ pose proof(registered_warm_local bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c (strlit "acc") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR (proj1(proj1 W4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(history_warm_keeps u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 W4)as(Reg & Cold & Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(copy_warm,u4)(proj1 M4)eq_refl _ _ E5)
(fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O) _ Cold Cache).
intros world _ (Front & _) addr Lo Hi.
assert(Base:runtime_message_tables u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88) addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
Qed.
End Account.

End ClearArea.
End Qz3bb0.

Module Qz3bb1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz1f04 Qz1f07 Qz21a5 Qz165e Qz12d2 Qze68 Qzd4 Qz3 Qz1b25 Qzf98 Qz1f06 Qz4a Qz127b Qz1abc Qz473 Qz1aff Qz477 Qz1b51 Qz18 Qz1374 Qze6a Qz1b1e Qz1c51 Qz2ac Qz31e Qz81 Qz479 Qz55 Qz32cb Qz1ef4 Qz5 Qz1cf9 Qzdde Qz1e Qz12c1 Qz159 Qz173 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz338c Qze93 Qz1051 Qz107e.
Import Qz234e Qz3076 Qz32b5 Qz15bf Qz22e7 Qz1576 Qz670 Qz159.
Import Qz3bac Qz3b9c Qz3baa Qz3b85 Qz11c8 Qz17c Qz182f Qz170f Qze97 Qz1ef9 Qz32ca.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma ordinary_copy_expand (start x t o:S) root stack tail l (builder:Qz8b7.builder_region) a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Ready x ->Ready t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).

assert(All:forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
}
intros (W & C);split.
2:{ pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x t hp M Ptr Dom Be
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(expand_body,u)(proj1 M)eq_refl _ _ Body) _ C).
split;[exact All|exact Low]. }
exact(account_older bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be All Low (proj1 Sz) W).
Qed.
End Account.

End ClearArea.
End Qz3bb1.

Module Qz3bb2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz1f04 Qz1f07 Qz21a5 Qz165e Qz12d2 Qze68 Qzd4 Qz3 Qz1b25 Qzf98 Qz1f06 Qz4a Qz127b Qz1abc Qz473 Qz1aff Qz477 Qz1b51 Qz18 Qz1374 Qze6a Qz1b1e Qz1c51 Qz2ac Qz31e Qz81 Qz479 Qz55 Qz32cb Qz1ef4 Qz5 Qz1cf9 Qzdde Qz1e Qz12c1 Qz159 Qz173 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import HostMemory.
Import Qz338c Qze93 Qz1c48 Qz1483 Qz1010 Qz60c Qz479.
Import Qz234e Qz3076 Qz32b5 Qz15bf Qz22e7 Qz1576 Qz670 Qz159.
Import Qz3bac Qz3b9c Qz3baa Qz3b85 Qz11c8 Qz17c Qz182f Qz170f Qze97 Qz1ef9 Qz32ca.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let CacheLive:=Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\CacheLive s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Context (h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack ((ev,rec)::tail).
Definition copy_end_ready (x:S):=
rj_inv h ev rec tail l bs tx msg fence first x /\placed_frame_buffer x ev /\Ready x.
Lemma ordinary_buffer_end (x z:S) args p ls rt r:
mapped x ->copy_end_ready x ->copy_span x ev args ->
Qz81.entry_call x(strlit "buffer_read")args p ls rt ->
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
- exact(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room x z Mx
(conj G(conj D(conj B Low))) (proj1(proj1(proj1 Jz))) Cell).
Qed.

Lemma ordinary_copy_end (x z:S) r:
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
(conj(buffer_data_transfer s t ev E Fp)(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room s t Ms
(conj(f_equal snd E)(conj D(conj H (fun a _=>f_equal (fun mem=>mem a) (f_equal fst E:memory t=memory s))))) (proj1(proj1(proj1 It))) K))). }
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
exact(ordinary_buffer_end u y args p ls rt o Mu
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
exact(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.

End ClearArea.
End Qz3bb2.

Module Qz3bb3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1cfc Qz1f04 Qz1f05 Qz20bb Qz20c0 Qz20c1 Qz1f07 Qz1d02 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qze05 Qzf98 Qz1d05 Qz44f Qz4a Qz127b Qz23 Qz473 Qz1aff Qz1b51 Qz1bef Qz24ec Qz18 Qz186f Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz55 Qz32cb Qz3389 Qz338a Qz338b Qz1ef4 Qz679 Qze3 Qz5 Qz1e Qz12c1 Qz8f2 Qz173 Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz338d Qz338e Qz338f Qze93 Qz8b7.
Import Qz3390 Qz1d05 Qz1e6f Qzdf7 Qz8f2.
Import Qz304c.
Import Qz55 Qzdde Qz107e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qze6b Qz1cfc Qz21bc Qz21be Qz1eff Qz1f02 Qz1cfe Qz1f00 Qz8b7 Qze68 Qz1 Qz1c1f Qze05 Qz450 Qz44f Qz4a Qzde Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qz1374 Qze6a Qz2ac Qz5d5 Qze93 Qz81 Qz129a Qz54 Qz32c9 Qz32ca Qze3 Qzf0d Qz5 Qz1cf9 Qz1e Qz1577 Qz1c58 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz234e Qz3076 Qz32b5 Qz15bf Qz22e7 Qz1576 Qz670 Qz159.

Import Qz32c1 Qz1c5a Qz36e Qz2b5 Qzd65 Qzd62 Qz1631 Qz1d2a Qz44f Qz23 Qz3.
Import Qz3391 Qz338c Qz20ba.
Import Qz3bac Qz3baf Qz3b85 Qz3bb0 Qz3bb1 Qz3bb2.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.



Theorem ordinary_copy_handler input ctxt s0 k lower h root stack tail l aa ak fb z0 r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start fb h ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

fb=function_body guestFn_op_extcodecopy ->copy_ready h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z0) ->finish_or_error r ->lower<=clock z0 ->
let G:=Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Ready h /\G h) ->Ready z0 /\G z0.
Proof.

intros D start U P Nib Sp Pl Bounds Order Early (out & Init & Path) Room Sub -> Copy Buf Bh Run Good Low G Rh.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Init Path)as Root.
set(fb:=function_body guestFn_op_extcodecopy)in *.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).

destruct(ordinary_copy_charge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k copy_after_warm h z0 r lower root stack tail l builder aa ak
D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ exact(proj2 Done). }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached Qz1e.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(ordinary_copy_expand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv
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

pose proof(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec y en Frame WatchY)as WatchEn.
assert(O:under_output start (function_body guestFn_ext_code_of) en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path In)). }
pose proof(ready_external_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub
CodeSite ltac:(lia) Ben Kaddr Body (proj1 WatchEn))as ReadyZ.
pose proof(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en z v lower _ D O U P ltac:(lia) Nib Sp Pl Early Kaddr Hi Fit Body
(conj(proj1(proj2(proj1(proj1 WatchEn))))(proj2 WatchEn)))as Gz.
pose proof(conj ReadyZ (proj2 Gz))as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(copy_ready_span h ev rec Mh Fr Gap (proj1(proj1(proj1(proj2 Bh)))) Buf Copy h eq_refl
(seen_journal_cells h ev (proj1 Mh) Warm Code) u Next site args w Here AtCall Bw). }

destruct(ordinary_copy_end bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room h root stack tail l N u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(rj_frame z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz
(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec z u eq_refl WatchZ)))
Span Tail Good)as(_ & _ & Field).
exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec fin z0 (eq_trans F Ft) Field).
Qed.
End Account.

End ClearArea.
End Qz3bb3.

Module Qz3bb4.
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
Import Qz47f Qze6b Qz4f5 Qz1d06 Qz1bf8 Qz1c48 Qz1c24 Qz1c27 Qz1c26 Qzd4 Qz3 Qz1 Qz1d10 Qz2ee Qz3c9 Qz1899 Qz188a Qz152d Qz1387 Qz1528 Qz1a9 Qz4a Qzde Qz1c23 Qz23 Qz1aac Qz1aad Qzd52 Qz473 Qz1aff Qz1019 Qz1ef3 Qz18 Qzdf7 Qz1aee Qz2c Qz2ac Qz10 Qz81 Qzf19 Qz54 Qz55 Qz1d07 Qz1483 Qz165f Qz5 Qz1c5c Qz1010 Qz1e Qzc Qz1895 Qz8f2 Qz6ac Qze63 Qz4f.
Import Qz1ef4 Qz21e1 Qze97.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Import Qz22e9 Qz17c Qz175d Qz1bc Qz2c2 Qz8b1 Qz18 Qz1da Qz10 Qz15af Qz54 Qz234e Qz2348 Qz1576 Qz1759 Qz15bf Qz15c3 Qz2e4 Qz5 Qzc Qz159 Qzddd Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import HostMemory.
Import Qz3b95 Qz3b85 Qz1ef9 Qz3b87.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3b9c Qz186f.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

(* Both exits of a routed opcode keep the cache. The error handler
   writes scratch words, disjoint from the heap even after growth. *)
Lemma ordinary_routed_cache (a out:S) ev rec op name body:
(exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP guest_table name=Some([], (body,One)) ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall h y r,reached frame_dispatch_call a body h ->
state_frame h=state_frame a ->evaluate(body,h)=(r,y) ->finish_or_error r ->
lower<=clock y ->G h ->startup_stack y ev rec /\G y) ->
evaluate(frame_dispatch_call,a)=(None,out) ->lower<=clock out ->G a ->G out.
Proof.
intros Route Lookup Fetch M Fe Gap Low Body Call Time Live.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry frame_dispatch_call a a out _(proj1 M)(reached_root _ _) Fetch Call)as Dispatch.
set(P:=fun x:S=>startup_stack x ev rec /\G x).
assert(Pcl:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF (St & R);split;[change(startup_stack(state_frame y)ev rec);now rewrite SF|exact(move x y SF R)]. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen frame_dispatch_call a en z op _ _ ret Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen frame_dispatch_call a en z op _ _ exn Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(move z (set_locals(locals a)z) eq_refl (proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Rz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
pose proof(proj1(proj1 Rz))as(hp & os & fs & warm & Ptr & _).
apply(move u out End).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room entry u hp Mz Ptr Dom Byte _ _ (move z entry eq_refl Rz)).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry) (proj1 Mz) eq_refl _ _ Exec).
+ split;[exact Keys|intros p Bound;apply Words;lia].
Qed.
End Driver.

End ClearArea.
End Qz3bb4.

Module Qz3bb5.
Import Qz22e9.
Import Qz3 Qzd4 Qz1.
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
Import Qz22eb Qz2559 Qz24fa Qz1899 Qz188a Qz44f Qz1a9 Qzde Qz1c5a Qz1c23 Qz23 Qz12bc Qz1aff Qz24eb Qz18 Qz186f Qz2c Qz2ac Qz2e7a Qz24f9 Qz2e79 Qz5d5 Qz81 Qz55 Qz32c9 Qz1ef4 Qz21e2 Qze3 Qzf0d Qz5 Qz670 Qz1cf9 Qz2f02 Qz1e Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz32c1 Qz32c2 Qz32c3 Qz304c Qzd65 Qzd62 Qz8b7 Qz15bf Qz22e7 Qz1631 Qz32b7 Qz234e Qz1576 Qz1577 Qz8f2 Qz26ec Qze93 Qz473 Qz1e6f Qz54 Qz188a.

Import Qz33dc Qz3b9c Qz3bad Qz3b85 Qz3b95 Qz170f.
Section Self.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.

Theorem ordinary_selfbalance_handler input ctxt s0 k lower (h t:S) ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
under_output start (function_body guestFn_op_selfbalance) h ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
executing_stack_state h ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
let CacheLive:=Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(caller_table_links h /\CacheLive h) ->evaluate(function_body guestFn_op_selfbalance,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
executing_stack_state t ev rec /\(caller_table_links t /\CacheLive t).
Proof.
intros D start builder U P (out & Init & Path) Nib SpongePl Pl (BL & LB & BA & AT & AF) GapKey St Fr Gap Ix T CacheLive Rh Body Good Low.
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
(fun x=>executing_stack_state x ev rec /\(caller_table_links x /\CacheLive x)) (reached_root _ _) Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q))) _ _ _ (conj St Rh) Body Good).
- intros x y Eq (Stx & Rx);split.
+ change(executing_stack_state(state_frame y)ev rec);now rewrite Eq.
+ split.
* exact(Qz22e9.caller_table_links_frame x y Eq (proj1 Rx)).
* exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x y Eq (proj2 Rx)).
- intros stmt x y o fuel Check Mx (Stx & Rx) Step Flow.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr (proj1 Stx) Step Flow)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom & _ & Bt & _).
split.
+ assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(below_slot x ev rec _ Fr Gap Stx L)as(Clear & _ & Cell).
exact(proj1(phrase_cell stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+ pose proof(proj1(proj1(proj2 Rx)))as(hp & os & fs & wm & H & _ & Max & _).
assert(K:forall i,List.In i catalog_opcode_keys ->FLOOKUP(globals y)i=FLOOKUP(globals x)i).
{ intros i I;apply Keys;apply in_or_app;now right. }
split.
* refine(proj2(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
Mx Own Room Dom Bt H K _ (conj(proj1(proj2 Rx))(proj1 Rx)))).
intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
* refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Own Room x y hp Mx H Dom Bt (stack_phrase_ws stmt x y fuel o Check Mx Step Flow) _ (proj2 Rx)).
split;[exact K|exact W].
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
exact(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia) ltac:(lia) O Hit Get ltac:(lia) Room Cover Arg GapKey ltac:(lia)
(readable_key_regions bs tx msg fence first h en target Pass Key) (proj2 EnIx) (proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.

End ClearArea.
End Qz3bb5.

Module Qz3bb6.
Import Qz3baf Qz10d5.
Import Qz3390 Qz1d05 Qz1e6f Qzdf7 Qz8f2.
Import Qz304c.
Import Qz55 Qzdde Qz107e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qze6b Qz1cfc Qz21bc Qz21be Qz1eff Qz1f02 Qz1cfe Qz1f00 Qz8b7 Qze68 Qz1 Qz1c1f Qze05 Qz450 Qz44f Qz4a Qzde Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qz1374 Qze6a Qz2ac Qz5d5 Qze93 Qz81 Qz129a Qz54 Qz32c9 Qz32ca Qze3 Qzf0d Qz5 Qz1cf9 Qz1e Qz1577 Qz1c58 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz234e Qz3076 Qz32b5 Qz15bf Qz22e7 Qz1576 Qz670 Qz159.

Import Qz32c1 Qz1c5a Qz36e Qz2b5 Qzd65 Qzd62 Qz1631 Qz1d2a Qz44f Qz23 Qz3.
Import Qz3391 Qz338c Qz20ba.
Import Qz3bac Qz3bad Qz3b85.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.


Theorem ordinary_balance_handler input ctxt s0 k lower h root stack tail l aa ak fb z r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start fb h ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(fb=function_body guestFn_op_balance \/fb=function_body guestFn_op_extcodehash \/fb=function_body guestFn_op_extcodesize) ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z) ->finish_or_error r ->lower<=clock z ->
let Live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Ready h /\Live h) ->Ready z /\ Live z.
Proof.
intros D start U P Nib Sponge Pl Bounds Early (out & Init & In) Room Sub Kind Bh Run Good Time Live Rh.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Core:forall en t v a b,
reached fb h (function_body guestFn_get_account) en ->
reached Qz1e.entry_call start (function_body guestFn_get_account) en ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),t) ->
(Ready en /\Live en) ->Ready t /\Live t).
{ intros en t v a b Site Root Low Inv Key Body (Re & Ce).
assert(Origin:under_output start (function_body guestFn_get_account) en)
by exact(ex_intro _ out(conj Init(Qze3.reached_trans _ _ _ _ _ _ In Site))).
split.
- exact(ready_balance_getter bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia) ltac:(lia) ltac:(lia) Origin Room Sub Root Low Inv Key Body Re).
- pose proof Inv as(N & Ien & _ & Ix & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t v _
D U P Nib Sponge Pl ltac:(lia) ltac:(lia) Origin Root Body Low Room Sub Key ltac:(lia) ltac:(lia)
(or_introl(or_intror(conj Hi Fit))) Ix (proj1(proj2(proj1 Re))) Ce)). }
destruct Kind as[->|[->| ->]].
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ bal_tail bal_charge false h z r lower root stack tail l _ aa ak
D op_balance_shape (proj1 account_tails_checked) account_charge_checked Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time Core).
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ Qz1cfc.hash_tail bal_charge false h z r lower root stack tail l _ aa ak
D op_extcodehash_shape (proj2 account_tails_checked) account_charge_checked Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time Core).
- refine(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ size_tail size_charge true h z r lower root stack tail l _ aa ak
D op_extcodesize_shape (proj1 size_checks) (proj2 size_checks) Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time _).
intros en t v a b Site Root Low Inv Key Body (Re & Ce).
assert(Origin:under_output start (function_body guestFn_ext_code_of) en)
by exact(ex_intro _ out(conj Init(Qze3.reached_trans _ _ _ _ _ _ In Site))).
pose proof(proj1(proj1 Ce))as(hp & os & fs & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
assert(Order:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
split.
+ exact(ready_external_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early Origin Room Sub Root Low Inv Key Body Re).
+ pose proof Inv as(N & Ien & _ & Ix & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en t v lower _ D Origin U P Low Nib Sponge Pl Early Key Hi Fit Body (conj(proj1(proj2(proj1 Re))) Ce))).
Qed.
End Account.

End ClearArea.
End Qz3bb6.

Module Qz3bb7.
Import Qz3bb3 BBCopy Qz127b Qz10d5 Qzdf7.
Import Qz8b1.
Import Qz22e9.
Import Qz3 Qzd4 Qz1.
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
Import Qz22eb Qz2559 Qz24fa Qz1899 Qz188a Qz44f Qz1a9 Qzde Qz1c5a Qz1c23 Qz23 Qz12bc Qz1aff Qz24eb Qz18 Qz186f Qz2c Qz2ac Qz2e7a Qz24f9 Qz2e79 Qz5d5 Qz81 Qz55 Qz32c9 Qz1ef4 Qz21e2 Qze3 Qzf0d Qz5 Qz670 Qz1cf9 Qz2f02 Qz1e Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz32c1 Qz32c2 Qz32c3 Qz304c Qzd65 Qzd62 Qz8b7 Qz15bf Qz22e7 Qz1631 Qz32b7 Qz234e Qz1576 Qz1577 Qz8f2 Qz26ec Qze93 Qz473 Qz1e6f Qz54 Qz188a.

Import Qz33dc Qz3b9c Qz3bad Qz3b95 Qz170f.

Import Qz1f4d Qz1374 Qz3bb4 Qz3bb5 Qz2fd9 Qz1c5c.


Import Qz1cfc Qz3bb6 Qz3076.


Import Qz33ef Qz33a0 Qz22f0 Qz3baa Qz11c8 Qz17c Qz152d Qz1528 Qz1aac Qz1aad Qz1d10 Qz182f Qz1c26 Qze97 Qz670 Qzd52 Qz1659 Qz1ef9 Qz1387 Qz1019 Qz1895 Qz3b85.
Import Parameters.

Theorem ordinary_tstore_dispatch input ctxt s0 k lower (pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call a ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->creation_journal_names a log ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
state_frame a=state_frame pre ->caller_table_links pre ->banked_buffer_head start pre ->
eval a frame_opcode_fetch=Some(ValWord(n2w 93)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start M0 Site Bounds KeyGap Names Base Room Equal Links (ev & rec & tail & root & stack & X & Nest & _) Fetch Call Cut G Ga.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Floor.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(initialized_dispatch_key_bounds input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hi).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k a _ _ D Site (reached_root _ _))as(bs0 & B & K0).
rewrite Bs in B;injection B as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In 93 simple_ops)by(cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec 93 _ _ (simple_route 93 Simple)(simple_fn 93 Simple) Fetch M Fr Gap Floor _ Call Cut Ga).
intros h y r At Frame Body Good Tick (Reg & Cold & Cache).
change(reached frame_dispatch_call a (function_body guestFn_op_tstore) h)in At.
change(evaluate(function_body guestFn_op_tstore,h)=(r,y))in Body.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Hit.
pose proof(eq_trans Frame Equal)as E.
pose proof(caller_table_links_frame pre h E Links)as L.
pose proof(executing_stack_data pre h ev rec (f_equal (@memory_globals _) E) X)as St.
assert(Gl:globals h=globals a)by exact(f_equal (@globals _ _) Frame).
assert(J:creation_journal_names h log)by(unfold creation_journal_names;rewrite Gl;exact Names).
rewrite <-Gl in Key,K0.
assert(Keep:forall more,runtime_tables_owning h bs tx msg fence first more ->
registered_heap y bs pl rows n bo arr tx log buf ws dir floor msg fence first more packet(w2n stop-w2n packet) /\startup_stack y ev rec).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(join_reservations h bs tx msg fence first owns more (proj1 Reg) T)as All.
destruct(registered_tstore bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p l Q=>or_introl(Base p l Q)) Room Bounds start h y ev rec kb r M0 Hit Fr Gap Key Lo Hi KeyGap J K0 Order
(proj1 St)(conj(conj All(proj2 Reg)) L) Body Good)as(((Rw & Cat) & _) & End).
exact(conj(conj(runtime_subset y bs tx msg fence first more wide Rw(fun p l H=>or_intror H)) Cat) End). }
destruct(Keep owns (proj1 Reg))as(R & End);split;[exact End|split;[exact R|]].
assert(Msg:runtime_message_tables h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)
by(exact(runtime_subset h bs tx msg fence first _ owns (proj1 Reg) (fun p len A=>Base p len(or_introl A)))).
pose proof(key_apart_actual h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Msg Apart))as Ready.
pose proof Bounds as(BL & LB & BA & AT & _).
pose proof(proj1 Order)as BK.
change(w2n hp<=scratchStart)in Top.
assert(W:forall addr,w2n kb+32<=w2n addr ->ordinary_journal_word h bs tx log msg fence first addr ->memory y addr=memory h addr).
{ intros addr Past Mode.
assert(Small:w2n addr+8<=scratchStart).
{ destruct Mode as(more & p & len & (top & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound) & O & _ & Cell).
pose proof(proj2(proj2(Bound p len O)))as Limit;change(w2n top<=scratchStart)in Lim;unfold contained_word in Cell;lia. }
destruct(below_slot h ev rec addr Fr Gap St Small)as(Clear & _ & Live).
exact(proj2(proj2(ordinary_transient_packet_body h y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M0 Hit) Ready (proj1(proj1 St)) Fr Gap Key ltac:(lia) BL ltac:(lia)
(proj1 J)(proj2 J) K0 Order Floor St Body Good ltac:(lia) Past Clear Live Mode))). }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes start h y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_op_tstore,h) (proj1(path_mapped _ _ _ _ M0 Hit)) eq_refl _ _ Body)
(fun more T=>proj1(proj1(Keep more T))) _ _ Cold Cache).
- intros more T p len addr O High Cell;pose proof(proj1 Cell).
apply W;[lia|exists more,p,len;split;[exact T|split;[exact O|split;[split;[right;lia|lia]|exact Cell]]]].
- intros world Name _ addr From To.
rewrite Gl in Name,Key.
pose proof(proj2(dispatch_witness_workspace input ctxt s0 k a world kb D Site Name Key)).
apply W;[lia|exists owns,(n2w 88),(w2n bs+80-88);split;[exact(proj1 Reg)|split]].
+ apply Base;left;left;left;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

End ClearArea.
End Qz3bb7.

Module Qz3bb8.
Import Qz3bb3 BBCopy Qz127b Qz10d5 Qzdf7.
Import Qz8b1.
Import Qz22e9.
Import Qz3 Qzd4 Qz1.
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
Import Qz22eb Qz2559 Qz24fa Qz1899 Qz188a Qz44f Qz1a9 Qzde Qz1c5a Qz1c23 Qz23 Qz12bc Qz1aff Qz24eb Qz18 Qz186f Qz2c Qz2ac Qz2e7a Qz24f9 Qz2e79 Qz5d5 Qz81 Qz55 Qz32c9 Qz1ef4 Qz21e2 Qze3 Qzf0d Qz5 Qz670 Qz1cf9 Qz2f02 Qz1e Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz32c1 Qz32c2 Qz32c3 Qz304c Qzd65 Qzd62 Qz8b7 Qz15bf Qz22e7 Qz1631 Qz32b7 Qz234e Qz1576 Qz1577 Qz8f2 Qz26ec Qze93 Qz473 Qz1e6f Qz54 Qz188a.

Import Qz33dc Qz3b9c Qz3bad Qz3b85 Qz3b95 Qz170f.

Import Qz1f4d Qz1374 Qz3bb4 Qz3bb5 Qz2fd9 Qz1c5c.


Import Qz1cfc Qz3bb6 Qz3076.

Definition ordinary_balance_entry (pre:S) bs pl rows n bo arr tx log buf dir msg fence first owns :=
caller_table_links pre /\covered_reads dir (w2n arr+128) (w2n tx) owns pre /\
exists root stack ev rec tail l aa ak,
bal_inv pre root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak pre.

Theorem ordinary_balance_dispatch input ctxt s0 k lower (pre a b:S) op bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
under_output start frame_dispatch_call a ->mapped a ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n bo ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
state_frame a=state_frame pre ->
ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns ->
banked_buffer_head start pre ->(op=60 ->copy_ready a) ->
(op=60 \/(op=49 \/op=63 \/op=59)) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start U P (out & Init & Reach) M Nib Sponge Pl Bounds Key Base Room Equal
(Links & Covered & root & stack & ev & rec & tail & l & aa & ak & Inv) Bank Copy Byte Fetch Call Time G Ga.
pose proof Inv as(Nest & ( (X & _) & _) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In op simple_ops)by(destruct Byte as[->|[->|[->| ->]]];cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec op _ _ (simple_route op Simple)(simple_fn op Simple) Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
pose proof(bal_inv_frame pre pre h root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak E Inv)
as(N & (Xh & Res & _) & Handles).
pose proof(caller_table_links_frame pre h E Links)as L.
pose proof(covered_same dir (w2n arr+128) (w2n tx) owns pre h E Covered)as C.
pose proof Bounds as(_ & _ & BA & _).
destruct Byte as[IsCopy|Byte].
{ subst op.
destruct Bank as(e & d & rest & rt & st & ((Act & _) & _) & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 X))as Act0;unfold active_child in Act,Act0;rewrite Act0 in Act;injection Act as <-.
assert(Bf:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);now rewrite E).
assert(Cp:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Frame.
apply(Copy eq_refl);change(active_child(state_frame h)child)in A;now rewrite Frame in A. }
pose proof(proj1(proj1 Gh))as(hp & os & fs & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
pose proof Bounds as(_ & _ & _ & AT & _).
assert(Order:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
destruct(ordinary_copy_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds Order ltac:(lia)
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At))) Room Base eq_refl Cp Bf
(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles)) Body Good Low
(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh))) Gh))as((_ & Stack) & Post).
exact(conj Stack Post). }
assert(Kind:function_body(simple_decl op)=function_body guestFn_op_balance \/function_body(simple_decl op)=function_body guestFn_op_extcodehash \/function_body(simple_decl op)=function_body guestFn_op_extcodesize)
by(destruct Byte as[->|[->| ->]];[left|right;left|right;right];reflexivity).
destruct(ordinary_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds ltac:(lia)
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At))) Room Base Kind
(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles)) Body Good Low
(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh))) Gh))as((_ & Stack) & Post).
exact(conj Stack Post).
Qed.

End ClearArea.
End Qz3bb8.

Module Qz3bb9.
Import Qz8b1.
Import Qz22e9.
Import Qz3 Qzd4 Qz1.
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
Import Qz22eb Qz2559 Qz24fa Qz1899 Qz188a Qz44f Qz1a9 Qzde Qz1c5a Qz1c23 Qz23 Qz12bc Qz1aff Qz24eb Qz18 Qz186f Qz2c Qz2ac Qz2e7a Qz24f9 Qz2e79 Qz5d5 Qz81 Qz55 Qz32c9 Qz1ef4 Qz21e2 Qze3 Qzf0d Qz5 Qz670 Qz1cf9 Qz2f02 Qz1e Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz32c1 Qz32c2 Qz32c3 Qz304c Qzd65 Qzd62 Qz8b7 Qz15bf Qz22e7 Qz1631 Qz32b7 Qz234e Qz1576 Qz1577 Qz8f2 Qz26ec Qze93 Qz473 Qz1e6f Qz54 Qz188a.

Import Qz33dc Qz3b9c Qz3bad Qz3b85 Qz3b95 Qz170f.

Import Qz1f4d Qz1374 Qz3bb4 Qz3bb5 Qz2fd9 Qz1c5c.

Theorem ordinary_self_dispatch input ctxt s0 k lower (pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
under_output start frame_dispatch_call a ->mapped a ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n bo ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
banked_buffer_head start pre ->state_frame a=state_frame pre ->
caller_table_links pre ->(forall ev,active_child pre ev ->readable_target bs tx msg fence first pre ev) ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start U P (out & Init & Reach) M Nib Sponge Pl Bounds Key Base Room
(ev & rec & tail & root & stack & X & Nest & _) Equal Links Target Fetch Call Time G Ga.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec 71 _ _ (simple_route 71 (or_introl eq_refl))(simple_fn 71 (or_introl eq_refl)) Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
assert(St:executing_stack_state h ev rec)by(change(executing_stack_state(state_frame h)ev rec);now rewrite E).
pose proof(caller_table_links_frame pre h E Links)as L.
pose proof Bounds as(_ & _ & BA & End & _).
assert(K:w2n(block_key_address bs)+59<=w2n tx)by lia.
pose proof(receipt_lookup_indexes h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(runtime_subset h bs tx msg fence first _ owns (proj1(proj1 Gh))(fun p len R=>Base p len(or_introl R))) L K)as Ix.
destruct(ordinary_selfbalance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Base Room
input ctxt s0 k lower h y ev rec r D U P
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At))) Nib Sponge Pl Bounds K St Fr Gap Ix
(readable_target_frame bs tx msg fence first pre h ev E (Target ev(proj1(proj1 X))))
(conj L Gh) Body Good Low)as(Stack & _ & Post).
exact(conj (proj1 Stack) Post).
Qed.

End ClearArea.
End Qz3bb9.

Module Qz3bba.
Import Qz33cb Qz33d2 Qz3b84 Qz1ef9.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd65 Qz8b7 Qz1b0b Qz1e6f Qz450 Qzd62 Qz44f Qz23 Qz18 Qz5d5 Qz673 Qz81 Qz2349 Qz33d3 Qz33cf Qz304c Qz5 Qz1e Qz8f2 Qz1631.
Import Qz33d4 Qz33d5 Qz31d1 Qz31d0 Qz31cf Qz15bf Qzf0d Qz670 Qz1 Qz182f Qz1659.
Import Qz3 Qz22e7.
Import Qz159 Qz4f Qz2ac.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import Qz3baa Qz3b9d Qz3b85 Qz33d7 Qz1ef9 Qz11c8 Qz17c Qze3 Qz54.
Import finite_map.
Import HostMemory.

Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem ordinary_code_from_inputs input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->protected b size) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->

under_output start (function_body guestFn_create_finish) en ->
reached Qz1e.entry_call start (function_body guestFn_create_finish) en ->w2n msg+176<=w2n packet ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop protected en.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut Links Live.
destruct Live as(Reg & Cold & Cache).
assert(J:journal_code(function_body guestFn_create_finish))by(split;reflexivity).
pose proof(payment_code_publications input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut (conj Reg Links))as(New & _).
split;[exact New|].
destruct(history_publication_heap input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut Reg Links)as(Frame & Upper).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Mx.
refine(cache_after_reserved_writes start x y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)
Frame Upper _ Cold Cache).
intros world _ (Front & _ & _ & nib & K & Bound) a Lo Hi.
assert(Order:input_nibble_order start a).
{ intros q Q;rewrite K in Q;injection Q as <-;lia. }
destruct Target as(key & region & Address & Tgt & Size & Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(combine_runtime_regions x bs tx msg fence first protected region (proj1 Reg) Tgt)as Tables.
assert(Query:owned_query 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b l ->wide b l)
by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide (n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:contained_word (n2w 88)(w2n bs+80-88) a).
{ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(history_hash_word _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) wide start a M (declaration_base _ _ _ D) Root Prefix
(Base _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
(ex_intro _ _ (ex_intro _ _ (conj Prefix Cell))) _
x y hp len rv At (ex_intro _ key(conj Address Query)) Code Len Small Range Exec Cut (conj(conj Tables (proj2 Reg))Links)).
refine(ordinary_code_updates_low _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a
(path_mapped _ _ _ _ M Root) Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(ordinary_accounts_low input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia) Order).
Qed.

End ClearArea.
End Qz3bba.

Module Qz3bbb.
Import Qz1386.
Import Qzd4 Qz11c8 Qz2176 Qz2090 Qzd2a.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import Qz1576.
Import Qzd65 Qzdef Qzc09 Qz10d5 Qz107e Qz8b7 Qz1180 Qz17c Qz15c6 Qz1e6f Qz114a Qz1a9 Qz6ad Qz152c Qz1aad Qz1321 Qz18 Qz2ac Qz15af Qz81 Qz2347 Qz15bf Qz1342 Qz165b Qz15c5 Qze99 Qze97 Qz5 Qz670 Qz1e Qz8f2 Qz6ac Qzc49 Qz159 Qz1b71 Qz22e7.
Open Scope N_scope.

Import Qz3b85 Qz3b84 Qz3b80 Qz305b Qz20c4 Qz1f4d Qzf46 Qz5d5 Qz1ef9 Qze3 Qz54 Qz1da Qz1b4 Qz8b1 Qz44f Qz4f Qz1 Qz31e.
Local Opaque evaluate guest_table guestAst.

Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

(* Use only the initialized workspace and the heap interval. The sponge
   below it may be overwritten, and the cache arrays may have moved. *)
Lemma ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
(forall world hp,witness_cache_after_workspaces start world ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz3b85.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub (BLg & LBo & BoArr & TxEnd & Low) Live (Reg & Cold & Cache).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).

pose proof Cache as(world & item & owner & size & _ & _ & _ & _ & Work & Place & CLive & _).
pose proof CLive as(h & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
pose proof Place as(lo & hi & _ & tab & _ & _ & _ & _ & Eq & Limit0 & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
destruct(Frame world hp Work H Max)as(Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,s)(proj1 M)eq_refl _ _ Call)as Ws.
destruct(packet_interval start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet owns world H Stop Al
(conj(N.le_refl _)Max) Dom Byte (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto))
Ws Name (fun a Bound End=>W a ltac:(lia) End) G Cold Cache)as(GroupT & ColdT & CacheT).
split;[split;[exact GroupT|]|exact(conj ColdT CacheT)].
assert(RowWords:forall items,reusable_instance_group s hp owns items ->
forall a,lookup_layout_cell bs tx msg items a ->memory t a=memory s a).
{ intros items Group a [C|[C|[C|(r & b & len & R & Seg & C)]]];unfold contained_word in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg (Apart _ _ b len Prefix Seg)).

destruct Ready as(Base & _ & Str & Ready0).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
refine(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) hp hp old fresh warm
M Cat L _ Stop (N.le_refl _) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir ps rs zs floor Lists Floors b len Piece).
unfold contained_word in C;apply W;lia.
+ intros ix IxName Ready Start b len Seg a C.
pose proof(instance_span s hp ix b len Ready Seg).
unfold contained_word in C;apply W;lia.
Qed.


Lemma ordinary_memory_dispatch input ctxt s0 k head pre s t lower v bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->reached driver head frame_dispatch_call s ->
Qzf46.driver_prefix head pre ->lower+1<=clock pre ->state_frame s=state_frame pre ->
banked_buffer_head start pre ->driver_stack_placed s ->read_memory_code s v ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz3b85.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank Stack Kind Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop
D M (reached_trans _ _ _ _ _ _ Root At) _ Call Sub Bounds R).
intros world hp (Front & _) H Lim.
destruct(payment_memory_interval input ctxt s0 k head pre s t lower v hp D M U P Root At Prefix Cut Eq Bank H Lim Stack Kind Fetch Call)as(_ & Keys & W).
split;[exact Keys|intros;apply W;lia].
Qed.

Lemma ordinary_arithmetic_dispatch input ctxt s0 k s t op bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
driver_stack_placed s ->read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz3b85.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M Site Stack Ar Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop
D M Site _ Call Sub Bounds R).
intros world hp (_ & _ & (digits & Ptr & Bound) & _) H Lim.
assert(Dig:digit_workspace_before start world).
{ intros q Q;assert(q=digits) by exact(heap_fold _ digits q Ptr Q);subst q;exact Bound. }
destruct(arithmetic_interval input ctxt s0 k s t op world D M Site Ar Fetch Call Dig Stack)as(_ & Keys & _ & _ & W).
split;[exact Keys|intros;apply W;change(w2n hp<=scratchStart)in Lim;lia].
Qed.

End ClearArea.
End Qz3bbb.

Module Qz3bbc.
Import Qz21ab.
Import Qz107e Qz114a.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qzed2 Qz6a5 Qze96.

Import Qz31e2 Qz3076 Qz3055 Qz1342 Qz15bf Qz22e7 Qzd5a Qz1f45.
Import Qz31e3 Qz31e0.
Import Qz1c74 Qz32ba Qz8b7 Qzd65 Qz1386.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzc08 Qz1432 Qz1c09 Qz1f0a Qz3218 Qz3b80 Qz20d6 Qz1f38 Qz11ce Qz3242 Qzc0d.
Import Parameters.


Import Qz33c4 Qz2d24 Qz182f Qz1659.
Import Qz165a.

Import Qz1ab1 Qz2171 Qz2f93 Qz1e6f Qz1a9 Qz3b85 Qz1ef9 Qz17c Qz31e Qz15af Qzc09 Qz1e.
Local Opaque evaluate guest_table.
Lemma ordinary_blockhash start (s t:S) bs pl rows n bo arr tx log buf cell dir floor msg fence first (other:word 64->N->Prop) packet stop:
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
driver_stack_placed s ->eval s frame_opcode_fetch=Some(ValWord(n2w 64)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz3b85.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
Live s ->Live t.
Proof.
intros M0 Site (ev & rec & Fr & Small & Space & Stack) Fetch Call Sub Geo Live ((More & Cat) &
(world & item & Gaps & Place & Cache & Journal & Group) &
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(ancestor_sparse_dispatch start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Small Space Stack Bs ltac:(lia) Call)
as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->runtime_tables_owning s bs tx msg fence first X ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)).
{ intros X Covered R.
exact(payment_ancestor_registered s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)
M (conj R Cat) (fun b len B=>Covered _ _ (Sub b len B)) Geo Keys Dom Byte W). }
split;[exact(Transfer other (fun _ _ O=>O) More)|].
assert(Frame:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X).
{ intros X RT.
pose proof(join_reservations s bs tx msg fence first other X More RT)as Both.
exact(runtime_table_restriction t bs tx msg fence first _ X (fun _ _ O=>or_intror O)
(proj1(Transfer _ (fun _ _ O=>or_introl O) Both))). }
pose proof Cache as(h & Ptr & _ & _ & Low & Old).
pose proof(heap_fold s hp h H Ptr)as ->.
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
pose proof Old as(_ & (_ & Slot) & _ & Fit & Ready).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:cache_placed t world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Fit).
intros;apply W;unfold outside_ancestor;lia. }
assert(New:live_cache t world item).
{ assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low
(cache_regions_frame s t hp hp world item Old (N.le_refl _) Ws Dom Byte _))))).
intros b len a Reg C;unfold contained_word in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold outside_ancestor;lia.
- pose proof(instance_span s hp item b len Ready Seg).
pose proof(proj1 Gap b len Seg);destruct Geo as(Bl & Lb & Ba & _).
apply W;unfold outside_ancestor;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.

End ClearArea.
End Qz3bbc.

Module Qz3bbd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import Qz1576.
Import Qzd65 Qzdef Qzc09 Qz10d5 Qz107e Qz8b7 Qz1180 Qz17c Qz15c6 Qz1e6f Qz114a Qz1a9 Qz6ad Qz152c Qz1aad Qz1321 Qz18 Qz2ac Qz15af Qz81 Qz2347 Qz15bf Qz1342 Qz165b Qz15c5 Qze99 Qze97 Qz5 Qz670 Qz1e Qz8f2 Qz6ac Qzc49 Qz159 Qz1b71 Qz22e7.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Import Qz21ab.
Import Qz107e Qz114a.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qzed2 Qz6a5 Qze96.

Import Qz31e2 Qz3076 Qz3055 Qz1342 Qz15bf Qz22e7 Qzd5a Qz1f45.
Import Qz31e3 Qz31e0.
Import Qz1c74 Qz32ba Qz8b7 Qzd65 Qz1386.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzc08 Qz1432 Qz1c09 Qz1f0a Qz3218 Qz3b80 Qz20d6 Qz1f38 Qz11ce Qz3242 Qzc0d.
Import Parameters.


Import Qz33c4 Qz2d24 Qz182f Qz1659.
Import Qz165a.

Import Qz1ab1 Qz2171 Qz2f93 Qz1e6f Qz1a9 Qz3b85 Qz1ef9 Qz17c Qz31e Qz15af Qzc09 Qz1e.
Local Opaque evaluate guest_table.

Import Qz22f0.
Theorem ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
(forall hp,heap_ptr_at s hp ->w2n hp<=scratchStart ->driver_stack_placed s ->driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->
w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
driver_stack_placed s ->registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros D start M0 Site Frame Call Sub End (_ & _ & _ & TxEnd & Low) Reg Stack.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(block_key_address bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
assert(RowWords:forall items,reusable_instance_group s hp owns items ->
forall a,lookup_layout_cell bs tx msg items a ->memory t a=memory s a).
{ intros items Group a [C|[C|[C|(r & b & len & R & Seg & C)]]];unfold contained_word in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg (Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold segment_apart in Far.
destruct Ready as(Base & _ & Str & Ready0).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(runtime_group_snapshot s bs tx msg fence first hp owns G H)as(os & fs & ws & _ & _ & _ & Group & Recover).
exact(Recover t hp Stop Al (conj(N.le_refl _)Max) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte (RowWords _ Group)).
- refine(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop (N.le_refl _) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir ps rs zs floor Lists Floors b len Piece).
unfold contained_word in C;apply W;lia.
+ intros ix Name Ready Start b len Seg a C.
pose proof(instance_span s hp ix b len Ready Seg).
unfold contained_word in C;apply W;lia.
Qed.

Lemma ordinary_tload input ctxt s0 k (s t:S) bs pl rows n bo arr tx log buf cell dir floor msg fence first (other:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
driver_stack_placed s ->eval s frame_opcode_fetch=Some(ValWord(n2w 92)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->
w2n(block_key_address bs)+64<=w2n bo ->creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz3b85.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
Live s ->Live t.
Proof.
intros D start M0 Site (ev & rec & Fr & Small & Space & Stack) Fetch Call Sub KeyBo Geo Live ((More & Cat) &
(world & item & Gaps & Place & Cache & Journal & Group) &
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(w2n hp<=scratchStart)in Max.

pose proof Geo as(Bl & Lb & Ba & TxEnd & Floor).
assert(Lower:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;change(w2n bs<=scratchStart);lia).
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs)D Site Fetch Fr Small Space Stack Key Sk ltac:(lia) ltac:(lia) Call)as(St1 & Keys & W).


pose proof Cache as(_ & _ & _ & _ & _ & World & _).
pose proof(proj2(dispatch_witness_workspace input ctxt s0 k s world kb D Site World Key))as BeforeWorld.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->runtime_tables_owning s bs tx msg fence first X ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)).
{ intros X Covered R.

refine(ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)
D M0 Site _ Call (fun b len B=>Covered _ _ (Sub b len B)) ltac:(lia) Geo (conj R Cat)
(ex_intro _ ev (ex_intro _ rec (conj Fr(conj Small(conj Space Stack)))))).
intros top Top Bound _;split;[exists ev,rec;exact(conj Fr(conj Small(conj Space St1)))|split;[exact Keys|]].
intros a X0 Y Z;apply W;[unfold tload_keep;lia|lia]. }
split;[exact(Transfer other (fun _ _ O=>O) More)|].
assert(Frame:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X).
{ intros X RT.
pose proof(join_reservations s bs tx msg fence first other X More RT)as Both.
exact(runtime_table_restriction t bs tx msg fence first _ X (fun _ _ O=>or_intror O)
(proj1(Transfer _ (fun _ _ O=>or_introl O) Both))). }
pose proof Cache as(h & Ptr & _ & _ & Low & Old).
pose proof(heap_fold s hp h H Ptr)as ->.
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
pose proof Old as(_ & (_ & Slot) & _ & Fit & Ready).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:cache_placed t world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Fit).
intros;apply W;unfold tload_keep;lia. }
assert(New:live_cache t world item).
{ assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low
(cache_regions_frame s t hp hp world item Old (N.le_refl _) Ws Dom Byte _))))).
intros b len a Reg C;unfold contained_word in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold tload_keep;lia.
- pose proof(instance_span s hp item b len Ready Seg).
pose proof(proj1 Gap b len Seg).
apply W;unfold tload_keep;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.

End ClearArea.
End Qz3bbd.

Module Qz3bbe.
Import Qz3b9e Qz1e6f Qz8b7 Qzd65 Qzd62.
Import Qz3ba1 Qz3ba2 Qz2049.
Import Qz31e.
Import Qz1 Qz5.
Import Qz1a9 Qz1b3 Qz81 Qz2ac.
Import Qz3c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz17c Qz175d Qz1bc Qz2c2 Qz8b1 Qz18 Qz1da Qz10 Qz15af Qz54 Qz234e Qz2348 Qz1576 Qz1759 Qz15bf Qz15c3 Qz2e4 Qz5 Qzc Qz159 Qzddd Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import HostMemory.
Import Qz3b95 Qz3b85 Qz1ef9 Qz3b87.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3b96.
Import Qz46d Qz2e2a Qz1727 Qz464 Qz46c Qz46e Qz3b97 Qz3b5 Qz2e2c.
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
Import Qz22e9 Qz46c Qz3 Qz2045 Qz2ee Qze92 Qz325 Qz473 Qz18 Qz2ac Qz40 Qz15af Qz81 Qz54 Qz234e Qz2f99 Qz1576 Qz15bf Qz15c3 Qz5 Qz470 Qz8f Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz32fb.
Import Qz3b9c Qz325 Qzde Qz8b1 Qz3de.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Lemma ordinary_cached_catch (s t:S):
mapped s ->evaluate(child_catch,s)=(None,t) ->G s ->driver_stack_placed s ->G t.
Proof.
intros Ms Run Gs (ev & rec & Fr & Low & Gap & Ez & Cz & Bz & Sz).
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Me:mapped en)by exact Ms.
destruct(move s en eq_refl Gs)as(Re & Cold & Cache).
apply(move u (set_locals(locals s)u) eq_refl).
destruct(exception_catalog_footprint en u ev rec err rv Me Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en u hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+ refine(registered_table_heap_frame en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(packet_cache_open start en u hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (exception_fn,en) (proj1 Me) eq_refl _ _ Body) Cold Cache).
Qed.

Definition ordinary_finish_body (ep:S):=
forall en r z,reached child_arm ep finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) finish_body en ->state_frame en=state_frame ep ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->G z /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed z).

Definition ordinary_finish_sites (ep:S):=
forall en r z,reached child_arm ep finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) finish_body en ->state_frame en=state_frame ep ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
((exists kid rec parent prev,ordinary_parent_layout en kid rec parent prev /\
ordinary_row_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) \/
( empty_word en /\
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) /\
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en)) /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed z).

Lemma ordinary_body_from_sites (ep:S):
(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped ep ->ordinary_finish_sites ep ->ordinary_finish_body ep.
Proof.
intros Base Bounds M Sites en r z Hit Edge Eq Run Flow Cut Ge.
destruct(Sites en r z Hit Edge Eq Run Flow Cut Ge)as(Site & Raised).
split;[|exact Raised].
pose proof(path_mapped _ _ _ _ M Hit)as Men.
assert(Ready:empty_word en /\
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) /\
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en).
{ destruct Site as[(kid & rec & parent & prev & Layout & Rows)|Direct];[|exact Direct].
pose proof Layout as((rd & cp & hp & ew & base & sp & cap & fp & _ & _ & Ac & Cur & Par & _ & Fc & Fp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ew & _) & _).
split;[exists ew;exact Ew|split].
- exists kid,rec,parent;auto.
- exact(ordinary_writers_from_rows start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
en kid rec parent prev Base Bounds Room Layout Rows). }
destruct Ready as(Empty & Frames & Calls).
exact(ordinary_finish_effects start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room en z r Men Empty Frames
(ordinary_writers_from_heavy start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room en Men Empty Frames Calls) Run Flow Cut Ge).
Qed.
Lemma ordinary_child_arm ep t:
mapped ep ->evaluate(child_arm,ep)=(None,t) ->lower<=clock t ->
G ep ->ordinary_finish_body ep ->G t.
Proof.
intros M Arm Cut Gp Body.
destruct(step_decl_path _ _ _ _ _ _ _ _ (reached_root child_arm ep) Arm)as(v & u & [= <-] & Invoke & Run & ->).
destruct(normal_finish_invocation_timed _ _ _ _ (proj1 (path_mapped _ _ _ _ M Invoke)) Invoke Run)as(en & Here & Edge & Entry & Out).
change(state_frame en=state_frame ep)in Entry.
assert(Ge:G en).
{ exact(move ep en Entry Gp). }
change(lower<=clock u)in Cut.
destruct Out as[(rv & z & Ret & Exit & Time)|(exn & z & Throw & (h & last & Caught & H & Err & Hand & End) & Time)].
- exact(move z (leave_local ep u(strlit "err2")) Exit (proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia) Ge))).
- apply(move last (leave_local ep u(strlit "err2")) End).
destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia) Ge)as(Gz & Stack).
exact(ordinary_cached_catch h last (path_mapped _ _ _ _ M Caught) Hand
(move z h H Gz) (registered_stack_frame z h H (Stack exn eq_refl))).
Qed.
End Driver.

End ClearArea.
End Qz3bbe.

Module Qz3bbf.
Import Qz24b3 Qz33fc.

Import Qz3ba2 Qz31ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21b0 Qz2064 Qz21a8 Qz3 Qz1 Qz1af Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz189a Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz10 Qz40 Qz275f Qz81 Qz54 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f4d Qz234d Qz234e Qz33f6 Qz28e0 Qz1af Qz46c Qz46d Qz206a Qz2ffa Qz1e Qze3.
Import SourceSemantics Parameters.


Import Qz176d Qzf4a Qz325 Qz188a Qz1881 Qz15af Qze93 Qz8b1 Qz2049 Qz5d5 Qz33f7.


Import Qz33fa Qz33f8 Qzd4 Qz473.

Import Qz33fd Qz3bbe Qz3b85 Qz895.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Driver.
Variables (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G start:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma ordinary_returning_sites input ctxt s0 k cut head(mid ep b last:state 64 HostMemory.HostMemory) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1e.entry_call start(cut+1) ->saved_pair_words Qz1e.entry_call start(cut+1) ->
clean_residuals start cut ->mapped head ->reached Qz1e.entry_call start driver head ->
evaluate(driver,head)=(Some(panSem.Return rv),last) ->cut<=clock last ->
reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->payment_origin (G start) head mid cut ->
(forall u,live_history (G start) head u ->enters_loop frame_guard u=true ->cut+1<=clock u ->banked_buffer_head start u) ->
evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
reached frame_finish_select mid child_arm ep ->
(forall en r z,reached child_arm ep Qz325.finish_body en ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz325.finish_body en ->
state_frame en=state_frame ep ->evaluate(Qz325.finish_body,en)=(r,z) ->
finish_or_error r ->cut+1<=clock z ->G start en ->driver_stack_placed z ->
forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->
ordinary_row_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) ->
ordinary_finish_sites start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep.
Proof.
intros D start Layout U P Clean M Root Driver Time Hit Done Run Origin Heads Epi Arm Path Rows en r z Visit Edge Frame Body Exit Low Live.
pose proof(returning_child_clock head mid ep b last rv M Driver Hit Run Epi Arm)as Extra.
pose proof(inner_exit_after_outer _ _ _ _ Visit)as End;rewrite Arm,Body in End;cbn[snd]in End.
destruct(timed_ordinary_finish_stack input ctxt s0 k cut head mid ep b en z r (G start) D Layout U P Clean M Root Hit Done Run
ltac:(lia) Origin Heads Epi Arm Edge Body Path Visit ltac:(lia))as(Stack & child & rec & parent & prev & Facts).
split;[left|intros;exact Stack].
exists child,rec,parent,prev;split;[exact Facts|exact(Rows en r z Visit Edge Frame Body Exit ltac:(lia) Live Stack child rec parent prev Facts)].
Qed.
End Driver.

End ClearArea.
End Qz3bbf.

Module Qz3bc0.
Import Qz33ec Qz248c Qz3290 Qz3076 Qz5f7 Qz450 Qz189a Qz2f9d Qz2f92.
Import Qz33ed Qz303c Qz3b95.
Import Qz24e7.
Import Qz33ae Qz3395 Qz2f7a.
Import Qz3ba9 Qz188a Qz2332 Qzde.
Import Qz3bab Qz2f01 Qz10d5 Qz4f.
Import Qz3bb7.
Import Qz3bb8.
Import Qz3bb9 Qz22eb.
Import Qz3bba Qz304c Qz1631 Qz44f.
Import Qze3.
Import Qz3bbb Qz3bbc Qz3bbd Qz2090 Qz208f Qz20c4 BBCopy Qz1bb6 Qz8f2.
Import Qz33f8.
Import Qz3bbf Qz3ba2 Qz31b3 Qz5d5 Qz1f4d Qz1b4 Qzf Qz473 Qz46c.
Import SourceSemantics.
Import Qz3b9e Qz1e6f Qz8b7 Qzd65 Qzd62.
Import Qz33ab Qz3068.
Import Qz3bbe.
Import Qz31e.
Import Qz1 Qz5.
Import Qz1a9 Qz1b3 Qz81 Qz2ac.
Import Qz3c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz17c Qz175d Qz1bc Qz2c2 Qz8b1 Qz18 Qz1da Qz10 Qz15af Qz54 Qz234e Qz2348 Qz1576 Qz1759 Qz15bf Qz15c3 Qz2e4 Qz5 Qzc Qz159 Qzddd Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import HostMemory.
Import Qz3b95 Qz3b85 Qz1ef9 Qz3b87.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3b96.
Import Qz46d Qz2e2a Qz1727 Qz464 Qz46c Qz46e Qz3b97 Qz3b5 Qz2e2c.
Import Qzd65 Qz22e9 Qz8b7 Qz3 Qz1e6f Qzd62 Qz167f Qz16f5 Qz1684 Qz18 Qz2ac Qz123e Qz31e Qz81 Qz2c04 Qz3074 Qz3071 Qz3072 Qz3059 Qz2485 Qz15bf Qz15c3 Qz5 Qz173 Qzf41 Qz22e7.
Open Scope N_scope.

Import alignment.
Import Qz3b99 Qz3b98 Qz3b9a Qz31b5.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_inputs (s:S) :=
(forall u,live_history G s u ->enters_loop frame_guard u=true ->lower+1<=clock u ->banked_buffer_head start u) /\
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin G s a lower ->G a ->
(forall q args x ls rt v z,reached Qz46d.epilogue_call a q x ->
calls_here q(strlit "state_restore")args ->
Qz81.entry_call x(strlit "state_restore")args (function_body guestFn_state_restore) ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(function_body guestFn_state_restore,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->state_frame call=state_frame a ->G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
((caller_table_links a /\history_read_limit a dir (w2n tx) /\
exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) \/
(caller_table_links call /\history_read_limit call dir (w2n tx) /\cache_journal_clear call bs arr tx log /\
exists address,floored_live call bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)))) /\
(forall ep,evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->
(forall en r z,reached child_arm ep Qz325.finish_body en ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz325.finish_body en ->
state_frame en=state_frame ep ->evaluate(Qz325.finish_body,en)=(r,z) ->
finish_or_error r ->lower+1<=clock z ->G en ->driver_stack_placed z ->
forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->
ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(fun _=>True) en))) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->driver_stack_placed a ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
payment_origin G s a lower ->G a ->
history_dispatch_edge G s a b lower ->
forall pre,Qzf46.driver_prefix s pre ->live_history G s pre ->enters_loop frame_guard pre=true ->
lower+1+1<=clock pre ->state_frame a=state_frame pre ->
(List.In(w2n op)packet_writers ->
ordinary_storage_entry start s pre bs pl rows n bo arr tx log buf dir msg fence first owns G) /\
((w2n op=60 \/List.In(w2n op)log_bytes \/List.In(w2n op)packet_ranges) ->payment_meter pre)).

Lemma ordinary_cache_from_inputs (s:S) input ctxt s0 k last rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
under_output start driver s ->(forall p x,reached driver s p x ->creation_journal_names x log) ->
mapped start ->payment_seeds start lower ->reached Qz1e.entry_call start driver s ->
evaluate(driver,s)=(Some(panSem.Return rv),last) ->lower<=clock last ->
mapped s ->(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
w2n(block_key_address bs)+64<=w2n log ->w2n(block_key_address bs)+64<=w2n bo ->creation_journal_bounds bs tx log bo arr floor ->ordinary_cache_inputs s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros Decl Eq U P Nib Sponge Pl Out Names M0 Seeds Root Driver TimeLast M Base KeyLog KeyBo Bounds (Heads & Branches & Other).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & (_ & _ & DestructReady & _ & _ & StoreReady & _) & Launch & Layout & Clean).
assert(U1:unpaired_releases_from Qz1e.entry_call start (lower+1)).
{ intros p st f args body ls sh Full Hit Here Enter Tick;exact(U p st f args body ls sh Full Hit Here Enter ltac:(lia)). }
assert(P1:saved_pair_words Qz1e.entry_call start (lower+1)).
{ intros tag st scratch frame Hit Tick;exact(P tag st scratch frame Hit ltac:(lia)). }
apply(ordinary_cache_split start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s M).
split.
2:{ intros a b op At Fetch No Body Cut Edge Origin Ga.
pose proof Origin as(pre & Past & On & Time & Same & Hist).
pose proof(banked_stack_frame start pre a (Heads pre Hist On Time)(eq_sym Same))as Stack.
assert(NP:~priced_stack_at a op)by(intro Test;exact(No(conj Test Stack))).
subst start.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(classic(read_arithmetic op))as[Ar|NotAr].
{ exact(ordinary_arithmetic_dispatch input ctxt s0 k a b op bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Ar Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(ordinary_blockhash _ a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
M0 Site Stack Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(ordinary_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Fetch Body (fun x len X=>Base x len(or_introl X)) KeyBo Bounds Ga). }
pose proof(pending_read_byte a op NotAr Hash Temp NP)as Cases.
pose proof(returning_dispatch_time _ s a b lower Edge)as High.
pose proof Edge as(q & pc & Prefix & History & OnQ & Iter & Again & Extra & SameQ & Pc & NC).
assert(EqQ:state_frame a=state_frame q)by(rewrite SameQ;reflexivity).
assert(HQ:lower+1+1<=clock q).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Bound;change(clock b<=clock q-1)in Bound;lia. }
assert(TimeQ:lower+1<=clock q)by lia.
destruct(Other a b op At Fetch NP Stack Body Cut Origin Ga Edge q Prefix History OnQ HQ EqQ)as(Entry & Meter).
pose proof(fun H=>payment_dispatch_ranges _ a q (proj1 M0) Site EqQ (Meter H))as Metered.
destruct(classic(List.In(w2n op)packet_writers))as[Writer|Reader].
{ pose proof(Entry Writer)as PreData.
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a q (eq_sym EqQ) Ga)as Pre.
pose proof PreData as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof(covered_incl q _ _ _ _ _ Incl Cover)as Covered.
pose proof(ordinary_account_entries _ s q bs pl rows n bo arr tx log buf dir msg fence first owns _
Prefix Pre Active Query (proj1(proj1 Pre)) Covered)as(Self & Balance).
assert(AtLog:ordinary_log_entry (set_clock k s0) q bs tx msg fence first dir).
{ pose proof Active as(_ & (Full & Pack & Owner & _) & _).
pose proof(consumer_arenas _ q frame_loop lower M0 (Qz450.declaration_base guestAst _ s0 Decl) U P eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached s q Prefix)) ltac:(lia))as Arena.
refine(conj(proj1 Self)(conj Full(conj Pack(conj Owner(conj Arena(conj(covered_limit _ _ _ _ _ Covered) _)))))).
intros ev rec tail Chain.
exact(proj1(proj2(proj2(Storage ev rec tail Chain)))
(proj2(proj1(packet_owner_reserved _ q bs tx msg fence first Full Pack Owner)) ev rec tail Chain)). }
destruct(N.eq_dec(w2n op)71)as[IsSelf|OtherByte].
{ destruct(Self)as(Links & Target).
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsSelf in Fetch.
destruct Out as(out & Init & Head).
exact(ordinary_self_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room (Heads q History OnQ TimeQ) EqQ Links Target Fetch Body Cut Ga). }
destruct(classic(w2n op=60 \/(w2n op=49 \/w2n op=63 \/w2n op=59)))as[IsBalance|NotBalance].
{ destruct Out as(out & Init & Head).
exact(ordinary_balance_dispatch input ctxt s0 k lower q a b (w2n op) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room EqQ Balance (Heads q History OnQ TimeQ) (fun Eq=>proj1(Metered(or_introl Eq))) IsBalance Fetch Body Cut Ga). }
destruct(N.eq_dec(w2n op)93)as[TempStore|NotTempStore].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite TempStore in Fetch.
exact(ordinary_tstore_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl M0 Site Bounds KeyLog (Names _ _ At) Base Room EqQ (proj1 Self)
(Heads q History OnQ TimeQ) Fetch Body Cut Ga). }
destruct(classic(List.In(w2n op)log_bytes))as[IsLog|NotLog].
{ pose proof(proj1(Metered(or_intror(or_introl IsLog))))as Ready.
assert(BK:w2n bs+80<=w2n(block_key_address bs)).
{ pose proof(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
apply block_key_above_record;lia. }
exact(ordinary_log_dispatch _ q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op lower
M0 Site IsLog EqQ (Heads q History OnQ TimeQ) AtLog Ready Stack Owned Room BK Fetch Body Cut Ga). }
assert(IsStorage:(w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)launch_bytes).
{ destruct(classic(w2n op=84 \/w2n op=85 \/w2n op=255))as[Is|Outside];[now left|right].
refine(packet_switch_byte _ Writer _ NotLog _);[|tauto].
unfold stationary_writer;cbn[List.In];intuition congruence. }
pose proof(history_dispatch_ready _ s a b _ lower op 85 (store_memory (lower+1)) Root Heads StoreReady
Edge At Fetch NP Writer Body)as Writes.
pose proof(history_dispatch_ready _ s a b _ lower op 255 destruct_fields Root Heads DestructReady
Edge At Fetch NP Writer Body)as Fields.
destruct Out as(out & Init & Head).
refine(ordinary_storage_dispatch input ctxt s0 k (lower+1) s q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op
Decl M0 Site U1 P1 (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) Nib Sponge Pl Bounds KeyLog Base Room
Prefix OnQ HQ EqQ Stack IsStorage _ Writes Fields Fetch Body High PreData Ga).
intros Byte Tables Linked.
refine(ordinary_launch_pins input ctxt s0 k lower s q a b bs pl rows n bo arr tx log buf msg fence first owns _ op
Decl Root U1 P1 Query Launch (fun p len R=>Base p len(or_introl R)) Prefix OnQ _ Pre Active Storage
Site Fetch Body NP Writer Byte (proj1(proj1 Pre)) Tables Linked).
exists pc;refine(conj Iter(conj Again(conj _ (conj SameQ(conj Pc NC)))));lia. }
assert(Kind:read_memory_code a(w2n op)).
{ unfold read_memory_code.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(Metered(or_intror(or_intror Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
exact(ordinary_memory_dispatch input ctxt s0 k s pre a b lower (w2n op) bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 U P Root At Past Time Same (Heads pre Hist On Time) Stack Kind Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
intros a b At D E Cut Origin Ga.
destruct(Branches a b At D E Cut Origin Ga)as(Replay & Child).
split.
2:{ intros ep Epi Kind Path Arm Ge.
pose proof(Child ep Epi Kind Path Arm Ge)as Rows.
assert(Sites:ordinary_finish_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep).
{ subst start.
refine(ordinary_returning_sites bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower
s a ep b last rv Decl Layout U1 P1 Clean M Root Driver TimeLast At D E Origin Heads Epi Arm Path _).
intros en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as Here.
refine(ordinary_rows_resolve (set_clock k s0) lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns _ en
(path_mapped _ _ _ _ M Here) (Rows en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts) _).
intros call Reach _.
pose proof(reached_trans _ _ _ _ _ _ Here Reach)as Site.
destruct Out as(out & Init & Head).
pose proof Bounds as(BL & LB & BA & AT & AF).
exact(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P Nib Sponge Pl ltac:(lia) ltac:(lia) Base ltac:(lia) Bounds (Names _ _ Site)
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head Site)))
(reached_trans _ _ _ _ _ _ Root Site) Room). }
exact(ordinary_child_arm start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep b (path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Path) Arm Cut Ge
(ordinary_body_from_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep
Base Bounds
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Path) Sites)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same Gc.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) (reached_trans _ _ _ _ _ _ (done_epilogue_site a D) Hit))as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
refine(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Room call z v Ms Base Bounds Ev Gc _).
intro Ne.
destruct(Replay q args x ls rt v z Hit Here Enter Ev Time Same Gc Ne)as[(L & Lim & frames & Head)|Direct];[|exact Direct].
exact(ordinary_replay_at_entry a call bs pl rows n bo arr tx log buf msg fence first frames dir Same L Lim Head).
Qed.
End Driver.

End ClearArea.
End Qz3bc0.

Module Qz3bc1.
Import Qz31e0.
Import Qz33b3 Qz3b9b Qz31dc Qz31b8 Qz1cfe Qz31b9 Qz1010.
Import Qz3ba6 Qz306f Qz31ed Qz234c Qz234b Qzf0c Qz22e9 Qz2049.
Import Qz3bc0 Qz3d1.
Import Qz33ec Qz248c Qz3290 Qz3076 Qz5f7 Qz450 Qz189a Qz2f9d Qz2f92.
Import Qz33ed Qz303c Qz3b95.
Import Qz24e7.
Import Qz33ae Qz3395 Qz2f7a.
Import Qz3ba9 Qz188a Qz2332 Qzde.
Import Qz3bab Qz2f01 Qz10d5 Qz4f.
Import Qz3bb7.
Import Qz3bb8.
Import Qz3bb9 Qz22eb.
Import Qz3bba Qz304c Qz1631 Qz44f.
Import Qze3.
Import Qz3bbb Qz3bbc Qz3bbd Qz2090 Qz208f Qz20c4 BBCopy Qz1bb6 Qz8f2.
Import Qz33f8.
Import Qz3bbf Qz3ba2 Qz31b3 Qz5d5 Qz1f4d Qz1b4 Qzf Qz473 Qz46c.
Import SourceSemantics.
Import Qz3b9e Qz1e6f Qz8b7 Qzd65 Qzd62.
Import Qz33ab Qz3068.
Import Qz3bbe.
Import Qz31e.
Import Qz1 Qz5.
Import Qz1a9 Qz1b3 Qz81 Qz2ac.
Import Qz3c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz17c Qz175d Qz1bc Qz2c2 Qz8b1 Qz18 Qz1da Qz10 Qz15af Qz54 Qz234e Qz2348 Qz1576 Qz1759 Qz15bf Qz15c3 Qz2e4 Qz5 Qzc Qz159 Qzddd Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import HostMemory.
Import Qz3b95 Qz3b85 Qz1ef9 Qz3b87.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3b96.
Import Qz46d Qz2e2a Qz1727 Qz464 Qz46c Qz46e Qz3b97 Qz3b5 Qz2e2c.
Import Qzd65 Qz22e9 Qz8b7 Qz3 Qz1e6f Qzd62 Qz167f Qz16f5 Qz1684 Qz18 Qz2ac Qz123e Qz31e Qz81 Qz2c04 Qz3074 Qz3071 Qz3072 Qz3059 Qz2485 Qz15bf Qz15c3 Qz5 Qz173 Qzf41 Qz22e7.
Open Scope N_scope.

Import alignment.
Import Qz3b99 Qz3b98 Qz3b9a Qz31b5.
Import Qz31d2 Qz31ce Qz184b.
Import Qz8f2.
Import Qz3401 Qz31bc.
Import Qz3402 Qz33d8 Qz1c09.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

(* A single active-head invariant suffices both for dispatch and for
   replay of the journal at an epilogue with a changed snapshot. *)
Definition ordinary_head_inputs (s:S) :=
(forall u,live_history G s u ->enters_loop frame_guard u=true ->lower+1<=clock u ->
ordinary_storage_entry start s u bs pl rows n bo arr tx log buf dir msg fence first owns G) /\
payment_meter_origin s (lower+1) G.

Lemma ordinary_head_adapter s:mapped s ->creation_journal_bounds bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
(forall en,reached driver s Qz325.finish_body en ->history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells) ->
(forall en,reached driver s Qz325.finish_body en ->history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(history_setter_heap bs arr tx msg fence first)) ->
(forall en,reached driver s Qz325.finish_body en ->history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(ordinary_setter_low start bs)) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
ordinary_head_inputs s ->
ordinary_cache_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M Bounds Owned Room Publish Heap LowKeep Base InputGap (Heads & Meter).
split.
{ intros u Hist On Cut;exact(proj1(proj1(proj1(Heads u Hist On Cut)))). }
split.
2:{ intros a b op At Fetch NP Stack Body Cut Origin Ga Edge pre Prefix Hist On Time Same.
split;[intro;exact(Heads pre Hist On ltac:(lia))|].
intros Kind;apply(Meter pre Prefix On Time Hist a op Same At Fetch);tauto. }
intros a b At D E Cut Origin Ga.
pose proof Origin as(pre & Prefix & On & Tick & Eq & Hist).
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre (eq_sym Eq) Ga)as Pre.
destruct(Heads pre Hist On Tick)as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof Active as(((ev & rec & tail & root & stack & X & Nest & Spill & _) & _) & _ & _ & Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_ & _ & _ & _ & _ & _ & Caller & _).
pose proof(proj1 X)as(EvHead & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
split.
2:{ intros ep Epi Kind Path Arm Ge en r z Here Edge Entry Run Flow End Gn Stack child slot parent prev Layout.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Data.
pose proof(caller_table_links_frame pre a Eq Caller)as Ca.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Bounds Ca Data Epi)as(Links & Protected & _).
pose proof(caller_table_links_frame ep en Entry Links)as Cen.
pose proof(payment_finish_head start pre a ep en bs tx msg fence first (proj1 Ma) Eq (proj1(proj1 Active))
(payment_active_key bs tx msg fence first pre (proj2(proj1 Active))) Epi Kind Entry Protected)as Frames.
assert(Child:child_message_links en child msg).
{ destruct(Journal Prefix Pre a Eq)as(_ & _ & _ & _ & Warm & _ & _).
destruct Warm as(kid & idx & aa & ak & Fc & _ & _ & (Ev & _) & _ & _ & L).
pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
unfold active_child in Ev.
change(FLOOKUP(globals(state_frame en))(strlit "ev")=Some(ValWord child))in Act;rewrite Entry in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 Protected))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as <-.
exact(child_message_links_frame ep en kid msg (f_equal memory Entry)
(history_epilogue_child a ep bs pl rows n bo arr tx log buf msg fence first _ floor kid Ma Bounds Ca Data Epi Fc L)). }
pose proof(history_limit_same pre a dir (w2n tx) Eq (covered_limit _ _ _ _ _ Cover))as Limit.
pose proof(history_epilogue_start bs pl rows n bo arr tx log buf dir msg fence first a ep _ floor ws packet (w2n stop-w2n packet)
Ma Ca Bounds Data (proj2(proj1 Ga)) Limit Epi)as Seed.
pose proof(mapped_preserved _ _ _ _ Epi Ma)as Mep.
pose proof(history_start_frame bs pl rows n bo arr tx log buf dir msg fence first ep en Mep Entry Seed)as SeedEn.
assert(Sizes:forall b len,owns b len ->88<=w2n b /\24<=len).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low & Size & _);auto. }
assert(Reads:covered_reads dir (w2n arr+128) (w2n tx) owns en).
{ apply(covered_same _ _ _ _ ep en Entry).
refine(covered_epilogue dir tx (w2n arr+128) owns a ep bs pl rows n bo arr log buf msg fence first _ floor Ma
Ca Bounds Data Epi Sizes (covered_same _ _ _ _ pre a Eq (covered_incl pre _ _ _ _ _ Incl Cover))). }
pose proof(epilogue_trans pre a en (epilogue_frame pre a Eq) (epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as Through.
assert(Order:history_order en child).
{ pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
unfold active_child in EvHead,Act.
rewrite (proj1(proj2 Through))in Act by(cbn;tauto).
rewrite EvHead in Act;injection Act as <-.
destruct(proj1 X)as(_ & _ & _ & base & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & Above).
exists fp,top;split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact F0|].
split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact S0|exact(conj Ord Above)]. }
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Here))as FinishAt.
assert(Mpre:mapped pre)by(change(mapped(state_frame pre));rewrite <-Eq;exact Ma).
pose proof(ordinary_parent_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start pre a ep en z r lower Mpre (path_mapped _ _ _ _ M FinishAt)
(proj1(proj1 Active)) (proj1(proj2 Active)) Storage Caller Bounds Eq Epi Kind Entry Through Frames
(conj(proj1 Gn)Cen) Owned Room Base Run Flow ltac:(lia) (Heap en FinishAt) (Publish en FinishAt))as Packed.
pose proof(epilogue_cache_clear start a ep bs pl rows n bo arr tx log buf dir msg fence first floor packet _
Ma Ca Bounds Data Limit (proj1(proj2 Ga))(proj2(proj2 Ga)) Epi)as(Gap & Carry).
assert(Live:forall w q,live_cache pre w q ->live_cache en w q).
{ intros w q Initial;change(live_cache(state_frame en)w q);rewrite Entry.
apply Carry;change(live_cache(state_frame a)w q);rewrite Eq;exact Initial. }
pose proof(parent_cache_after start pre ep en bs pl rows n bo arr tx log buf msg fence first child slot parent prev
(proj1(proj1 Active)) Kind Entry Through (proj1(proj2 Active)) Storage (proj1 Layout) Live)as EntryGap.
refine(child_rows_at_entry start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
en child slot parent prev r z Run End Reads Bounds SeedEn Sizes (proj1 Layout) Frames Order Owned Room (proj1 Gn)
(Publish en (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Here))) Base InputGap Cen Child Packed EntryGap
(proj2(proj2 Gn)) (Heap en FinishAt) (LowKeep en FinishAt) _).
intros site x args ls Lex Call.
pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _ & _ & _ & Fr & _).
assert(Ae:active_child ep child)by(change(active_child(state_frame ep)child);rewrite <-Entry;exact Act).
exact(replay_operand ep (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log buf dir msg fence first floor
Mep Bounds Links (proj1(proj2 Ge)) Gap Seed
(operand_heap_frame ep x _ eq_refl (@child_restore_prefix HostMemory.HostMemory ep child site x args Mep Ae Fr
(reached_trans _ _ _ _ _ _ Here (lreach_reached _ _ _ _ Lex)) Call))). }
intros q args x ls rt v z Hit Here Enter call Ev Time Same Gc Ne.
right;exact(ordinary_replay_at_entry pre call bs pl rows n bo arr tx log buf msg fence first _ dir
(eq_trans Same Eq) Caller (covered_limit _ _ _ _ _ Cover) (Storage ev rec tail Chain)).
Qed.
End Driver.

End ClearArea.
End Qz3bc1.

Module Qz3bc2.
Import lemmas.
Import Qz3b8b Qz35af Qz34f2 Qz35ad Qzdcb Qz1ba Qzd52.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzaaf Qzd4 Qz3 Qz17c Qz4e8 Qze11 Qz1 Qz618 Qzdc0 Qz150a Qzd62 Qz3e4 Qz4a Qzde Qze50 Qz15bc Qz8b1 Qz170b Qz473 Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz1d2b Qz1d30 Qz2ac Qz3d2 Qze01 Qze45 Qzd78 Qz31e Qz81 Qz8b8 Qz479 Qz55 Qz170e Qz16af Qz1d2a Qz3b4 Qze3 Qzf0d Qz5 Qz1e Qz899 Qz159 Qz1c7 Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2d07 Qz3b86 Qz330f Qz3b8a Qz3218 Qz3b80 Qz3b85 Qz4f.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+journal_bytes<=w2n tx.
Definition depth_journal (s:S):=
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s /\
fee_links tx log s /\untouched_storage s tx fence.

Lemma depth_journal_frame (s t:S):
frame_record ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_journal s ->depth_journal t.

Proof.
intros Rec Region Ms Gl Dom Byte Keep (D0 & Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp & old & fresh & warm & Ptr & Al & Max & _ & _ & Fm & Msg & End & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _) ltac:(now rewrite Gl) ltac:(now rewrite Gl) Dom Byte _ Bound ltac:(now rewrite Gl) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.

Theorem depth_journal_calls (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
depth_journal en ->owns fence(w2n first-w2n fence) ->
evaluate(depth_prepare,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare en site x ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->depth_journal call ->depth_journal y) ->
depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:preserves_phrase depth_prepare en depth_journal depth_prepare).
{ refine(depth_prepare_from_two_calls_hi en ev msg depth_journal M A R C (proj1(proj2(proj2(proj2(proj1 Seed)))))
(fun s t=>depth_journal_frame s t R Own) _).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(entry_reached depth_prepare en site x f args body ls rt At Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia) _).
exact(depth_journal_frame x (set_locals ls(dec_clock x)) R Own (path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl (fun _ _ _=>eq_refl) Dx). }
apply(Plan en r z (reached_root _ _) Seed Exec);destruct r;exact Flow || contradiction.
Qed.
End Depth.

End ClearArea.
End Qz3bc2.

Module Qz3bc3.
Import Qzd52.
Import Qz3b8f Qz3bc2 Qz35af Qzdcb Qz1ba.
Import Qz1e1b Qz1e1a.
Import Qz1d2e Qz1864 Qzd62 Qz1659 Qz9d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf31 Qze50 Qz4a Qz8b1 Qz54 Qze3 Qz4f Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz55 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qz81 Qz31e Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d2b Qz170e Qz16af Qz170b Qzf0d Qz1d2a Qz140e Qz670 Qz621 Qz870 Qz620 Qz1d2c Qz150a Qz123e Qz16f7 Qz19d2 Qz107e Qz36e Qz2b5 Qz159 Qzc09 Qzc0c Qzaa4 Qzaa5.
Import Qzaa3 Qz1d2d.
Import Qz4f5 Qz2025 Qz3 Qz201c Qzcf7 Qzaa2 Qz17b Qz8b1 Qz477 Qz18 Qz1c6c Qz2ac Qz81 Qz55 Qz60c Qz5 Qz86 Qz173.

Import extra.
Local Opaque evaluate guest_table.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qz86.global_env F (arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd (arithmetic_reader_sound 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check (arithmetic_reader 12) b=true).
{ unfold fee_entry in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "charge_state_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.


Import Qz3b8b Qz330f Qz3b86 Qz1d34 Qz3218 Qz3b80 Qz8b8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Theorem phased_dispatch_journal (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(dispatch_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall gate,reached dispatch_body en dispatch_alloc gate ->P gate ->dispatch_warm_header gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->calls_here site f args ->
reached dispatch_body en site x ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t
Rec Reg Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
(forall k,List.In k (strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
gas_cell t ev 112=gas_cell s ev 112 ->Live R t).
{ intros R Reg s t Ms (((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St) hp top i Hi AA AK A B Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R (proj1 Gr) Reg Ptr Top (proj1 Span)
_ _ Dom Byte _ LogBefore Count Fee St);try (apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h & _ & _ & _ & Ptr0 & _ & _ & _ & _ & Lo & Fit & End & _).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite frame_slot_offset in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(registered_scan_message_field s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i
Hi AA AK Ms Gr Ix Reg Ptr Top Al Span (fun k I=>Keys k(or_intror I)) Dom Byte Keep).
- split.
+ refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i
Ptr Top Al Span Hi AA AK (Keys _ (or_introl eq_refl)) _ Dom Byte Keep Cold Cache).
intros k [-> | ->];apply Keys;cbn;tauto.
+ refine(transfer_fields_message_write s t bs tx msg fence first addresses hp top i ev R (proj1 Gr) Reg
Ptr Top (proj1 Span) Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall (R:word 64->N->Prop) initial root extra mark,
R fence(w2n first-w2n fence) ->
reached dispatch_body en root initial ->
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) ->
(forall q,extra q=true ->preserves_phrase root initial (Live R) q) ->
site_invariant_check (fun q=>extra q ||dispatch_scan_leaf q)(fun q f=>outside_copy f &&mark q f)root=true ->
preserves_phrase root initial (Live R) root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(mapped_site_invariant_check root initial (Live R) _ _ root (path_mapped _ _ _ _ M Origin) Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply orb_true_iff in Test as[Pure|Store].
+ exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound q Pure s t o (proj1 Ms)Run) Dom Byte Prior).
+ pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(SiteEv:active_child s ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
* destruct q;try discriminate Msg;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_message_offset _ _ Msg)as(i & Inside & ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(dispatch_message_store_argument en s ev msg _ (proj1 M) Active Slot Link At Msg)as Named.
destruct(Qz1d2c.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body FEMPTY dispatch_message_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Msg v V)as[w ->].
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al (conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a _;exact(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))a).
-- unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Room & Top & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as <-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite frame_slot_offset in E by lia;lia.
* destruct q;try discriminate Frame;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_frame_offset _ _ Frame)as(i & Inside & ->).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr _ Al (conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(store_above s t _ _ (ev+n2w i)%w scratchStart Ms (gas_address_eval s _ ev i SiteEv)
ltac:(rewrite frame_slot_offset by(destruct Cells;lia);pose proof(proj1 Rec);lia) Run a ltac:(lia)).
-- destruct(Qz1d2c.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Frame v V)as(w & ->).
unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (gas_address_eval s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite frame_slot_offset in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cur:active_child x ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs & Args & Lookup & Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx (arithmetic_reader_sound 8 f Reader vs body ls rt Lookup (set_locals ls(dec_clock x)) y o (proj1 Mx) Run) Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(quiet_call_finishes_as_return x y _ args body ls rt o (proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(alloc_call_frame x y args body ls rt ret (proj1 Mx) Enter Run)as(h & nb & Hp & _ & _ & Mem & D & B & _ & G & Top & Fit & End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as <-.
refine(Move x y Mx Prior h (heap_next h nb) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hp Top (aligned_heap_next h nb)
ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate)) _ D B (fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m (ev+n2w 112)%w)Mem)).
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(dispatch_writer_classes f Mut)as[Fee|Data].
+ pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look (set_locals ls(dec_clock x)) y o (proj1 Mx) Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:heap_ptr_at y hp)by(unfold heap_ptr_at;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq) Dom Byte _ _).
* intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(run_memory_cell body(set_locals ls(dec_clock x))a (proj1 Mx)
(below_frame_fee_footprint x _ _ _ _ _ ev a (proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
* exact(run_memory_cell body(set_locals ls(dec_clock x))(ev+n2w 112)%w (proj1 Mx)
(separated_fee_writes x _ _ _ _ _ ev _ (proj1 Mx)Cur (message_outside_fee_words ev Rec) Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
+ pose proof(entry_reached dispatch_body en site x f args body ls rt At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y (Phase site f x Visit0 Mark) Data NoCopy Here At Enter Run Good ltac:(lia) Cur
(Same x (set_locals ls(dec_clock x)) Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:preserves_phrase dispatch_body en P dispatch_alloc).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & FloorH & _).
destruct(dispatch_allocated_copy s t h o Ms Ptr Max Run Good)
as(mid & last & Visit & Named & Tail & End & Top & Fit & G & Dom & Byte & Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h (heap_next h(n2w 24)) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top (aligned_heap_next _ _) ltac:(lia) (G journal_key ltac:(discriminate)) _ Dom Byte (fun a Bound _=>Words a (or_introl Bound)) _).
2:{ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(mapped_preserved _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml (f_equal (@memory_globals _) End) (f_equal (@memaddrs _ _) End) (f_equal (@be _ _) End)).
set(top:=heap_next h(n2w 24))in *.
set(R:=add_interval owns h top).
assert(Expanded:runtime_tables_owning mid bs tx msg fence first R).
{ refine(reserved_tables_across_fresh_region s mid bs tx msg fence first h top owns _ _ (proj1(proj1(proj1(proj1 Prior)))) Ptr Top (aligned_heap_next _ _) ltac:(lia)
(G (strlit "bs") ltac:(discriminate)) (G (strlit "ts") ltac:(discriminate)) Dom Byte (fun a Bound=>Words a(or_introl Bound))).
intros b len [Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_ & Cat) & Sep) & Rest) & Extra);exact(conj(conj(conj(conj Expanded Cat) Sep)Rest)Extra). }
assert(Copied:copied_warm_header mid ev msg).
{ exact(allocated_warm_header s mid ev msg bs tx fence first h owns (proj1(proj1(proj1(proj1 Prior))))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached dispatch_copy_rest mid site x ->dispatch_buffer_site site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid dispatch_copy_rest (fun _=>false) dispatch_buffer_site (or_introl Region) To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans) mid o last (reached_root _ _) Stage Tail Good)
as((((Rt & Cat) & Sep) & Rest) & Extra).
exact(conj(conj(conj(conj(runtime_table_restriction last bs tx msg fence first R owns (fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:preserves_phrase dispatch_body en P dispatch_body).
{ refine(Check owns en dispatch_body copy_leaf dispatch_outer_site Region (reached_root _ _) _ _ (proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z (reached_root _ _) Initial Exec);destruct r;exact Flow || contradiction.
Qed.
End Dispatch.

End ClearArea.
End Qz3bc3.

Module Qz3bc4.
Import Qz3bc2 Qz35af Qzdcb Qz1ba Qzd52.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz473 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz81 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qz4f Qz159 Qzc09 Qzc0c Qz4a Qz1 Qz17a Qz2ac Qz23 Qz5 Qz3 Qzab4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3b8b Qz330f Qz3b86 Qzd0e Qz621 Qze3 Qz31e Qz8c Qzde Qzd4 Qzddd Qze50.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap_journal (en x z:S) site args body ls rt r:
mapped en ->dispatch_order en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached dispatch_body en site x ->calls_here site(strlit "compute_jumpdests")args ->
Qz81.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow (((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At (observe_call _ _ _ Here (or_introl eq_refl)))
as((fp & sp & Fp & Sp & Range & Upper) & (h & fp0 & sp0 & (_ & Fp0 & Sp0) & _ & _ & Floor & _)).
rewrite Fp in Fp0;injection Fp0 as <-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look call z ex (proj1 Mx) Eval). }
destruct(bitmap_call_length x z args body ls rt v Mx Enter Eval)as(len & -> & N & Fit).
destruct(compute_jumpdest_footprint call z len fp sp v (proj1 Mx) N Fit Fp Sp Range Eval)as(bm & _ & Base & End & G & Keep).
pose proof(proj1 Gr)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Top:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)
by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns (proj1 Gr) Region Ptr Top
(N.le_refl _) _ _ D B _ LogBefore _ Fee St);try (rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(registered_scan_handler_field call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al (conj(N.le_refl _)Max) _ D B W).
intros k [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+ refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al (conj(N.le_refl _)Max) ltac:(lia) ltac:(lia) ltac:(lia) _ _ D B W Cold Cache).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* intros k [-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+ refine(transfer_fields_message_write call z bs tx msg fence first addresses hp hp 48 ev owns (proj1 Gr) Region
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) D B _ W _ Fields).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* unfold gas_cell;apply Keep;right;lia.
Qed.
End Dispatch.

End ClearArea.
End Qz3bc4.

Module Qz3bc5.
Import alignment.
Import Qz3b90 Qz35b5 Qz3bc2 Qz35ad Qz34f2 Qz1e12 Qzdcb Qzd5e Qzd57 Qz662 Qzdef.
Import Qz1e1a Qz870 Qz3e4.
Import Qz8b1 Qz3d2 Qzaa2 Qz1e10 Qz1e1d Qz1e24 Qz1d30 Qz1d31 Qz1d34 Qz3b8f Qz1d33 Qz621 Qzaa3 Qz1e09 Qze2a Qz1e19.
Import Qz3b8e.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qzde Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import extra.
Import Qz874 Qz6a5 Qzc08 Qz1e0e Qz1e12 Qz873 Qz1d2f Qz662 Qzd5e Qz8c5 Qz6aa Qz6a8 Qzd60 Qz184 Qz8c2 Qz8c Qz6ac Qz17c.
Import Qz1e13 Qz1e0f Qz3b8d.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).




Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma mark_journal (s t:S) side row dst key value ret:
(forall b len,base b len ->owns b len) ->
List.In row(mark_schedule side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder side bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
mark_query s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q (Seed & Fee & St) Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret
(proj1(proj1(proj1 Seed))) Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.

Theorem code_mark_journal x z body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
mapped start ->reached Qz1e.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
Qz81.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z body ls rt r Sub Rec M At KeyAt En Eval Flow (proj1 Seed))as Post.
destruct Seed as(Seed & Saved);destruct KeyAt as(bs0 & Bs0 & Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments transaction_code) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
set(key:=block_key_address bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(account_setter_entry x transaction_code body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(mark_journal call z (Some false) (Build_record_table 40 52 56 8) dst key (n2w 1) v Sub
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(cbn;tauto) Slot Mx Dst Key Val Eval _ (conj Seed Saved) Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.


Theorem address_mark_journal x z field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->mapped x ->
(field=Qz873.transaction_reads \/field=block_reads) ->
(exists key,has_word x(strlit "addr")key /\owned_query 20 owns key) ->
Qz81.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow (Seed & Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key & Named & Query).
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & First & End & Bs & Ts & _).
destruct(account_setter_entry x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(has_word x(strlit "addr")actual)in Actual;
unfold has_word in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(mark_journal call z (Some false) (Build_record_table 8 20 24 32) dst key (n2w 1) v Sub
ltac:(now left) ltac:(now left) Slot M D K V Eval _ (conj Seed Saved) Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
refine(mark_journal call z (Some true) account_index_table dst key (n2w 1) v Sub
ltac:(apply in_or_app;right;now left) I Slot M D K V Eval _ (conj Seed Saved) Post).
split;[reflexivity|now right].
Qed.
End Storage.

End ClearArea.
End Qz3bc5.

Module Qz3bc6.
Import Qz3bc2 Qz35af Qzdcb Qz1ba.
Import Qz3bc5.
Import Qz1e1a Qz870 Qz3e4.
Import Qz8b1 Qz3d2 Qzaa2 Qz1e10 Qz1e1d Qz1e24 Qz1d30 Qz1d31 Qz1d34 Qz3b8f Qz1d33 Qz621 Qzaa3 Qz1e09 Qze2a Qz1e19.
Import Qz3b8e.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qzde Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import extra.
Import Qz874 Qz6a5 Qzc08 Qz1e0e Qz1e12 Qz873 Qz1d2f Qz662 Qzd5e Qz8c5 Qz6aa Qz6a8 Qzd60 Qz184 Qz8c2 Qz8c Qz6ac Qz17c.
Import Qz1e13 Qz1e0f Qz3b8d.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).



Theorem warm_phase_journal (en u z:S) q args p ls rt o lower:
mapped en ->frame_record ev ->dispatch_phase msg addresses ev en owns q (strlit "warm_address") u ->
(forall b len,base b len ->owns b len) ->
dispatch_data_writer (strlit "warm_address")=true ->calls_here q (strlit "warm_address") args ->
reached dispatch_body en q u ->Qz81.entry_call u(strlit "warm_address")args p ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->finish_or_error o ->
lower<=clock z ->active_child call ev ->P call ->
active_child en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_ & Outer)|(key & top & mid & Eq & Mark & Path & At & Name & Al & Size & Copied)].
{ exfalso;exact(outer_dispatch_cold q _ args W Outer Here eq_refl). }
unfold dispatch_buffer_site in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(delegated_read_shape q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(copied_warm_shape q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(copied_warm_preserves mid u z q key ev p ls rt o lower P (fun _=>False)
(proj1(path_mapped _ _ _ _ M Path)) Name At Warm Enter Ac Run Flow Time Seed _ (path_mapped _ _ _ _ M V) _)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms
(f_equal (@globals _ _) Same) (f_equal (@memaddrs _ _)Same) (f_equal (@be _ _)Same)
(fun a _ _=>f_equal (fun m=>m a)(f_equal (@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:ordinary_warm_target s msg dst).
{ assert(EvMid:active_child mid ev).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev Path));exact Active. }
exact(copied_warm_target_before_set mid u s q ev msg dst (proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _ (path_mapped _ _ _ _ M V) Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t None (Build_record_table 152 20 24 4) dst key (n2w 1) ret Sub ltac:(now left) I (proj1 Target) Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec Ms T K Val Exec (proj1 Old) Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(allocated_message_query key top addresses Al Size)].
Qed.
End Storage.

End ClearArea.
End Qz3bc6.

Module Qz3bc7.
Import Qz3bc2 Qz35af Qzdcb Qz1ba Qzd52.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz473 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz81 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qz4f Qz159 Qzc09 Qzc0c Qz4a Qz1 Qz17a Qz2ac Qz23 Qz5 Qz3 Qzab4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzaa2 Qz1d35 Qz4f5 Qz55 Qz54 Qz1c6c Qz31e Qz8b8 Qz2b5 Qz17c ProtectedGlobal Qz1d45 Qz709 Qz31b Qz123e Qz16f7 Qz173.
Import Qz8d7 Qz477 Qz873 Qz1d2f.

Import Qz1d47 Qz1d46 Qz3b8b Qz2d13 Qz330f Qz3b86 Qz1e Qzde Qzd4 Qz4a Qze50 Qz150a Qze3.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_journal_sites (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->Qz81.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem account_journal_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
calls_here site f args ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz1e.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial (Witness & Calls).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t
Rec Region Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold dispatch_data_writer in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(checked_callee_tree x z f args body ls rt r P lower account_atom account_leaf 5 M _ _ _ Non
(account_writer_checked f W NC NB) Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply account_witness_site_exact in A;subst a;exact(Witness u o t At Run Out Time Prior).
+ destruct(dispatch_set_site_exact a A)as[tab ->].
destruct(dispatch_set_exit tab u t o (proj1(path_mapped _ _ _ _ (M:mapped call) At)) Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
refine(Same fin (set_locals(locals u)fin) (mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl _).
exact(Calls (dispatch_set_call tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl))) ltac:(discriminate) At (conj eq_refl eq_refl) En SetRun I Time
(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t (or_introl Good) Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root (entry_reached body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
destruct(quiet_call_finishes_as_return u t (strlit "acct_empty") xs p loc sh o (proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(empty_account_floor (w2n h)sub t _ Mu (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run I)as(top & Top & Grow).
destruct(empty_account_alignment sub t _ Mu (ex_intro _ h(conj Ptr Al)) Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(full_globals_sound name _ (preserves_key_sound name 5) (function_body guestFn_acct_empty) (Check name K) sub t _ (proj1 Mu) Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns (proj1 Gr) Region Ptr Top
(proj1 Grow) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) LogBefore _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_count sub t _ (proj1 Mu) Run). }
split.
+ exact(registered_scan_handler_field sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_ws sub t _ (proj1 Mu) Run).
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub t bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(empty_account_high input ctxt s0 k sub t (ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.

End ClearArea.
End Qz3bc7.

Module Qz3bc8.
Import Qz3bc2 Qz35b9 Qzdcb Qz1ba Qz3bc7 Qz3b92 Qz165b Qzcee Qzdef.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz8c5 Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qzde Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(block_key_address bs).
Hypothesis KeyLog:w2n(block_key_address bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Definition journal_read_sites lower (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call (dispatch_set_call tab) u ->
calls_here (dispatch_set_call tab) (strlit "htab_set") xs ->
Qz81.entry_call u (strlit "htab_set") xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem storage_journal_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
journal_read_sites lower body call ->
account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx (Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & tab & ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin
(reached_trans _ _ _ _ _ _ At Visit))as(bs0 & Name & Key).
destruct Seed as(Seed & Fee & St).
pose proof(proj1(proj1(proj1 Seed)))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args p ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range en z (block_key_address bs) v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:heap_ptr_at z h)by(unfold heap_ptr_at;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns (block_key_address bs) 0 (N.le_0_l _) BSKey KeyLog
_ _ (proj1(proj1(proj1 Seed))) Ptr Top (N.le_refl _) ltac:(now rewrite G) ltac:(now rewrite G)
Dom B _ LogBefore ltac:(now rewrite G) Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply message_prefix_region.
- intros;apply W;lia.
Qed.
End Storage.

End ClearArea.
End Qz3bc8.

Module Qz3bc9.
Import Qz3bc2 Qz35b9 Qzdcb Qz1ba Qz3bc7 Qz3b92 Qz165b Qzcee Qzdef.
Import Qz3b4 Qz55 Qz6b4 Qz60f.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Qz5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2e0c Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1e6e Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qzd5d Qz1e60 Qz1e64 Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz1d35 Qz1c6c Qz60c Qz479.
Import Qz1e63 Qz1e68 Qz1e5e Qzc08 Qzc06.
Local Opaque evaluate guest_table guestAst.

Import Qz2e0e Qz1e68 Qz1e73 Qz2e0f.

Import Qz3b8b Qz3b8a Qz3b84 Qz1c54 Qz16af Qz17ef Qzdf7 Qz621 Qz1d48 Qzd08 Qz8af Qz36d Qzde Qz4f Qz2e2f Qz1e63 Qz4a Qz1631.
Section Witness.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(block_key_address bs).
Hypothesis KeyLog:w2n(block_key_address bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Theorem witness_journal input ctxt s0 k lower after depth en (s t:S) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->opened_child_layout after ev ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
reached depth_prepare depth dispatch_body en ->reached dispatch_body en after_block_read s ->
(forall b len,base b len ->owns b len) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(after_block_read,s)=(r,t) ->launch_flow r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root (Rec & _ & rec0 & Cur & Ahead) At Same Entry Visit Sub BA AF AB BT Run Flow Cut
(((Gr & Ix) & (Cold & Cache) & (Q & Link & Src & Dst)) & Fee & St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=guest_table)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(path_code _ _ C _ _ Hit)as Code.
destruct(witness_flow_return s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & _).
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & Early).
assert(Order:input_nibble_order (set_clock k s0) w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read s w D Origin
(reached_trans _ _ _ _ _ _ At Rel) Order)as(nib & Bound & Gap).
pose proof Live0 as(h0 & H & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
pose proof(account_witness_registered_owned input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns
Prefix D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Top & Al & Lim & _ & _ & _ & _ & _ & BsT & TsT & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(witness_word_kept s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(returning_marked_heap_floor after_block_read s t (w2n h) v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Top;rewrite Top in Hn;injection Hn as <-.
assert(Check:List.forallb(Qz17c.entry_ok journal_key ws_member)(functions guestAst)=true /\
keeps_key journal_key ws_member after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns (block_key_address bs) (w2n w)
Le BSKey KeyLog _ Prefix (proj1 Gr) Ptr Top (proj1 Grow)
(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) Dom Byte (fun a Lw Hi _=>Keep a Lw Hi) LogBefore
(run_keeps_key _ _ (proj1 Check)(after_block_read,s) Code (proj2 Check) _ _ Run) Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(account_witness_index_separation input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v
D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa _ ltac:(lia) BT Ix Run Cut).
exact(conj(runtime_table_restriction s bs tx msg fence first owns _ Sub (proj1 Gr))(proj2 Gr)).
- split.
+ destruct(returning_marked_heap_floor after_block_read s t (w2n h) v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Top;rewrite Top in Hn;injection Hn as <-.
exact(proj2(packet_interval (set_clock k s0) s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w
Ptr Top Al Grow Dom Byte (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (after_block_read,s) Code eq_refl _ _ Run)
Name Keep (proj1 Gr) Cold Cache)).
+ split.
* destruct(regular_rows_older s t bs tx msg fence first owns h (proj1 Gr) Prefix Ptr Q Dom Byte (eq_trans TsT(eq_sym Ts))
(fun a Low High=>Keep a ltac:(lia) High))as(Storage & Rows).
exact(conj Storage(ex_intro _ top(conj Top(account_row_at_heap t bs tx msg fence first owns h top (proj1 Grt) Top Rows)))).
* destruct(reached_depth_record_order _ depth C To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(depth_witness_order depth s _ (path_code _ _ C _ _ To)Order0 Rel)as(fp & sp & Fp & Sp & Range).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite frame_slot_offset by lia;reflexivity).
split.
-- exact(eq_trans(witness_high_cell input ctxt s0 k en s t v nib (ev+n2w 112)%w h sp lower D Dispatch Visit
ltac:(lia) Ptr Max Sp ltac:(lia) U Pa Cut Bound ltac:(lia) Run) Link).
-- assert(Eq:forall i,i<=168 ->gas_cell t msg i=gas_cell s msg i).
{ intros;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.

End ClearArea.
End Qz3bc9.

Module Qz3bca.
Import Qz3b95 Qz3bc2 Qz3bc3 Qz3bc4 Qz3bc6 Qz3bc7 Qz3bc5 Qz3bc8 Qz3bc9 Qzd52.
Import Qz1e1b Qzaa3.
Import Qz1d30 Qz1e24.
Import Qz3b8e Qz1e09.
Import Qz1e15 Qz3b90 Qz873 Qz673.
Import Qz3b91 Qz1d2f.
Import Qz3b92 Qzd65 Qz8b7 Qz8f2.
Import Qz3b8c.
Import Qz3b93 Qze44 Qz8af Qzd0e Qz450 Qz1dc1 Qz4a.
Import Qz150a.
Import Qz3b8f Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3b8b Qz170e Qz16af Qz170b Qz618 Qz81 Qz479 Qz4e8 Qze01.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz3b8a.
Import Qz3b85.
Import Qz3b89 Qz1e6f.

Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3b87 Qz3b82 Qz3b80 Qz3218.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3304 Qz3329 Qz473 Qz3dc Qz3b94 Qz670 Qzde.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet) msg fence first owns /\index_message_separation s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,add_interval
(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len).

Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal (after:S) frame:=
forall depth,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,calls_here site (strlit "set_delegation") args ->
reached depth_prepare depth site x ->Qz81.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->J frame call ->J frame y.

Theorem journal_helpers input ctxt s0 k (after depth:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1e.entry_call start process_child_tail after ->
wrapper_packet_origin start lower process_child_tail after msg packet ->Covered ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->active_child after frame ->mapped depth ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->

w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owns fence(w2n first-w2n fence) ->
(forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w) ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
delegation_journal after frame ->
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) ->
forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare depth site x ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq BSKey KeyLog LogBefore Region Order (_ & Plain) Auth NZ.
pose proof(proj1 Layout)as Rec.
assert(Ev:active_child depth frame)by(unfold active_child;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 M);
apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:active_child call frame).
{ unfold active_child;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare depth site x (proj1 M)depth_keeps_active Visit));exact Ev. }
unfold depth_helper in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- exact(Auth depth At Eq NZ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
pose proof(entry_reached depth_prepare depth site x _ args dispatch_body ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur (proj1 Data0))as(Recipient & Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
LogBefore call y o (path_mapped _ _ _ _ M Entry) Cur Rec Cells Data0 Region Eval Good Cut
(fun gate Re I=>Warm gate Re (proj1 I)) _).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> & _)|(k0 & t0 & m0 & -> & _)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,add_interval (message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->R b len)
by(intros b len O;exact(Inc b len (Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+ exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r (path_mapped _ _ _ _ M Entry) (Order call Entry) RegionR V H E Run Valid Init).
+ pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(entry_reached depth_prepare depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf) Writer NotCopy Other H E Run Valid Bound
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Sub)) Rec RegionR Init
(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower process_child_tail after p sub Decls Begin Origin (reached_trans _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub) Rec CoverR Early TxEnd
(conj _ _))).
* intros d res last Inside Exec Flow0 Budget Start.
pose proof(entry_reached dispatch_body call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(reached_trans _ _ _ _ _ _ FromCall Inside) CoverR BA AF AB BT Exec Flow0 Budget Start).
* intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_ <-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA (or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec (proj1(proj2(proj2(proj2(proj1 Data0))))) Recipient Phase CoverR Writer Other H V E Inside (or_intror eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last Qz873.transaction_reads fn setloc out result CoverR Rec MapA (or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qz873.transaction_reads
Mc Cur Rec (proj1(proj2(proj2(proj2(proj1 Data0))))) Recipient Phase CoverR Writer Other H V E Inside (or_introl eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(declaration_domain guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0 (reached_trans _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(dispatch_warm_set_caller u a name xs p loc sh (proj1(path_mapped _ _ _ _ M Leaf)) Writer E Inside).
Qed.

End Tail.

End ClearArea.
End Qz3bca.

Module Qz3bcb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzaaf Qzd4 Qz3 Qz17c Qz4e8 Qze11 Qz1 Qz618 Qzdc0 Qz150a Qzd62 Qz3e4 Qz4a Qzde Qze50 Qz15bc Qz8b1 Qz170b Qz473 Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz1d2b Qz1d30 Qz2ac Qz3d2 Qze01 Qze45 Qzd78 Qz31e Qz81 Qz8b8 Qz479 Qz55 Qz170e Qz16af Qz1d2a Qz3b4 Qze3 Qzf0d Qz5 Qz1e Qz899 Qz159 Qz1c7 Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2d07 Qz3b86 Qz330f Qz3b8a Qz3218 Qz3b80 Qz3b85 Qz4f.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3b8b Qz1d4f Qz1d1b Qz1d6e Qzab0 Qz889 Qz318.
Local Example delegation_ws:keeps_key(strlit "ws")outside_state_init deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Theorem authorization_cache_at_loop (call head:S) written:
mapped call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
reached deleg_body call authorizations_loop head ->
heap_ptr_at call written ->written_frame call head written ->Data call ->
(registered_scan_tables head bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\
index_message_separation head msg) ->Data head.
Proof.
intros M Rec Region Path H (Names & Dom & Byte & (hp & h & P & Q & Le) & Keep)
((Gr & Ix) & (Cold & Cache) & Fields) Scan.
pose proof(proj1(proj1 Scan))as(top & os & fs & wm & Ptr & A & Max & _).
unfold heap_ptr_at in H,P,Q;rewrite H in P;injection P as <-.
unfold heap_ptr_at in Ptr;rewrite Ptr in Q;injection Q as <-.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 M) delegation_ws Path))as World.
split;[exact Scan|];split.
- refine(packet_cache_message_write start call head written top bs pl rows n bo arr tx log buf msg fence first packet 48
H Ptr A (conj Le Max) ltac:(lia) ltac:(lia) ltac:(lia) World _ Dom Byte _ Cold Cache).
+ intros k [-> | ->];apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
- refine(transfer_fields_message_write call head bs tx msg fence first addresses written top 48 ev owns (proj1 Gr) Region
H Ptr Le ltac:(lia) ltac:(lia) ltac:(lia) Dom Byte _ _ _ Fields).
+ apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
+ unfold gas_cell;apply Keep;right.
destruct Rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite frame_slot_offset by lia;change(scratchStart<=w2n ev+112);lia.
Qed.
End Depth.

End ClearArea.
End Qz3bcb.

Module Qz3bcc.
Import Qz1631 Qz44f.
Import Qz35be Qz1620 Qzf0d Qz31b Qz5d5 Qz1d2a Qz1e17.
Import Qz1e1b Qzaa3.
Import Qz1e20 Qze11 Qz1e18 Qz3b95 Qze50.
Import Qz1d30 Qz1e24.
Import Qz3b8e Qz1e09.
Import Qz1e15 Qz3b90 Qz873 Qz673.
Import Qz3b91 Qz1d2f.
Import Qz3b92 Qzd65 Qz8b7 Qz8f2.
Import Qz3b8c.
Import Qz3b93 Qze44 Qz8af Qzd0e Qz450 Qz1dc1 Qz4a.
Import Qz150a.
Import Qz3b8f Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3b8b Qz170e Qz16af Qz170b Qz618 Qz81 Qz479 Qz4e8 Qze01.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz3b8a.
Import Qz3b85.
Import Qz3b89 Qz1e6f.

Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3b87 Qz3b82 Qz3b80 Qz3218.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3304 Qz3329 Qz473 Qz3dc Qz3b94 Qz670 Qzde.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).

Definition initial_dispatch_sites (after:S) (frame:word 64):=
(forall depth,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
~(exists te,gas_cell depth msg 8=Word te /\gas_cell depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,calls_here site (strlit "set_delegation") args ->
reached depth_prepare depth site x ->Qz81.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->Data frame call ->
Data frame y /\forall w,gas_cell after frame 168=Word w ->ordinary_warm_target after msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
forall a,authorization_header_address frame msg w a ->memory y a=memory x a).

Theorem initialized_dispatch_sites input ctxt s0 k (after last:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(block_key_address bs)+52<=w2n bo ->
w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->opened_child_layout after frame ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns (block_key_address bs)(receipt_region_size (block_key_address bs) arr) ->
owns packet(w2n stop-w2n packet) ->
mapped after ->frame_record frame ->gas_cell after frame 112=Word msg ->
message_warm_handle after frame msg ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->w2n stop<=scratchStart ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
owns fence(w2n first-w2n fence) ->Data frame after ->
initial_dispatch_sites after frame ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link (w & Ev & Slot & Handle) Recipient (w' & Target & Floor & Msg & Bound)
Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as <-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:active_child depth frame)by(unfold active_child;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);
apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:gas_cell depth frame 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Facts:ordinary_recipient_cells en msg bs /\gas_cell en frame 168=Word w /\ordinary_warm_target en msg w).
{ refine(dispatch_seed_from_delegation depth en frame msg bs w Md Cur Cells Rec DepthLink _
ltac:(unfold gas_cell;rewrite Mem;exact Slot) _ Floor ltac:(lia) _ Entry).
- destruct Recipient as(ptr & Low & High & Src & Dest);exists ptr;unfold gas_cell in *;rewrite Mem;auto.
- unfold ordinary_warm_target,gas_cell in *;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(delegation_entry_memory depth x q args (proj1 Md)Visit Here) Same)as Copy.
pose proof(entry_reached depth_prepare depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ To Inside)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,gas_cell depth msg 8=Word te /\gas_cell depth te 152=Word(n2w 0)).
{ intros(te & Env & Zero).
pose proof(empty_depth_no_delegation depth x frame msg te q (proj1 Md) Cur
(scalar_frame_access depth frame 112 Md Rec ltac:(lia) eq_refl) DepthLink Env Zero Visit)as Bad.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in *.
assert(Ac:active_child c frame)by(unfold active_child;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));
rewrite (f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
after c Rec Region M (f_equal snd Copy) (reached_domain _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit) _ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia) Ac Prior)
w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0 & Slot0 & Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables & Cat) & Sep).
pose proof Tables as(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & _).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia) BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite <-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia) ltac:(lia) Origin Root Layout To Same Entry Active
(proj1(proj2(proj2(proj2 Init)))) Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock)
(conj(conj Small Cat)Sep)) gate AtGate).
Qed.
End Tail.

End ClearArea.
End Qz3bcc.

Module Qz3bcd.
Import Qz35ac Qz35af Qz3bc2 Qz3bca Qz1ba Qzd52.
Import Qz3bcb Qz3bcc Qz1e2c Qz1d6e Qz1d1c Qz1d4f Qz1d4c Qzab0 Qz6a4 Qz19d2 Qz477 Qz149 Qz54.
Import Qz1631 Qz44f.
Import Qz35be Qz1620 Qzf0d Qz31b Qz5d5 Qz1d2a Qz1e17.
Import Qz1e1b Qzaa3.
Import Qz1e20 Qze11 Qz1e18 Qz3b95 Qze50.
Import Qz1d30 Qz1e24.
Import Qz3b8e Qz1e09.
Import Qz1e15 Qz3b90 Qz873 Qz673.
Import Qz3b91 Qz1d2f.
Import Qz3b92 Qzd65 Qz8b7 Qz8f2.
Import Qz3b8c.
Import Qz3b93 Qze44 Qz8af Qzd0e Qz450 Qz1dc1 Qz4a.
Import Qz150a.
Import Qz3b8f Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3b8b Qz170e Qz16af Qz170b Qz618 Qz81 Qz479 Qz4e8 Qze01.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz3b8a.
Import Qz3b85.
Import Qz3b89 Qz1e6f.

Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3b87 Qz3b82 Qz3b80 Qz3218.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3304 Qz3329 Qz473 Qz3dc Qz3b94 Qz670 Qzde.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition journal_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached Qz1e.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last.

Theorem delegation_from_journal_loop (after:S) frame:
mapped start ->reached Qz1e.entry_call start process_child_tail after ->
frame_record frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->message_warm_handle after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n log+journal_bytes<=w2n tx ->
journal_authorization_loop after frame ->
delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient (tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active (Live & Fee & Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) To)as Md.
pose proof(eq_trans(delegation_entry_memory depth x site args (proj1 Md)Visit Here) Eq)as Copy.
assert(Same:memory_globals call=memory_globals after)by exact Copy.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof(entry_reached depth_prepare depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ Md Visit)) Fn Look)as Shape;subst body.
assert(Rd:eval call authorization_msg=Some(ValWord msg)).
{ apply(frame_slot_read call frame 112 msg Active (scalar_frame_access call frame 112 Mc Rec ltac:(lia) eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:ordinary_recipient_cells call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold gas_cell in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=preparation_outcome raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[finish_or_error]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(authorization_count_cut call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet)msg fence first owns
Mc (proj1 Live) Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & CountKeep & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names & Dom & Byte & (hp & h & P & Q & Le) & Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns (proj1(proj1(proj1 Live)))
Region H Q Le _ _ Dom Byte _ LogBefore CountKeep Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same (ex_intro _ depth(conj To(conj Eq Inside))) Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia) Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region
(mapped_preserved _ head _ _ Run (path_mapped _ _ _ _ Mc Site)) (f_equal (@globals _ _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End) _ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal (@memory _ _) End:memory y=memory last)).
Qed.
End Tail.

End ClearArea.
End Qz3bcd.

Module Qz3bce.
Import Qz3bc2 Qz54.
Import lemmas.
Import Qz3b8b Qz35af Qz34f2 Qz35ad Qzdcb Qz1ba Qzd52.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzaaf Qzd4 Qz3 Qz17c Qz4e8 Qze11 Qz1 Qz618 Qzdc0 Qz150a Qzd62 Qz3e4 Qz4a Qzde Qze50 Qz15bc Qz8b1 Qz170b Qz473 Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz1d2b Qz1d30 Qz2ac Qz3d2 Qze01 Qze45 Qzd78 Qz31e Qz81 Qz8b8 Qz479 Qz55 Qz170e Qz16af Qz1d2a Qz3b4 Qze3 Qzf0d Qz5 Qz1e Qz899 Qz159 Qz1c7 Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2d07 Qz3b86 Qz330f Qz3b8a Qz3218 Qz3b80 Qz3b85 Qz4f.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+journal_bytes<=w2n tx.

Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation D:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma same_journal (s t:S):
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee St.
pose proof Gr as(hp & old & fresh & warm & Ptr & _).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _) ltac:(now rewrite Gl) ltac:(now rewrite Gl) Dom Byte _ Bound ltac:(now rewrite Gl) Fee St).
intros;now rewrite (f_equal fst Eq:memory t=memory s).
Qed.

Theorem depth_replay (after depth finish handler:S) v:
runtime_tables_owning after bs tx msg fence first owns ->
fee_links tx log after ->untouched_storage after tx fence ->
reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
mapped depth ->active_child depth ev ->frame_record ev ->handler_frame_cells ev ->
D depth ->owns fence(w2n first-w2n fence) ->
evaluate(depth_prepare,depth)=(preparation_outcome true v,finish) ->
lower<=clock finish ->state_frame handler=state_frame finish ->
(forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare depth site x ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->J call ->J y) ->

fee_links tx log handler /\untouched_storage handler tx fence.
Proof.
intros Gr Fee St Hit Eq M Active Rec Cells Data Own Run Cut Same Calls.
pose proof(same_journal after depth Gr Own Eq (reached_domain _ _ _ _ Hit)
(Qze50.reached_byte_order _ _ _ _ Hit) Fee St)as Seed.
destruct(depth_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
Bound depth finish _ M Active Rec Cells (conj Data Seed) Own Run ltac:(simpl;auto) Cut Calls)as(F & Links & Stored).
refine(same_journal finish handler (proj1(proj1(proj1 F))) Own _ _ _ Links Stored).
- exact(f_equal memory_globals Same).
- exact(f_equal memaddrs Same).
- exact(f_equal be Same).
Qed.
End Depth.

End ClearArea.
End Qz3bce.

Module Qz3bcf.
Import Qz22e9 Qz1e46.
Import panLang.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.


Import Qz32fe Qz3301 Qze99 Qz81 Qz54 Qz2ac.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz13cc Qzf3f Qzf40 Qzf3e Qzf41 Qze45 Qz36d Qz8b1 Qz5d5 Qzde Qz2b5 ProtectedGlobal Qz17c Qz64e Qz1 Qz1c6 Qz1e Qz18 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz55 Qz54 Qze3.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz3b80 Qz13ce Qz2e36.
Import Qz8b7 Qz3 Qz1e6f Qz167f Qz16f5 Qz1684 Qz473 Qz18 Qz2ac Qz123e Qz31e Qz81 Qz31b5 Qz3073 Qz2485 Qz15bf Qz5 Qz670 Qz159 Qz173 Qzf41 Qz22e7.
Open Scope N_scope.

Import alignment.

Import Qz2011 Qz1833 Qz182f Qz1683 Qz3ab Qz184b Qz1eda Qz32fd.


Import Qz3b98 Qz8f Qz1ba Qz3b94 Qz36e Qz2485.
Local Example restore_keeps_ev:
call_global_check (strlit "ev")(preserves_key (strlit "ev") 9)(function_body guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem replay_handler_cache (start h t:S) child msg bank rv bs pl rows n bo arr tx log buf address fence first floor packet:
mapped h ->frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->
has_word h(strlit "prep_reservoir")bank ->
caller_table_links h ->creation_journal_bounds bs tx log bo arr floor ->
floored_live h bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
cache_journal_clear h bs arr tx log ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
process_cache_exit start h bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Mh Fr Ev Msg Bank Links Bounds (prior & Live & Floor) Clear Eval Init.
destruct(returning_handler_error_word h t _ Eval)as(err & Err).
destruct(returning_handler_cleanup h t _ Eval)as(_ & EndRun);rewrite(proj2 cleanup_order)in EndRun.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl EndRun)as(u & Call & Rest).
pose proof(mapped_preserved _ _ _ _ Call Mh)as Mu.
assert(Both:process_cache_exit start u bs arr tx msg fence first packet /\active_child u child /\locals u=locals h).
{ destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & value & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn Look)as ->.
set(en:=set_locals ls(dec_clock h))in *.
split.
- apply(process_exit_frame start z (set_locals (locals h) z) bs arr tx msg fence first packet eq_refl).
refine(restore_process_cache start en z bs pl rows n bo arr tx log buf address msg fence first floor packet value prior
Mh (caller_table_links_frame h en eq_refl Links) Bounds (rollback_live_p_frame h en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live) Floor _ Body _).
{ intros world item Cache Place b len Seg Up Late count i hp r N Lt Slot H Ready No.
exact(Clear world item (live_cache_same en h world item Cache eq_refl eq_refl eq_refl) Place b len Seg Up Late
count i hp r N Lt Slot H (reusable_ready_frame en h hp r eq_refl Ready) No). }
exact(process_exit_frame start h en _ _ _ _ _ _ _ eq_refl Init).
- split;[|reflexivity].
change(active_child z child);unfold active_child.
rewrite(full_globals_sound (strlit "ev") _ (preserves_key_sound (strlit "ev") 9) _ restore_keeps_ev en z _ (proj1 Mh) Body).
exact Ev. }
destruct Both as((world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place &
(hp & Ptr & A & Cap & Low & Ready) & Gap & Apart & Tables) & Evu & Names).
assert(Keys:forall k,List.In k (map strlit ["ws";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;pose proof handler_cache_keys_ok as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 4) cleanup_stores (Check k I) u t _ (proj1 Mu) Rest). }
assert(Words:forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Lo Ne;refine(cleanup_heap_word u t child msg bank err rv a Mu Fr Evu _ _ _ Lo Ne Rest);
unfold has_word;rewrite Names;assumption. }
pose proof Tables as(top & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory u a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite frame_slot_offset in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame u t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+ exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(cache_regions_frame u t hp hp world item Ready (N.le_refl _) (Keys _ (or_introl eq_refl)) Dom Byte _).
intros b len a Reg Cell;pose proof(cache_regions_fit u hp world item Low Ready b len Reg)as Fit.
unfold contained_word in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold segment_apart in MsgGap;lia.
+ split;[exact Gap|split;[exact Apart|]].
refine(runtime_message_field_frame u t bs tx msg fence first owns hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia)
Tables Region Ptr Top A (conj(N.le_refl _)Cap) _ Dom Byte Keep).
intros k [-> | ->];apply Keys;cbn;tauto.
Qed.

End ClearArea.
End Qz3bcf.

Module Qz3bd0.
Import Qz21ab.
Import Qz107e Qz114a.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qzed2 Qz6a5 Qze96.

Import Qz31e2 Qz3076 Qz3055 Qz1342 Qz15bf Qz22e7 Qzd5a Qz1f45.
Import Qz31e3 Qz31e0.
Import Qz1c74 Qz32ba Qz8b7 Qzd65 Qz1386.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzc08 Qz1432 Qz1c09 Qz1f0a Qz3218 Qz3b80 Qz20d6 Qz1f38 Qz11ce Qz3242 Qzc0d.
Import Parameters.


Import Qz33c4 Qz2d24 Qz182f Qz1659.
Definition cache_below (s:S) cut:=
forall world item,live_cache s world item ->witness_storage_cache s cut world item.

Lemma cache_below_seed (s:S) cut:heap_ptr_at s cut ->cache_below s cut.
Proof.
intros H w i (h & Ptr & _ & _ & _ & Ready).
pose proof(heap_fold s cut h H Ptr)as ->;exact Ready.
Qed.

Lemma packet_lookup (start s t:S) hp top cut bs pl rows n bo arr tx log buf msg fence first packet
(other:word 64->N->Prop):
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
w2n bs<=w2n cut ->w2n cut<=w2n hp ->
(forall a,w2n a+8<=w2n cut ->memory t a=memory s a) ->
lookup_kept s t bs tx msg other ->cache_below s cut ->
runtime_tables_owning s bs tx msg fence first other ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
cache_below t cut /\creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Bound Span Mem Read Below More
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof(Below world item Live)as Old.
pose proof(witness_cache_word_frame s t cut cut world item Old (N.le_refl _) Dom Byte W (fun a _=>Mem a))as NewCut.
assert(New:live_cache t world item).
{ pose proof Live as(_ & _ & _ & _ & Low & _).
exists top;exact(conj Top(conj Al(conj(proj2 Grow)(conj Low
(witness_cache_word_frame s t cut top world item Old ltac:(lia) Dom Byte W (fun a _=>Mem a)))))). }
assert(P:cache_placed t world bs).
{ destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Old as(_ & (_ & Slot) & Size & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros;apply Mem;lia. }
assert(Frame:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X).
{ intros X RT.
pose proof(join_reservations s bs tx msg fence first other X More RT)as Both.
pose proof(runtime_read_transport s t bs tx msg fence first other _ hp top Both (fun _ _ O=>or_introl O)
H Read Top Al Grow BG TG Dom Byte)as Next.
exact(runtime_table_restriction t bs tx msg fence first _ X (fun _ _ O=>or_intror O)Next). }
split.
- intros w i Actual;destruct(live_cache_unique t world item w i New Actual)as(-> & ->);exact NewCut.
- split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.

End ClearArea.
End Qz3bd0.

Module Qz3bd1.
Import Qz10e4.
Import Qz21ab.
Import Qz107e Qz114a.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qzed2 Qz6a5 Qze96.

Import Qz31e2 Qz3076 Qz3055 Qz1342 Qz15bf Qz22e7 Qzd5a Qz1f45.
Import Qz31e3 Qz31e0.
Import Qz1c74 Qz32ba Qz8b7 Qzd65 Qz1386.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzc08 Qz1432 Qz1c09 Qz1f0a Qz3218 Qz3b80 Qz20d6 Qz1f38 Qz11ce Qz3242 Qzc0d.
Import Parameters.


Import Qz33c4 Qz2d24 Qz182f Qz1659.

Import Qz3bd0 Qz330f.

Import Qz35c6 Qz1e20 Qz1d2a Qz44f Qzd2a Qz1631 Qz11c8 Qz1d4f Qz1d6e Qzab0 Qz889 Qz318 Qz17c Qz18 Qz479 Qz55 Qze50.

Definition auth_band (start:S) (bs a:word 64):=
w2n a+8<=w2n bs /\w2n sponge_frontier<=w2n a /\digit_workspace_before start a /\input_nibble_order start a.

Lemma auth_band_cases (start:S) bs pl bo frame msg tab a:
(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a ->
(wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a) \/auth_band start bs a.
Proof. tauto. Qed.

Local Example auth_ws:keeps_key(strlit "ws")outside_state_init deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma authorization_cache_bound (start after call head u:S) q ls bs arr tx msg fence first packet written:
mapped call ->memory_globals call=memory_globals after ->
heap_ptr_at call written ->written_frame call head written ->w2n bs<=w2n written ->
reached deleg_body call q u ->
process_cache_exit start after bs arr tx msg fence first packet ->
(forall a,auth_band start bs a ->memory(set_locals ls(dec_clock u))a=memory head a) ->
cache_below(set_locals ls(dec_clock u))written.
Proof.
intros M Eq H (_ & _ & _ & _ & Words) Bound Path
(world & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live & _) Keep.
assert(G:globals call=globals after)by exact(f_equal snd Eq).
assert(Ptr:heap_ptr_at after written)by(unfold heap_ptr_at in *;now rewrite <-G).
refine(cache_below_header after _ written world item bs (cache_below_seed _ _ Ptr) Live Place _ _).
- change(FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals after)(strlit "ws")).
rewrite (proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 M) auth_ws Path)),G;reflexivity.
- intros a Lo Hi;rewrite Keep.
+ rewrite Words by(left;lia);now rewrite(f_equal fst Eq:memory call=memory after).
+ destruct Work as(Front & _ & (digits & Hp & Early) & nib & Nib & NibEarly).
split;[exact Hi|split;[lia|split]].
* intros d Hd;unfold heap_ptr_at in Hp,Hd;rewrite Hp in Hd;injection Hd as <-;lia.
* intros k K;rewrite Nib in K;injection K as <-;lia.
Qed.

End ClearArea.
End Qz3bd1.

Module Qz3bd2.
Import Qzd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.


Import Qzab0 Qz1d6e.

Import SourceSemantics Parameters.
Import Qz1d1d Qz1d6f Qz1d70 Qz1d6d Qz16af Qz170e Qz170b Qz19d2 Qz1d1c Qz6a4 Qz4a Qz159 Qz4f Qze50.

Import Qz1715 Qz1010 Qz1e2f Qz1d1b.

Import Qz1e30 Qz3b8b Qz330f Qz3b86 Qzde Qz4e8.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz1432 Qz171c Qzf0d Qze97 Qzc0c Qzd65 Qz670 Qze99 Qz2d15.
Section LoopRegions.
Context (start head:S) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex.

Local Definition Inv (s:S):=layout s /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a.
(* The address reservation used by the eventual transfer stays fixed.
   The runtime group may reserve another temporary key during a read. *)
Definition reserved_loop_live u:=Inv u /\Data u.

Theorem reserve_loop (s:S) fresh:
reserved_loop_live s ->runtime_tables_owning s bs tx msg fence first fresh ->
(authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first fresh s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first fresh /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a) /\
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end fresh ev addresses s.
Proof.
intros (((hp & a0 & b0 & X & H & A & Cap & Pair & Bound & Pre & Cov & RC & Idx) &
((RT & Cat) & Sep) & Tb & Wt) & _ & Rest) New.
split;[split;[|exact(conj(conj(conj New Cat)Sep)(conj Tb Wt))]|exact(conj(conj(conj New Cat)Sep)Rest)].
exists hp,a0,b0,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[exact Pair|split;[exact Bound|split;[exact Pre|split]]]]]].
2:{ exact(conj(read_covered_scan_swap s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns fresh X New RC)Idx). }
intros h' os' fs' ws' H' O' R' W' Group'.
destruct RT as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _).
unfold heap_ptr_at in Ptr,H';rewrite Ptr in H';injection H' as <-.
assert(Os:os=os').
{ apply(bound_reusable_rows_unique s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(bound_reusable_rows_unique s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))). }
assert(Ws:ws0=ws').
{ apply(bound_reusable_rows_unique s h h msg _ ws0 ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_intror I)))). }
subst os' fs' ws'.
exact(Cov h os fs ws0 Ptr O R W Group).
Qed.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Lemma reserved_loop_same s t:mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
reserved_loop_live s ->reserved_loop_live t.
Proof.
intros M E D B (A & C);split.
- destruct A as(L & Gr & Pair & Words).
pose proof Pair as(h & a & b & Ptr & Al & Max & _).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
split;[|split;[exact(registered_scan_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+ refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h h Ex L (proj2 Gr) M Ptr Top Al (conj (N.le_refl _) Max) _ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+ exact(authorization_tables_frame s t written second h h Pair Ptr Top Al ltac:(lia) D B (fun c _ _=>f_equal(fun m=>m c)Mem) ltac:(lia)).
+ intros;rewrite Mem;auto.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses s t rec owned M (f_equal snd E) D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Lemma reserve_forget s:reserved_loop_live s ->
authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch s /\Data s.
Proof.
intros ((L & Rest) & Dat);exact(conj(conj(authorization_layout_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Ex L)Rest)Dat).
Qed.
End LoopRegions.

End ClearArea.
End Qz3bd2.

Module Qz3bd3.
Import Qz35c9.
Import Qzd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.


Import Qzab0 Qz1d6e.

Import SourceSemantics Parameters.
Import Qz1d1d Qz1d6f Qz1d70 Qz1d6d Qz16af Qz170e Qz170b Qz19d2 Qz1d1c Qz6a4 Qz4a Qz159 Qz4f Qze50.

Import Qz1715 Qz1010 Qz1e2f Qz1d1b.

Import Qz1e30 Qz3b8b Qz330f Qz3b86 Qzde Qz4e8.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section loop.
Context (start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s (fun _ _=>False).

Local Abbreviation Inv:=(authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch).
Definition cache_loop_live u:=Inv u /\Data u.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Lemma loop_live_same s t:mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
cache_loop_live s ->cache_loop_live t.
Proof.
intros M E D B (A & C);split.
- exact(authorization_same_data head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch owned ordered s t M E D B A).
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns s t rec owned M (f_equal snd E) D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Import Qz2d0a Qz2d0d Qz1d8f Qz32a Qz18b6.





End loop.

End ClearArea.
End Qz3bd3.

Module Qz3bd4.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz3bd1 Qz165b.
Import Qz3bd2.
Import Qz35d0.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz3bd3 Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3b8d Qz140e Qz182f Qz16af Qz170b.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_warm_mark (s t:S) key value ret Kx:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->
runtime_tables_owning s bs tx msg fence first Kx ->owned_query 20 Kx key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\tx_rows_ready s tx ->live t /\tx_rows_ready t tx.
Proof.
intros M Fr Sub Pl Bo Link Head Keys (Fit & Cover) T K V Run (((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).

assert(Slot:gas_cell s msg 152=Word tab).
{ unfold gas_cell;rewrite Wt by(right;left;right;left;reflexivity);exact Link. }
assert(Free:gas_cell s tab 72=Word(n2w 0)).
{ unfold gas_cell;rewrite Wt by(right;left;right;right;reflexivity);exact Head. }
assert(Step:forall R:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first R ->
Lay t /\Scan t owns /\runtime_tables_owning t bs tx msg fence first R /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a) /\
gas_cell t tab 72=Word(n2w 0)).
{ intros R RT.
pose proof(join_reservations s bs tx msg fence first owns _ (proj1 Sc)
(join_reservations s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,query_words key 20 x ->exists b len,(Kx b len \/R b len) /\contained_word b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct(fresh_warm_layout_scan s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ tab key value ret M L Ix Full Sub Slot Free Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|exact(conj High Warm)]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(loop_mark_rows s t bs tx msg fence first owns None (Build_record_table 152 20 24 4) tab key value ret (proj1 Sc) ltac:(now left) I Slot M T K V Run Rows0 _).
intros j J;unfold gas_cell;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ exact(eq_trans Warm(eq_sym Free)).
+ apply Mw;lia.
+ apply Mw;lia.
- refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None (Build_record_table 152 20 24 4) tab key value ret M Fr Sub ltac:(now left) I Slot T K V Run _ Data).
intros R _ ((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.

End ClearArea.
End Qz3bd4.

Module Qz3bd5.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz3bd1 Qz165b.
Import Qz3bd2.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz3bd3 Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3b8d Qz140e Qz182f Qz16af Qz170b.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_read_mark (s t:S) (block:bool) row dst key value ret Kx:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
List.In row(mark_schedule(Some block)) ->
(if block then True else List.In(record_offset row)[8;24;40;56]) ->
gas_cell s (mark_holder(Some block) bs tx msg)(record_offset row)=Word dst ->
runtime_tables_owning s bs tx msg fence first Kx ->owned_query (record_key_size row) Kx key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\tx_rows_ready s tx ->live t /\tx_rows_ready t tx.
Proof.
intros M Fr Sub Pl Bo Link Member Off Slot Keys (Fit & Cover) T K V Run (((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).
assert(Step:forall R:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first R ->
Lay t /\Scan t owns /\runtime_tables_owning t bs tx msg fence first R /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a) /\
(forall h r,heap_ptr_at s h ->reusable_instance_ready s h r ->gas_cell s msg 152=Word(table_address r) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a)).
{ intros R RT.
pose proof(join_reservations s bs tx msg fence first owns _ (proj1 Sc)
(join_reservations s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,query_words key(record_key_size row)x ->exists b len,(Kx b len \/R b len) /\contained_word b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct block.
- destruct(block_leaf_layout_scan_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]].
- destruct(tx_leaf_layout_scan_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Off Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(loop_mark_rows s t bs tx msg fence first owns (Some block) row dst key value ret (proj1 Sc) Member Off Slot M T K V Run Rows0 _).
intros j J;unfold gas_cell;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_ & Sl) & _);change(gas_cell s msg 152=Word(table_address r))in Sl.
assert(E:tab=table_address r).
{ unfold gas_cell in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:instance_segments r(table_address r)88)by(left;auto).
pose proof(ready_segments_below s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ apply Mw;lia.
+ apply Mw;lia.
- eapply(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t (Some block) row dst key value ret M Fr Sub Member);[|exact Slot|exact T|exact K|exact V|exact Run| |exact Data].
+ destruct block;[exact I|];split;[|intros ->;change(List.In 16 [8;24;40;56])in Off];simpl in Off;lia.
+ intros R _ ((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.

End ClearArea.
End Qz3bd5.

Module Qz3bd6.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz3bd1 Qz165b.
Import Qz3bd2.
Import Qz3bd4.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz3bd3 Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3b8d Qz140e Qz182f Qz16af Qz170b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.

Import Qz1e12 Qz874 Qz873 Qz1d2f Qz17c Qz3bd5.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).

Theorem loop_mark_site (x z:S) field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->gas_cell head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached Qz1e.entry_call start(dispatch_set_call field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Qz81.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->live call /\tx_rows_ready call tx ->
(match field with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning call bs tx msg fence first Kx /\owned_query 20 Kx key
end) ->live z /\tx_rows_ready z tx.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Hint.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(account_setter_entry x field body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & Fields & Actual).
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z true account_index_table dst key (n2w 1) v Kx Mx Rec Sub Pl Bo Link ltac:(apply in_or_app;right;now left) I Slot R Q Dst Key Val Eval Seed).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false (Build_record_table 8 20 24 32) dst key (n2w 1) v Kx Mx Rec Sub Pl Bo Link ltac:(now left) ltac:(now left) Slot R Q Dst Key Val Eval Seed).
- set(key:=block_key_address bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false (Build_record_table 40 52 56 8) dst key (n2w 1) v owns Mx Rec Sub Pl Bo Link
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(right;right;left;reflexivity) Slot RT _ Dst Key Val Eval Seed).
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call ev 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;left;reflexivity);exact TabChild. }
change(gas_cell call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
exact(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z key (n2w 1) v Kx Mx Rec Sub Pl Bo Link FreeChild R Q Dst Key Val Eval Seed).
Qed.
End Storage.

End ClearArea.
End Qz3bd6.

Module Qz3bd7.
Import Qz3bd6 Qz35b5 Qz34f2 Qz35ad Qz182f Qz3bc2 Qz3312.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz3bd1 Qz165b.
Import Qz3bd2.
Import Qz3bd4.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz3bd3 Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3b8d Qz140e Qz182f Qz16af Qz170b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.

Import Qz1e12 Qz874 Qz873 Qz1d2f Qz17c Qz3bd5.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).

Theorem journal_loop_mark_site (x z:S) field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->gas_cell head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached Qz1e.entry_call start(dispatch_set_call field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Qz81.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->(live call /\tx_rows_ready call tx) ->fee_links tx log call ->untouched_storage call tx fence ->
(match field with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning call bs tx msg fence first Kx /\owned_query 20 Kx key
end) ->(live z /\tx_rows_ready z tx) /\fee_links tx log z /\untouched_storage z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(account_setter_entry x field body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & Fields & Actual).
assert(Apply:forall side row Kx,
List.In row(mark_schedule side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell call (mark_holder side bs tx msg)(record_offset row)=Word dst ->
runtime_tables_owning call bs tx msg fence first Kx ->
(match side with Some block => (block=true ->row=account_index_table) /\owned_query (record_key_size row) Kx actual|None=>True end) ->
has_word call(strlit "t")dst ->has_word call(strlit "key")actual ->has_word call(strlit "value")(n2w 1) ->
fee_links tx log z /\untouched_storage z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual (n2w 1) v
(join_reservations call bs tx msg fence first owns Kx RT Extra) Member Diff Slot Mx D K V Eval
_ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only & Size & Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b & len & O & C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply (Some true) account_index_table Kx ltac:(apply in_or_app;right;now left) I Slot R
(conj(fun _=>eq_refl)Q) Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply (Some false) (Build_record_table 8 20 24 32) Kx ltac:(now left) ltac:(now left) Slot R
ltac:(split;[discriminate|exact Q]) Dst Key Val).
- set(key:=block_key_address bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(Apply (Some false) (Build_record_table 40 52 56 8) owns
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(right;right;left;reflexivity) Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call ev 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;left;reflexivity);exact TabChild. }
change(gas_cell call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
refine(Apply None (Build_record_table 152 20 24 4) Kx ltac:(now left) I _ R I Dst Key Val).
change(gas_cell call msg 152=Word tab);unfold gas_cell.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.

End ClearArea.
End Qz3bd7.

Module Qz3bd8.
Import Qz34f2 Qz35ad Qz35af Qz3bce Qzd52 Qz1ba Qz8f2.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz1218 Qzf31 Qz479 Qz616 Qz56.
Import Qz3bd2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz473 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz81 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qz4f Qz159 Qzc09 Qzc0c Qz4a Qz1 Qz17a Qz2ac Qz23 Qz5 Qz3 Qzab4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzaa2 Qz1d35 Qz4f5 Qz55 Qz54 Qz1c6c Qz31e Qz8b8 Qz2b5 Qz17c ProtectedGlobal Qz1d45 Qz709 Qz31b Qz123e Qz16f7 Qz173.
Import Qz8d7 Qz477 Qz873 Qz1d2f.

Import Qz1d47 Qz1d46 Qz3b8b Qz2d13 Qz330f Qz3b86 Qz1e Qzde Qzd4 Qz4a Qze50 Qz150a Qze3.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz3bd3 Qz1d1d Qz1e30 Qz1d1b Qz1d4c Qz1e2f.
Definition loop_readers:=map strlit ["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example read_checked:forallb(phrase_tree_check account_atom account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.

Definition loop_rollback (bs tx log fence:word 64)(u:S):=
w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n log /\w2n log+journal_bytes<=w2n tx /\
fee_links tx log u /\untouched_storage u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.

Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_read_sites (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->Qz81.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Local Definition reader_plan (b:prog 64):=invariant_check (fun q=>account_atom q ||pure_statement q) (phrase_tree_check account_atom account_leaf 8) b.
Lemma getter_plan: reader_plan(function_body guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_read_body input ctxt s0 k (call z:S) body r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped call ->reader_plan body=true ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz1e.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial (Witness & Calls).
set(Live:=fun s=>P s /\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm ((Init0 & Rows0) & Trk);split.
2:{ intros First;destruct(Trk First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t (proj1(proj1(proj1(proj2 Init0)))) Region E Dm Bm Fee St). }
split;[|exact(loop_rows_same s t tx Rows0 (f_equal fst E)(f_equal snd E) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }

assert(Atom:forall q u o v,account_atom q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->launch_flow o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply account_witness_site_exact in A;subst a;destruct(Witness u o t At Run Out Time (proj1 Prior))as(Post & TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+ destruct(dispatch_set_site_exact a A)as[tab ->].
destruct(dispatch_set_exit tab u t o (proj1(path_mapped _ _ _ _ (M:mapped call) At)) Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
refine(Same fin (set_locals(locals u)fin) (mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl _).
destruct(Calls (dispatch_set_call tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl))) ltac:(discriminate) At (conj eq_refl eq_refl) En SetRun I Time
(proj1(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior)))as(Post & Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior) I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->calls_here q g xs ->
Qz81.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t (or_introl Good) Other At H En Run Out Time (proj1 Prior))as(Post & Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root (entry_reached body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior & Track0).
destruct Prior as(((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0).
destruct(quiet_call_finishes_as_return u t (strlit "acct_empty") xs p loc sh o (proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(empty_account_floor (w2n h)sub t _ Mu (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run I)as(top & Top & Grow).
destruct(empty_account_alignment sub t _ Mu (ex_intro _ h(conj Ptr Al)) Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(full_globals_sound name _ (preserves_key_sound name 5) (function_body guestFn_acct_empty) (Check name K) sub t _ (proj1 Mu) Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns (proj1 Gr) Region Ptr Top
(proj1 Grow) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Before _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_count sub t _ (proj1 Mu) Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\index_message_separation t msg).
{ exact(registered_scan_handler_field sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold heap_ptr_at in H0;rewrite Ptr in H0;injection H0 as <-.
exact(tx_rows_ready_low sub t tx h top Rows0 Ptr Top (proj1 Grow) Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B (fun c Fit=>Keep c ltac:(lia))).
* exact(authorization_tables_frame sub t written second h top Pair Ptr Top Align Grow Dom B (fun c _ Fit=>Keep c ltac:(lia)) ltac:(lia)).
* pose proof(authorization_tables_floor sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(empty_account_high input ctxt s0 k sub t a v D Reach High Run).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_ws sub t _ (proj1 Mu) Run).
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub t bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(empty_account_high input ctxt s0 k sub t (ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:preserves_phrase body call Live body).
{ refine(mapped_invariant_check body call Live (fun q=>account_atom q ||pure_statement q) (phrase_tree_check account_atom account_leaf 8) body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(reached_return_time _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia) Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & B & _).
exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound a Good s t o (proj1 Ms)Run) Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(entry_reached body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(reached_return_time _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(checked_phrase_tree body call Live lower account_atom account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry (path_mapped body call _ _ M V) eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I)) Eval);destruct r;exact Flow || contradiction.
Qed.

Theorem loop_read_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->List.In f loop_readers ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
calls_here site f args ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz1e.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial (Witness & Calls).

refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial (conj Witness Calls)).
rewrite(Qz1218.entry_body _ _ _ _ _ _ (proj1 M) Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.

End ClearArea.
End Qz3bd8.

Module Qz3bd9.
Import Qz107e.
Import Qz3bd2 Qz2d37 Qz2d34 Qz2d39.
Import Qz3bd1 Qz165b.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz3bd3 Qz3b8b Qz3b84 Qz3b80 Qz3b8a Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.

Theorem reserved_sponge_frame (start head entry t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp top:
mapped entry ->heap_ptr_at entry hp ->heap_ptr_at t top ->aligned 3 top ->
w2n hp<=w2n top ->w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals entry)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws") ->
memaddrs t=memaddrs entry ->be t=be entry ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a) ->
(forall a,w2n heap_limit<=w2n a ->memory t a=memory entry a) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
live entry ->live t /\(tx_rows_ready entry tx ->tx_rows_ready t tx).
Proof.

intros Me H Ht At Sp1 Sp2 Names World Dm Bm Low High Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live Old.
pose proof Old as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
pose proof Tb as(hq & a0 & b0 & Hq & Al & Cap & Grp).
pose proof(warm_heap_unique entry hq hp Hq H)as ->.
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split.
2:{ intros R;exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre R H Ht Sp1 ltac:(lia) Dm Bm (fun a Bound Hi=>Band a ltac:(lia) Hi)). }
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|lia]. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.

End ClearArea.
End Qz3bd9.

Module Qz3bda.
Import Qz3bd8 Qz35b9 Qz35af Qz35d5 Qz8f2 Qzdef Qz3bce Qz1ba Qz35d9 Qz8c5.
Import Qz1.
Import Qz107e.
Import Qz3bd2 Qz2d37 Qz2d34 Qz2d39.
Import Qz3bd1 Qz165b.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz3bd3 Qz3b8b Qz3b84 Qz3b80 Qz3b8a Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.


Import Qz3bd9 Qz1e8d Qz1e85 Qz25b8 Qz673 Qz662 Qz889 Qz17c Qz318 Qz19d2 Qz1e8e Qz1e Qz54.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")outside_state_init root=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reserved_code_hash (start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start root s ->
heap_ptr_at s hp ->has_word s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->owns(block_key_address bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in
live owns s ->exists en fin,reached root s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")clen /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
live larger en /\owned_query 32 larger hp /\(tx_rows_ready s tx ->tx_rows_ready en tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_ & (Sc & _) & (hq & a0 & b0 & Hq & Al & Cap & _) & _) & _).
pose proof(warm_heap_unique _ hq hp Hq H)as ->.
destruct(receipt_hash_count s t hp clen _ _ _ ret Ms H Cap Clen (reached_set_code_workspace start s M Base Root) Run)
as(en & fin & Visit & Hh & Hc & Loc & Top & Span & AllNames & Dm & Bm & Keep & Eu & Back).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In] in I|-*;tauto).
pose proof(aligned_heap_next hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Ms) hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)
Names World Dm Bm (fun a Lo Hi=>Keep a Lo(or_introl Hi))
ltac:(intros a Up;apply Keep;[change(w2n sponge_frontier)with 2701132496;change(w2n heap_limit)with 2952790016 in Up;lia|right;lia])
Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid & Rows).
assert(Group:runtime_tables_owning en bs tx msg fence first larger).
{ refine(runtime_tables_with_block s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate (proj1 Span)(proj2 Span)
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns (block_key_address bs) (w2n pl)
ltac:(lia) A B KeyOwn Pre (proj1 Sc) H Top ltac:(lia) (Names _ (or_introl eq_refl))
(Names _ (or_intror(or_introl eq_refl))) Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt heap_limit);change(dimword 64)with 18446744073709551616 in *;lia).
split;[exact Fit|].
intros x(j & Jj & ->);exists hp,32;split;[right;auto|unfold contained_word].
rewrite(query_cell_address hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.

End ClearArea.
End Qz3bda.

Module Qz3bdb.
Import Qz3bd8 Qz35b9 Qz35af Qz35d5 Qz8f2 Qzdef Qz3bce Qz1ba Qz35d9 Qz8c5.
Import Qz1.
Import Qz107e.
Import Qz3bd2 Qz2d37 Qz2d34 Qz2d39.
Import Qz3bd1 Qz165b.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz3bd3 Qz3b8b Qz3b84 Qz3b80 Qz3b8a Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.


Import Qz3bd9 Qz1e8d Qz1e85 Qz25b8 Qz673 Qz662 Qz889 Qz17c Qz318 Qz19d2 Qz1e8e Qz1e Qz54.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Import Qz3bda Qz35dc Qz1659 Qzddd.
Theorem reserved_set_code (start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start root s ->
heap_ptr_at s hp ->has_word s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->owns(block_key_address bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in

has_word s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->
let Q:=fun x=>live larger x /\tx_rows_ready x tx in
(forall en x y v dst desc,reached root s set_code_updates en ->reached set_code_updates en(function_body guestFn_jset)x ->
owned_query 32 larger hp ->has_word x(strlit "t")dst ->has_word x(strlit "key")hp ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word dst ->Q x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
(forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->tx_rows_ready s tx ->(live owns t /\tx_rows_ready t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia) Sp Pl Bo Bt Mt Tw Old)
as(en & fin & Visit & Hh & Hc & Loc & Eu & Back & Jen & Words & Rows & TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback bs tx log fence).
set(Q:=fun y=>Q0 y /\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->state_frame y=state_frame x ->Q x ->Q y).
{ intros x y My E ((Jx & Rx) & TrackX).
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y (proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Fee St). }
split;[|change(tx_rows_ready(state_frame y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex
(or_introl Own) Ord Fr x y Mx (f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gts & _);exact Gts. }
assert(CodeEn:has_word en(strlit "code")ptr).
{ unfold has_word in *;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key K;unfold has_word in *;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y /\(Track x ->Track y)) ->Q y)
by(intros x y (_ & Tx) (Ly & Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(receipt_code_updates en Q tx ptr clen hp Men Same _ _
(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx (proj1 Qx) E))
(fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(reached_trans _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx) E))fin ret Ts Hh CodeEn Hc Eu (conj (conj Jen(Rows Rd))TrackEn)).
- intros x((((_ & _ & (h0 & a0 & b0 & H0 & Al0 & Cap0 & _) & _) & _) & _) & _);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx & Rx) & J0).
assert(Names:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm)
(proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World (table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a _=>table_older_words _ _ _ _ Fm a) High Fr (or_introl Pre) BsA ArrF BsW ltac:(lia) Sp Pl Bo Bt Mt Tw Jx)as(Jy & Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger
(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm))
(table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm)
(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a Bound _=>table_older_words _ _ _ _ Fm a Bound) L
(Nm _ (or_intror(or_intror(or_introl eq_refl)))) Fee St). }
destruct(Same fin t(mapped_preserved _ _ _ _ Run Ms)Back End)as((Lt & Rt) & Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(runtime_table_restriction t bs tx msg fence first larger owns (fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.

End ClearArea.
End Qz3bdb.

Module Qz3bdc.
Import Qz2d34 Qz2d5f Qz1e65 Qz35cd Qz2e2f Qz1e63.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz3b8b Qz3b88 Qz3b8a Qz16af Qz170b Qzde.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables (ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\index_message_separation u msg).


Theorem loop_journal_data (s t:S) hp top cnt:
mapped s ->heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
globals t=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord cnt) ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp top log ->
frame_record ev ->owns log journal_bytes ->creation_journal_bounds bs tx log bo arr floor ->
P s ->Scan t ->P t /\(tx_rows_ready s tx ->tx_rows_ready t tx).
Proof.
intros M Ptr Al Span Gl Dom Byte Write Fr Owned (BL & LB & BA & AT & AF)
((Sc & _) & Cache & (Storage & cap & Hcap & Account) & Link & (src & From & Src) & dst & To & Dst) St.
pose proof(proj1 Sc)as Tables.
pose proof Tables as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Fp & _).
pose proof(eq_trans(eq_sym H0)Ptr)as Eq0;injection Eq0 as ->.
pose proof(eq_trans(eq_sym Hcap)Ptr)as Ec;injection Ec as ->.
assert(After:heap_ptr_at t top)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Old:journal_older_frame s t hp log)by(intros a Ha;exact(Write a(or_introl Ha))).
split.
2:{ intros R;refine(tx_rows_ready_hole_below s t bs tx msg fence first owns log journal_bytes hp top Tables Owned ltac:(lia) ltac:(lia) R Ptr After (proj1 Span) Dom Byte _).
intros a Ha Hole;apply Old;lia. }
split;[exact St|split].
2:{ destruct(journal_keeps_creation_rows s t bs tx msg fence first owns hp log hp Tables Ptr Owned ltac:(lia) (N.le_refl _) Storage Account Ts Dom Byte Old)as(Empty & Ready).
split;[exact(conj Empty(ex_intro _ top(conj After(raise_account_row t tx hp top Ready(proj1 Span)))))|].
split.
- unfold gas_cell;rewrite Write;[exact Link| |];destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;
change(w2n hp<=w2n top<=scratchStart)in Span;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell s msg j).
{ intros j Hj;unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));split;[exists src|exists dst];auto. }
destruct Cache as((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
pose proof Live0 as(h & H & A & Max & Base & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Size & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a /\exists b len,R b len /\contained_word b len a /\
~(w2n log<=w2n a<w2n log+journal_bytes)).

pose proof(eq_trans(eq_sym H)Ptr)as Eh;injection Eh as ->.
assert(New:runtime_tables_owning t bs tx msg fence first R).
{ refine(reserved_tables_across_journal s t bs tx msg fence first hp top R log Full Ptr After Al Span BL ltac:(lia)(or_introl Owned) _ Ts Dom Byte Old).
rewrite Gl,!FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall a,watch a ->memory t a=memory s a).
{ intros a (_ & b & len & O & (Low & High) & Away);apply Old;[|exact Away].
destruct Full as(h1 & _ & _ & _ & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H1)Ptr)as Eq1;injection Eq1 as ->.
destruct(Bounds b len O);lia. }
pose proof(proj1 Span)as Grow;pose proof(proj2 Span)as Limit.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists (n2w 88),(w2n bs+80-88).
split;[right;left;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
assert(Cache:live_cache t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(cache_regions_frame s t hp top w item Ready Grow
ltac:(rewrite Gl,!FLOOKUP_UPDATE;reflexivity) Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low & _);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(instance_segment_after_header s hp item (proj2(proj2(proj2(proj2 Ready)))) b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold contained_word in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(proj1 Gap b len Seg);lia. }
split.
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).
Qed.
End Transfer.

End ClearArea.
End Qz3bdc.

Module Qz3bdd.
Import Qz3bdc Qz3b8d Qz2d34 Qz2d67 Qz1659.
Import Qz170e Qz1d1b.
Import Qz35e0 Qz1e6f Qz1e73.
Import Qz1321.
Import Qz35df Qz2d6a Qz2d69 Qz2d3e Qz1783 Qz2d24 Qzdcd.
Import Qz1d1d.
Import Qz2d66 Qz17c9.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz3bd1 Qz165b.
Import Qz3bd2.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz3bd3 Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3b8d Qz140e Qz182f Qz16af Qz170b.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).

Local Abbreviation row48:=(Build_record_table 48 32 32 8).
Local Abbreviation Qst:=(fun x=>live x /\tx_rows_ready x tx).
Lemma code_48_set (s t:S) dst key val ret:
mapped s ->(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
owned_query 32 owns key ->gas_cell s tx 48=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Qst s ->Qst t.
Proof.
intros M Sub Fr PB BT Link Q Slot T K V Run ((Ls & Data) & Rs).
pose proof Ls as(LayS & (Sc & Ix) & _).
assert(Tin:List.In row48 tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
assert(Off:~List.In(record_offset row48)[8;24;40;56])by(vm_compute;intuition discriminate).
pose proof(strong_target_of_rows s tx row48 dst Rs (or_intror eq_refl) Slot)as Strong.
pose proof(loop_account_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex s t row48 dst key val ret M Fr Sub PB BT Link Tin Off ltac:(cbn;lia) Strong Slot Q T K V Run Ls)as(Lt & NextRows).
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->runtime_tables_owning s bs tx msg fence first R ->
runtime_tables_owning t bs tx msg fence first R).
{ intros R Inc RT.
pose proof(join_reservations s bs tx msg fence first owns R (proj1 Sc) RT)as Full.
assert(QR:owned_query 32 R key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & O & Fit);exists b,len;exact(conj(Inc _ _ O)Fit)]. }
destruct(tx_leaf_layout_scan_strong_s s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns R row48 dst key val ret
M LayS Ix Full Sub Tin Off ltac:(cbn;lia) Strong Slot (proj1 Q) (proj2 QR) T K V Run)as(_ & _ & New & _).
exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror O) New). }
split;[split;[exact Lt|]|exact(NextRows (or_intror eq_refl) Rs)].
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t (Some false) row48 dst key val ret M Fr Sub Tin _ Slot T K V Run _ Data).
- split;discriminate.
- intros R Inc ((RT & _) & _);destruct Lt as(_ & ((_ & Cat) & Sep) & _).
exact(conj(conj(Post R Inc RT)Cat)Sep).
Qed.

Theorem loop_code_publish (root:prog 64)(entry s t:S) dst key val rv:
mapped entry ->reached root entry jset s ->
(forall b len,base b len ->owns b len) ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written+88<=w2n second ->gas_cell head msg 152=Word tab ->
creation_journal_names s log ->
owned_query 32 owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
gas_cell s tx 48=Word dst ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Qst s ->Qst t.
Proof.
intros M At Base Fr Geo PB MT TW Ord Link (J & Cap) Q Tab K0 Value Slot Run ((Init & Data) & Rows).
pose proof Geo as(Before & JB & BA & AT & FloorLo).
pose proof Init as(_ & (R & _) & _).
pose proof(proj1 R)as(h & os & fs & ws0 & H & _ & Max & BL & TL & MF & Ff & Fh & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer_frame root entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Field:gas_cell en tx 48=Word dst).
{ unfold gas_cell;rewrite Write;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,heap_ptr_at s q ->w2n q<=w2n top /\w2n top<=w2n heap_limit /\journal_write_frame s en q top log).
{ intros q Hq;rewrite(warm_heap_unique_rd _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(loop_journal_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply message_prefix_region) ltac:(lia) Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
destruct(loop_journal_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s en h top _ Ms H Al Span Names Dom Byte Write Fr Jown Geo Data (proj1(proj2 Mid)))as(MidData & Rnext).
destruct(code_48_set en fin dst key val v Me Base Fr PB ltac:(lia) Link Q Field T K V Exec (conj(conj Mid MidData)(Rnext Rows)))as(Last & Rd).
split;[|change(tx_rows_ready(state_frame t)tx);rewrite End;exact Rd].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second _ ev addresses Ex ltac:(apply Base;left;right;auto) Ord Fr fin t(mapped_preserved _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End) Last).
Qed.
End Storage.

End ClearArea.
End Qz3bdd.

Module Qz3bde.
Import Qz6a5.
Import Qz3bd8 Qz35b9 Qz35af Qz35d5 Qz8f2 Qzdef Qz3bce Qz1ba Qz35d9 Qz8c5.
Import Qz1d8e Qz1010 Qz473 Qzd62 Qz140e.
Import Qz3bdb Qz3bdd Qz1bd2 Qzab0 Qz2d2b Qz2d25 Qz1715 Qz123e Qz8b8 Qz1e6f Qzd65 Qz8b7 Qz1659 Qz81.
Import Qz1.
Import Qz107e.
Import Qz3bd2 Qz2d37 Qz2d34 Qz2d39.
Import Qz3bd1 Qz165b.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz3bd3 Qz3b8b Qz3b84 Qz3b80 Qz3b8a Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.


Import Qz3bd9 Qz1e8d Qz1e85 Qz25b8 Qz673 Qz662 Qz889 Qz17c Qz318 Qz19d2 Qz1e8e Qz1e Qz54.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Import Qz3bda Qz35dc Qz1659 Qzddd.

Theorem authorization_code_site (start head call hs u t:S) (lower:N) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body call ->
reached deleg_body call valid_authority_body hs ->has_word hs(strlit "authority")key ->owned_query 20 owns key ->
lreach valid_authority_body hs q u ->calls_here q(strlit "set_code")xs ->Qz81.entry_call u(strlit "set_code")xs b ls rt ->
let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->finish_or_error o ->lower<=clock t ->
frame_record child ->(forall a len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet endp a len ->owns a len) ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->gas_cell head msg 152=Word tab ->
(forall x,reached deleg_body call(function_body guestFn_jset)x ->creation_journal_names x log) ->
let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
(forall (R:word 64->N->Prop) p x y v,(forall a len,owns a len ->R a len) ->
(p=function_body guestFn_get_account \/p=function_body guestFn_modify_state_commit) ->
reached deleg_body call p x ->has_word x(strlit "addr")key ->owned_query 20 R key ->
evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
live R x ->tx_rows_ready x tx ->(live R y /\tx_rows_ready y tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->tx_rows_ready s tx ->(live owns t /\tx_rows_ready t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(reached_trans _ _ _ _ _ _ Hs(lreach_reached _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(delegation_set_code_entry call u q xs b ls rt (proj1 Mc) Ru Here Enter)as(-> & ptr & clen & Hcode & Hlen & _).
pose proof(valid_body_mutation_addr hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(quiet_call_finishes_as_return u t (strlit "set_code") xs _ ls rt o (proj1 Mu) ltac:(vm_compute;reflexivity) Enter Run Fin)as[ret ->].
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_ & _ & (hp & a0 & b0 & H & _) & _) & _).
pose proof Geo as(BL & LB & BA & AT & AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret
M Base (reached_trans _ _ _ _ _ _ Root At) H Hlen Run Fr ltac:(apply Sub;left;apply message_prefix_region) ltac:(apply Sub;left;left;apply active_key_region)
ltac:(lia) AF BsW Ord Sp Pl ltac:(lia) ltac:(lia) Mt Tw Hcode ltac:(apply Sub;left;right;auto) _ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first (fun a len=>owns a len \/(a=hp /\len=32))
row dst hp desc v (path_mapped _ _ _ _ (Mu:mapped s) (reached_trans _ _ _ _ _ _ Visit Rj))
_ _ _ (Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))
BL L _ _ Slot _ Q T K V (proj1(proj1(proj1(proj2(proj1 OldX))))) EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex
set_code_updates en x y dst hp desc v (path_mapped _ _ _ _ (Mu:mapped s) Visit) Rj _ Fr Geo Pl Mt Tw Ord Link
(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj))) Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh (X & RX) EvalX.
pose proof(reached_return_time _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step (fun a len=>owns a len \/(a=hp /\len=32)) p x y v (fun _ _ O=>or_introl O) Kind
(reached_trans _ _ _ _ _ _ At Hit)(Inh key Addr) _ EvalX ltac:(lia) X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a & len & O & Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.

End ClearArea.
End Qz3bde.

Module Qz3bdf.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz3b8b Qz3b88 Qz3b8a Qz16af Qz170b Qzde.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables (ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\index_message_separation u msg).

Theorem loop_commit_data input ctxt s0 k lower (s t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start commit s ->lower<=clock t ->
creation_journal_names s log ->
mapped s ->has_word s(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
P s ->Scan t ->P t.
Proof.
intros D Init U Pair Root Time Names M Addr Q Sub Room Fr Bounds Run
((Sc & Ix) & Cache & Rows & Link & (src & From & Src) & dst & To & Dst) End.
assert(Reg:registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
destruct(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower commit s t key ret D Init U Pair Root Time (or_introl(conj eq_refl Names))
M Addr Q Owned Room Bounds Rows Run(conj Reg Cache))as(Next & _ & CT).
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _).
pose proof(w2n_lt h)as HL.
destruct Bounds as(BL & LB & BA & AT & AF).
destruct Names as(J & Cap).
set(watch:=fun a:word 64=>a=(ev+n2w 112)%w \/a=(msg+n2w 16)%w \/a=(msg+n2w 32)%w).
assert(Cover:forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len /\contained_word b len a).
{ intros a [->|Cases].
- left;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|].
unfold contained_word;destruct Cases as[->| ->];rewrite frame_slot_offset by lia;lia. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a Hit;destruct(Cover a Hit)as[H|_].
- change(2952790016<=w2n a)in H;change(w2n h<=2952790016)in Max;lia.
- destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n h<=2952790016)in Max.
destruct Hit as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(registered_regular_commit_cells s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Addr Q Sub Room Cover Away BL ltac:(lia) ltac:(lia) ltac:(lia) J Cap Reg Rows Run)as(_ & _ & Keep).
split;[exact End|split;[exact CT|]].
split;[exact Next|split;[unfold gas_cell;rewrite Keep by(now left);exact Link|]].
split;[exists src|exists dst];split;try assumption;unfold gas_cell;rewrite Keep by(right;auto);assumption.
Qed.
End Transfer.

End ClearArea.
End Qz3bdf.

Module Qz3be0.
Import Qz3bd8 Qz35d9 Qz3bce Qz1e67 Qz1e66 Qz8c5.
Import Qz2d34.
Import Qz35e3 Qz3bdf Qz1e6b Qz1d1b Qz170e Qz1e5e Qz1e68 Qz1e69 Qzd6a.
Import Qz35e0 Qz1e6f Qz1e73.
Import Qz1321.
Import Qz35df Qz2d6a Qz2d69 Qz2d3e Qz1783 Qz2d24 Qzdcd.
Import Qz1d1d.
Import Qz1843.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz3bd1 Qz165b.
Import Qz3bd2.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz3bd3 Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3b8d Qz140e Qz182f Qz16af Qz170b.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_commit input ctxt s0 k lower (en t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start commit en ->lower<=clock t ->
creation_journal_names en log ->
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->
w2n msg+176<=w2n packet ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->gas_cell head msg 152=Word tab ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
live en ->live t /\(tx_rows_ready en tx ->tx_rows_ready t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run (Layout & Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence /\L x /\(tx_rows_ready en tx ->tx_rows_ready x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St & hp & H & A) & Ls & Ready & TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0 & B0 & L0 & Fee & St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z (proj1(proj1(proj1(proj2 Ls)))) Owned Eq Dom Byte Fee St0). }
2:{ exact(commit_layout_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq & Hq & Rq).
exists hq;split;[unfold heap_ptr_at;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0 & Sl & Ry).
exists r0;split;[unfold gas_cell;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(carried_storage_before s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(observed_commit_return en t IH ret Map Run _ Same _ (fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite<-Eq;exact My).
exact(Same x y Mx (f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C & Lu & ReadyU & Ju0).
destruct Kind as[->| ->].
2:{ pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm & _ & Bm & _);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) (proj1 Map) Visit)as Bind.
assert(Ju:creation_journal_names u log).
{ destruct Names as(J & Cap);split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(loop_jset_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv & KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A & B & L0 & Fee & St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands en u tx (proj1 Map) Visit Ts)as(dst & arg & val & _ & Slot & Tab & Arg & Value).
pose proof(modify_state_commit_journal_key en u key (proj1 Map) Key Visit)as K0.
change(has_word u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns modified_account_spec dst key val value
Mu _ _ _ Ju (proj1 Bounds) L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL & LB & BA & AT & AF).
refine(proj1(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base _ BL ltac:(lia) ltac:(lia) ltac:(lia)(proj1 Ju)(proj2 Ju) C Eval)).
destruct Lu as(_ & (Sc & _) & _).
destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }

pose proof(proj2(Final(mapped_preserved _ _ _ _ Run Map)))as(Lt & Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret
D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data (proj1(proj2 Lt))).
Qed.
End Storage.

End ClearArea.
End Qz3be0.

Module Qz3be1.
Import Qz3bd8 Qz35af Qz3bce Qz1ba.
Import Qz35cb Qz2d34 Qz2d35 Qz1eda.
Import Qzddd Qz35e6.
Import Qz3bd2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz473 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz81 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qz4f Qz159 Qzc09 Qzc0c Qz4a Qz1 Qz17a Qz2ac Qz23 Qz5 Qz3 Qzab4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzaa2 Qz1d35 Qz4f5 Qz55 Qz54 Qz1c6c Qz31e Qz8b8 Qz2b5 Qz17c ProtectedGlobal Qz1d45 Qz709 Qz31b Qz123e Qz16f7 Qz173.
Import Qz8d7 Qz477 Qz873 Qz1d2f.

Import Qz1d47 Qz1d46 Qz3b8b Qz2d13 Qz330f Qz3b86 Qz1e Qzde Qzd4 Qz4a Qze50 Qz150a Qze3.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3bd3 Qz1d1d Qz1e30 Qz1d1b Qz1d4c Qz1e2f.
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).


Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_nonce (s t:S) ret:
mapped s ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
frame_record ev ->owns fence(w2n first-w2n fence) ->
evaluate(function_body guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->
P s ->
(forall f, f=guestFn_get_account \/f=guestFn_modify_state_commit ->
forall en last v,reached(function_body guestFn_increment_nonce)s(function_body f)en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->P en ->
evaluate(function_body f,en)=(Some(panSem.Return v),last) ->P last /\(Track en ->Track last)) ->P t /\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm (Init0 & Rows0);split;[|exact(loop_rows_same ss tt tx Rows0 (f_equal fst E)(f_equal snd E) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }

set(R:=fun u:S=>mapped u ->P u /\(Track s ->Track u)).
assert(Lift:forall u v,state_frame v=state_frame u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu & Ju);split.
2:{ intros First;destruct(Ju First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v (proj1(proj1(proj1(proj2(proj1 Pu))))) Region
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(receipt_increment_nonce_high s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(mapped_preserved _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _ (or_introl eq_refl) en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_ & _ & (h & a0 & b0 & H & Al & Cap & _) & _) & _) & _).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0) & J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns (proj1 Gr) Region
Ptr Top (proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)
Dom B (fun a Bound _=>Keep a Bound) L0 (Nm _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\index_message_separation y msg).
{ exact(registered_scan_handler_field sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm0 & Mf & End & _).
pose proof(warm_heap_unique sub h0 h H0 Ptr)as Eq0;subst h0.
exact(tx_rows_ready_low sub y tx h top Rows0 Ptr Top (proj1 Grow) Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B (fun c Fit=>Keep c ltac:(lia))).
* exact(authorization_tables_frame sub y written second h top Pair Ptr Top Align Grow Dom B (fun c _ Fit=>Keep c ltac:(lia)) ltac:(lia)).
* pose proof(authorization_tables_floor sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+ split.
* refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub y bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo & Up & _);change(w2n ev+280<=2965299200)in Up.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _ (or_intror eq_refl) en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.

End ClearArea.
End Qz3be1.

Module Qz3be2.
Import Qz35e8 Qz3bd8 Qz2b5 Qz1ba Qzd52 Qz17c.
Import Qz35cb Qz2d34 Qz2d35 Qz1eda.
Import Qz1.
Import Qz35c9.
Import Qzd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.


Import Qzab0 Qz1d6e.

Import SourceSemantics Parameters.
Import Qz1d1d Qz1d6f Qz1d70 Qz1d6d Qz16af Qz170e Qz170b Qz19d2 Qz1d1c Qz6a4 Qz4a Qz159 Qz4f Qze50.

Import Qz1715 Qz1010 Qz1e2f Qz1d1b.

Import Qz1e30 Qz3b8b Qz330f Qz3b86 Qzde Qz4e8.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3bd2 Qz1d8e Qz2d25 Qz2d0a Qz1d8f Qz101e.

Import Qz3bd0 Qz33c4 Qz2d33 Qzf79 Qz8d6 Qz17c Qz1ef9 Qz1218 Qzf0d Qz16af Qzc0c Qz1659.
Theorem cache_authorization_setter (start head u t:S) ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns
q args body rt o initial key0 (watch:word 64->Prop) child addresses:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start authorizations_loop head ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->written<>second ->
lreach authorizations_loop head q u ->calls_here q(strlit "htab_set")args ->
Qz81.entry_call u(strlit "htab_set")args body ls rt ->
let entry:=set_locals ls(dec_clock u) in
evaluate(body,entry)=(o,t) ->finish_or_error o ->
heap_ptr_at head initial ->w2n initial<=w2n heap_limit ->
has_word u(strlit "authority")key0 ->w2n fence<=w2n written ->
(forall c,watch c ->w2n c+8<=w2n written \/w2n heap_limit<=w2n c) ->
frame_record child ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses (fun b len=>b=key0 /\len=24) in
live entry /\tx_rows_ready entry tx ->cache_below entry written ->
(live t /\tx_rows_ready t tx) /\cache_below t written /\
(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Fields) & Rows0) Below.
pose proof(auth_setter_keeps_rows head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(authorization_setter_read_frame_x head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt & (Sct & Ixt) & Tbt & Kept & Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(lreach_reached _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qz1218.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=function_body guestFn_htab_set)in Id;subst body.
destruct(setter_completed_return _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(setter_layout_globals _ t hp ret Me H Al Cap E)as(Gk & (stop & Ht & At & Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm & _ & Bm & _).
pose proof(authorization_tables_floor entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_ & _ & _ & _ & _ & _ & _ & Bs & Tx & _).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)
ltac:(lia) ltac:(lia) (fun a K=>Kept a(or_introl K)) Read Below (proj1 Sc) Cold Cache)as(Bt & Ct & Pt).
split.
2:{ split;[exact Bt|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns (proj1 Sc) H Ht (proj1 Span)
BG TG Dm Bm ltac:(intros;apply Kept;left;lia) Read L _ Fee St).
exact(full_globals_sound journal_key _ (preserves_key_sound journal_key 10)(function_body guestFn_htab_set)
ltac:(vm_compute;reflexivity) entry t _ (proj1 Me) E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(transfer_fields_lookup entry t bs tx msg fence first addresses hp stop child owns (proj1 Sc) H Ht (proj1 Span)
Dm Bm TG ltac:(intros;apply Kept;left;lia) Read _ Fields).
unfold gas_cell;apply Kept;right.
destruct Fr as(Lo & Hi & _);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

End ClearArea.
End Qz3be2.

Module Qz3be3.
Import Qz35cb Qz2d34 Qz2d39.
Import Qz3bd1 Qz165b.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz3bd3 Qz3b8b Qz3b84 Qz3b80 Qz3b8a Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.
Theorem cache_recovery_step input ctxt s0 k(head x t:S) site (child:word 64)args b ls rt o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz81.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->finish_or_error o ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in
live entry /\tx_rows_ready entry tx ->live t /\tx_rows_ready t tx.
Proof.
intros D start G Here Enter entry Run Fin Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(finish_resumes o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(authorization_layout_band_frame entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia) Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|exact DigA|lia]. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia| |exact Hi].
intros d Hd;pose proof(warm_heap_unique _ digits d Hp Hd)as ->;lia. }
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.

End ClearArea.
End Qz3be3.

Module Qz3be4.
Import Qz35cb Qz2d34 Qz2d39.
Import Qz3bd2 Qz2d37.
Import Qz3bd1 Qz165b.
Import Qz3be3 Qz25b7 Qz1d74 Qz1bdf Qz1be0 Qz673 Qzf0d.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz3bd3 Qz3b8b Qz3b84 Qz3b80 Qz3b8a Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.
Theorem cache_authority_seed input ctxt s0 k(head x t:S) site (child:word 64)args b ls rt rv
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz81.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),t) ->rv<>ValWord(n2w 0) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in
live entry /\tx_rows_ready entry tx ->exists key,heap_ptr_at entry key /\rv=ValWord key /\reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child owns (fun p len=>p=key /\len=24) t /\
tx_rows_ready t tx /\runtime_tables_owning t bs tx msg fence first(with_authority owns key) /\
owned_query 20 (with_authority owns key) key.
Proof.
intros D start G Here Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Seed.
pose proof(cache_recovery_step input ctxt s0 k head x t site child args b ls rt _ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run I Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw Seed)as (Final & RowsT).
destruct Seed as[Seed Rows0].
pose proof Seed as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & oldb & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt _ hp D G Here Enter Run I H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp (Some(panSem.Return rv))(proj1 Me)BaseE H SrcHp Al Cap Run (finish_resumes (Some(panSem.Return rv)) I))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t _ (proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }

destruct(successful_authority_at_entry_heap entry t hp rv Me H Al Cap Run Nz)as(Erv & Hz & B1 & B2).
pose proof(warm_heap_unique _ top(heap_next hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(successful_authority_region start entry t rv M(declaration_base _ _ _ D)Re Run Nz)as(gate & key2 & _ & Ek & _ & _ & _ & _ & _ & Words).
rewrite Erv in Ek;injection Ek as <-.
assert(Ex:authorization_regions_at written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp).
{ apply(authorization_layout_with_query written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp Lay).
intros h row Ph Ready _ b0 len Seg.
rewrite(warm_heap_unique entry h hp Ph H)in Ready.
destruct(instance_span entry hp row b0 len Ready Seg)as(_ & Le);unfold segment_apart;right;exact Le. }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Ex Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & _).
exists hp;split;[exact H|split;[exact Erv|split;[exact(conj(conj Lt(proj2(proj1 Final)))(proj2 Final))|split;[exact RowsT|split]]]].
- exact(runtime_tables_with_key entry t bs tx msg fence first hp _ owns RT Pre H Hz At B1 B2
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi)).
- split;[pose proof(w2n_lt top);lia|].
intros a A;exists hp,24;split;[right;auto|exact(Words a A)].
Qed.

End ClearArea.
End Qz3be4.

Module Qz3be5.
Import Qz3bd8 Qz35ce Qz35b5 Qz3bce Qzdef Qz8f2 Qz8c5 Qz6a5.
Import Qz35cb Qz2d34 Qz2d39.
Import Qz3bd1 Qz165b.
Import Qz3bd2 Qz1659.
Import Qzd62 Qz1 Qz31e.
Import Qz3be3 Qz25b7 Qz1d74 Qz1bdf Qz1be0 Qz673 Qzf0d.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz3bd3 Qz3b8b Qz3b84 Qz3b80 Qz3b8a Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.

Import Qz1d8f Qz3be4 Qz15c5 Qz1edf Qz1c6 Qz19a9 Qz123d Qz3bd4 Qzd65 Qz8b7 Qz1d2f Qz874 Qz873.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start capture_authority x ->
Qz81.entry_call x(strlit "recover_authority")[auth_arg]b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in

(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
w2n written+88<=w2n second ->gas_cell head msg 152=Word tab ->gas_cell head tab 72=Word(n2w 0) ->
gas_cell head child 168=Word tab ->
let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
Qz81.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->
let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->finish_or_error o ->
live x /\tx_rows_ready x tx ->exists key,rv=ValWord key /\
reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first (with_authority owns key) written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child owns (fun p len=>p=key /\len=24) t /\tx_rows_ready t tx /\owned_query 20 (with_authority owns key) key /\
(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin (Old & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:calls_here capture_authority(strlit "recover_authority")[auth_arg])by(destruct selection_ast as(_ & _ & ->& _);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->memory_globals y=memory_globals s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z capture_authority child [auth_arg] b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab
D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw (conj (Same x entry Mx eq_refl eq_refl eq_refl Old) Rows0))
as(key & Ptr & Erv & Recovered & RowsZ & RT & Q).
set(watch:=(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a)).
set(Ex:=fun (p:word 64)(len:N)=>p=key /\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call (mapped_preserved _ _ _ _ Run Mx) eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(mapped_preserved _ _ _ _ Run Mx).
destruct(checked_scalar_call_argument u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc) En warm_address_lookup eq_refl eq_refl)
as(arg & -> & A & K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as <-.
destruct(warm_finish_returns call t o(proj1 Mc)Eval Fin)as(ret & ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>returning_sequence _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid & SetRun & EndRun).
destruct(dispatch_set_exit warm_addresses call mid None (proj1 Mc) SetRun I)as(pb & ll & rr & v & fin & Callee & Body & ->).
destruct(account_setter_entry call warm_addresses pb ll rr (proj1 Mc) Callee)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
change(has_word call(strlit "addr")actual)in Actual;fold call in K;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call child 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1 Seed)))) by(right;left;left;reflexivity);exact TabHead. }
change(gas_cell call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:runtime_tables_owning sub bs tx msg fence first(with_authority owns key)).
{ pose proof RT as(hz & _ & _ & _ & Hz & Az & Lz & _).
destruct(runtime_group_snapshot z bs tx msg fence first hz _ RT Hz)as(os & fs & wm & _ & _ & _ & _ & Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=with_authority owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R
(Transport call sub Mc eq_refl eq_refl eq_refl Seed) Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex
sub fin key (n2w 1) v R Mc Fr (fun b0 len H=>Inc b0 len(Sub b0 len H)) Pl Bt Link Free Full Q Dst Key Val Body (conj Init RowsZ))as (Final & RowsF).
pose proof(mapped_preserved _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm & _ & Bm & _).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex
(Inc _ _ Own) Order Fr fin t Mf (read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl (set_locals(locals call)fin) t _ (proj1 Mf)EndRun) Dm Bm Final). }
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl (set_locals(locals call)fin) t _ (proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(loop_rows_same fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback bs tx log fence entry).
{ destruct Track as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry (proj1(proj1(proj1(proj2 Old)))) Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z capture_authority [auth_arg] b ls rt (Some(panSem.Return rv)) bs pl tx log msg fence first written second owns
D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region) Dig Sp Pl Group
(proj1(proj2(proj2(proj1 LiveE)))) InitJ)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT (Inc _ _ Own) eq_refl eq_refl eq_refl Fee St)as(Fs & Ss).
assert(MsgSlot:gas_cell sub msg 152=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1 Init)))) by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None (Build_record_table 152 20 24 4) tab key (n2w 1) v
Full ltac:(now left) I MsgSlot Mc Dst Key Val Body
ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own) I
ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)
ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)
Fs Ss)as(Ff & Sf).
exact(same_journal bs msg tx log fence first R L fin t (proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own) Read Dm Bm Ff Sf).
Qed.

End ClearArea.
End Qz3be5.

Module Qz3be6.
Import Qz35b9 Qz35af Qz34f2 Qz35ad Qzd52 Qz1ba Qzcee.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz2d37.
Import Qz3bd1 Qz165b.
Import Qz3bd2.
Import Qz1e2c Qz1e20.
Import Qz2b5 Qz450 Qz23 Qz1ee4.
Import Qz3b4 Qz55 Qz6b4 Qz60f.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Qz5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2e0c Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1e6e Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qzd5d Qz1e60 Qz1e64 Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz1d35 Qz1c6c Qz60c Qz479.
Import Qz1e63 Qz1e68 Qz1e5e Qzc08 Qzc06.
Local Opaque evaluate guest_table guestAst.

Import Qz2e0e Qz1e68 Qz1e73 Qz2e0f.

Import Qz3b8b Qz3b8a Qz3b84 Qz1c54 Qz17ef Qzdf7 Qz621 Qz1d48 Qzd08 Qz8af Qz36d Qzde Qz4f Qz2e2f Qz1e63 Qz1631.
Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.

Import Qz3bd3 Qz187b Qz1d34 Qz1d6e Qz1d1d Qz1e2f Qz3bd8.
Local Example tail_names_checked:
List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_witness input ctxt s0 k lower (head after depth entry t:S) (child:word 64) r
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->opened_child_layout after child ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
reached depth_prepare depth after_block_read entry ->
evaluate(after_block_read,entry)=(r,t) ->launch_flow r ->lower<=clock t ->
owns(n2w 88)(w2n bs+80-88) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
live entry /\tx_rows_ready entry tx ->(live t /\tx_rows_ready t tx) /\
(owns (block_key_address bs) 64 ->w2n bs+80<=w2n(block_key_address bs) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fee_links tx log entry ->untouched_storage entry tx fence ->
fee_links tx log t /\untouched_storage t tx fence).
Proof.
intros D start U Pa Origin Root (Fr & _ & rec0 & Cur & Ahead) At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(witness_flow_return entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & NibEarly).
assert(Order:input_nibble_order start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry w D Origin
(reached_trans _ _ _ _ _ _ At Rel) Order)as(nib & Bound & Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry pl D Origin
(reached_trans _ _ _ _ _ _ At Rel) Npl)as(nib1 & Name1 & GapPl).
rewrite Bound in Name1;injection Name1 as <-.
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & a & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(account_witness_registered_owned input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns
Pre D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Ht & Atop & Sp2 & _).
destruct(returning_marked_heap_floor after_block_read entry t (w2n hp) v Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Ht;rewrite Ht in Hn;injection Hn as <-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(full_globals_sound key _(preserves_key_sound key 14)after_block_read Check entry t _ Code Run). }
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (after_block_read,entry) Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(witness_word_kept entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qz17c.entry_ok journal_key ws_member)(functions guestAst)=true /\
keeps_key journal_key ws_member after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns (block_key_address bs) (w2n pl)
ltac:(lia) BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm (fun a Lw Hi _=>Band a Lw Hi) LogTx
(run_keeps_key _ _ (proj1 Check)(after_block_read,entry) Code (proj2 Check) _ _ Run) Fee St);
apply Names;cbn;tauto. }
destruct(reached_depth_record_order _ depth (proj1 M) To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(depth_witness_order depth entry _ (path_code _ _ (proj1 M) _ _ To)Order0 Rel)as(fp & sp & Fp & Spp & Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(reached_witness_high_cell input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia) H Cap Spp ltac:(lia) U Pa Cut Bound ltac:(lia) Run). }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht Atop(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) ltac:(lia) BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia) Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry a D Origin
(reached_trans _ _ _ _ _ _ At Rel) NibA)as(na & Na & GapA).
rewrite Bound in Na;injection Na as <-;apply Keep;lia. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(SameJ:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.

End ClearArea.
End Qz3be6.

Module Qz3be7.
Import Qz34f2 Qz35ad Qz35af Qz3bce Qzd52 Qz1ba Qz8f2.
Import Qz35b9.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz2d52.
Import Qz3bd1 Qz165b.
Import Qz3bd2.
Import Qz17c.
Import Qz31e.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3b85 Qz3218 Qz3b80 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz8c5 Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3b8b Qz3b8a Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qzde Qz4f.
Import Qz1e15 Qz3b8c Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3b92 Qz3bd3 Qz3bd8 Qz2d17 Qz1d1d Qz1e2f Qz1eda Qz1783 Qz1d4c Qz1e20 Qz1d1b Qzab0 Qz1e2c.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex u /\tx_rows_ready u tx).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Theorem authorization_key_write (s t:S):
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(block_key_address bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around (((Lay & (Sc & Ix) & Tb & Wt) & Seed) & Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.

pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(block_key_address bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
assert(Hi:w2n(block_key_address bs)+64<=w2n tx)by lia.
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k _;rewrite Gl;reflexivity).
destruct(authorization_layout_hole_frame_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(block_key_address bs)
Lay Ix Me H Ht Al(conj(N.le_refl _)Cap)
(fun old fresh warm _ _ _ G a C=>lookup_cells_avoid_hole s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt & Ixt).
split;[|exact(tx_rows_ready_hole_below s t bs tx msg fence first owns (block_key_address bs) 64 hp hp RT OwnKb Hi ltac:(lia) Rows0 H Ht (N.le_refl _) Dm Bm (fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(authorization_tables_frame s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(authorization_tables_floor s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a;right;destruct Fr as(Low & High & _);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_set_sites lower (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall tab xs u p loc sh o t,reached body call (dispatch_set_call tab) u ->
calls_here (dispatch_set_call tab) (strlit "htab_set") xs ->
Qz81.entry_call u (strlit "htab_set") xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Theorem loop_key_sites lower (origin:S) body call:
mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(block_key_address bs)) ->
reached deleg_body origin body call ->mapped call ->
frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(block_key_address bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
loop_set_sites lower body call ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab (Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & dst & ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (proj1 M0) (eq_refl:keeps_key sk_key after_init_name deleg_body=true)
(reached_trans _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args p ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range en z (block_key_address bs) v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:heap_ptr_at z h)by(unfold heap_ptr_at;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns (block_key_address bs) 0 (N.le_0_l _) BsKey KeyLog
_ _ (proj1(proj1(proj1(proj2(proj1 Seed))))) Ptr Top (N.le_refl _) ltac:(now rewrite G) ltac:(now rewrite G)
Dom B _ Before ltac:(now rewrite G) Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply message_prefix_region.
- intros;apply W;lia.
Qed.
End Storage.

End ClearArea.
End Qz3be7.

Module Qz3be8.
Import Qz35b9 Qz35af Qz34f2 Qz35ad Qzd52 Qz1ba Qzcee.
Import Qz35cb Qz2d34 Qz2d35 Qz1eda.
Import Qz35f1.
Import Qz3bd1 Qz165b.
Import Qz3bd2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz473 Qz1d2b Qz1e0b Qz618 Qzdc0 Qzaaf Qz61a Qz31e Qz150a Qz3e4 Qz17a Qz1dc7 Qz1e0a Qze48 Qz4e8 Qz3d2 Qz450 Qz170f Qz170e Qz16af Qz170b Qze45 Qze97 Qz15bc Qz15bf Qz15c3 Qzf0d Qz1dc0 Qz1dc2 Qz1d2a Qzd65 Qzd62 Qz8b7 Qz1620 Qz140e Qz670 Qz8af Qz899 Qze11 Qzddd Qz159 Qzd4 Qz4a Qz4f Qze04 Qze47 Qz36e Qze01 Qze03 Qzd78 Qz8b1 Qz321 Qze0 Qz36d Qze3 Qz54 Qz55 Qz8b8 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz1da Qz3b4 Qz1 Qz23 Qz5d5 Qze50 Qz1c7 Qz1dc1 ProtectedGlobal Qz17c Qz2b5.
Import Qz1d30 Qz1d31 Qz1e10 Qzdc6.
Import Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1e0f Qz1e13 Qz873 Qz1d2f Qz1e14 Qz1631 Qz44f Qz10d5 Qz8d7 Qz1e15 Qz8f2 Qz1d47 Qz8b1 Qz1e16 Qze28 Qz1e17 Qz1d34 Qzd0e Qz173 Qz621 Qzaa2 Qz870 Qzaa4 Qzaa5.
Import Qz1e18 Qz1e20 Qz1e2b Qz1d48 Qz1e21 Qz1e23 Qz1e1e Qze39 Qzab4 Qz479 Qz1e1b Qz1e1a Qz1e19 Qz1e1d Qz1e24 Qzaa3 Qz1d32 Qzd62.
Import Qzde Qz1d6e Qz1d1c Qz1d4f Qz1d4c Qzab0 Qz6a4 Qz19d2 Qze01 Qz477 Qz149.

Import Qz1e2c Qz1e30 Qz1d1d Qz1d6f.

Import Qzcf7 Qz17b Qz17c.

Import Qz3bd3 Qz3b8b Qz3b86 Qz330f Qz2025 Qz4f5 Qz86.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qz86.global_env F (arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd (arithmetic_reader_sound 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check (arithmetic_reader 12) b=true).
{ unfold fee_entry in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "charge_state_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.



Lemma cache_loop_fee (x head t:S) f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses (Ex:word 64->N->Prop):
let call:=set_locals ls(dec_clock x)in
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a) frame addresses Ex in
mapped x ->active_child x frame ->frame_record frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->fee_entry f=true ->Qz81.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->live call /\tx_rows_ready call tx ->(live t /\tx_rows_ready t tx) /\
(w2n log+journal_bytes<=w2n tx ->fee_links tx log call ->untouched_storage call tx fence ->
fee_links tx log t /\untouched_storage t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run ((Inv & Gr & (Cold & Cache) & Fields) & Rows0).
destruct Inv as(Lay & Scan & Tabs & Watch).
assert(Old:forall a,wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->memory call a=memory head a).
{ intros a [L|R];apply Watch;[left;now left|now right]. }
pose proof(authorization_fee_invocation_rd x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab
M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run (conj Lay(conj Scan(conj Tabs Old))))as After.

pose proof Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r (proj1 M) Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _ & Tx & Fm & Mf & End & _).
pose proof(dispatch_fee_names x t _ _ _ _ _ _ (proj1 M) Fee Enter Run)as G.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i [64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(run_memory_cell body call a (proj1 M)(separated_fee_writes x _ _ _ _ _ frame a (proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qz17b.checked_callee _ _ _ _ _ _ (proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns (proj1(proj1 Gr)) Own Ptr Top
(N.le_refl _) _ _ D B (fun a Fit _=>Low a Fit) LogTx _ Fee0 St);now rewrite Globals. }
split;[|exact(tx_rows_ready_low call t tx hp hp Rows0 Ptr Top (N.le_refl _) D B ltac:(lia) Low)].
split.
{ destruct After as(A0 & S0 & T0 & K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA & _)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0 & _ & _ & _ & H0 & _ & _ & B0 & B1 & B2 & B3 & B4 & _).
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top A (conj(N.le_refl _)Cap) ltac:(lia) ltac:(lia) ltac:(lia) _ _ D B _ Cold Cache).
+ now rewrite Globals.
+ intros;now rewrite Globals.
+ intros;now apply Low.
- refine(transfer_fields_message_write call t bs tx msg fence first addresses hp hp 48 frame owns (proj1(proj1 Gr)) Own
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) D B _ _ _ Fields).
+ now rewrite Globals.
+ intros;now apply Low.
+ apply Word;exact(message_outside_fee_words frame Fr).
Qed.

End ClearArea.
End Qz3be8.

Module Qz3be9.
Import Qz3bcb Qz3bcc Qz1e2c Qz1d6e Qz1d1c Qz1d4f Qz1d4c Qzab0 Qz6a4 Qz19d2 Qz477 Qz149 Qz54.
Import Qz1631 Qz44f.
Import Qz35be Qz1620 Qzf0d Qz31b Qz5d5 Qz1d2a Qz1e17.
Import Qz1e1b Qzaa3.
Import Qz1e20 Qze11 Qz1e18 Qz3b95 Qze50.
Import Qz1d30 Qz1e24.
Import Qz3b8e Qz1e09.
Import Qz1e15 Qz3b90 Qz873 Qz673.
Import Qz3b91 Qz1d2f.
Import Qz3b92 Qzd65 Qz8b7 Qz8f2.
Import Qz3b8c.
Import Qz3b93 Qze44 Qz8af Qzd0e Qz450 Qz1dc1 Qz4a.
Import Qz150a.
Import Qz3b8f Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3b8b Qz170e Qz16af Qz170b Qz618 Qz81 Qz479 Qz4e8 Qze01.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz3b8a.
Import Qz3b85.
Import Qz3b89 Qz1e6f.

Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3b87 Qz3b82 Qz3b80 Qz3218.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3304 Qz3329 Qz473 Qz3dc Qz3b94 Qz670 Qzde.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition cache_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached Qz1e.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last /\forall a,authorization_header_address frame msg tab a ->memory last a=memory head a.

Theorem dispatch_from_cache_loop (after:S) frame:
mapped start ->reached Qz1e.entry_call start process_child_tail after ->
frame_record frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->message_warm_handle after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
cache_authorization_loop after frame ->
initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient (tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack Pl Bo Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active Live.
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) To)as Md.
pose proof(eq_trans(delegation_entry_memory depth x site args (proj1 Md)Visit Here) Eq)as Copy.
assert(Same:memory_globals call=memory_globals after)by exact Copy.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof(entry_reached depth_prepare depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ Md Visit)) Fn Look)as Shape;subst body.
assert(Rd:eval call authorization_msg=Some(ValWord msg)).
{ apply(frame_slot_read call frame 112 msg Active (scalar_frame_access call frame 112 Mc Rec ltac:(lia) eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:ordinary_recipient_cells call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold gas_cell in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=preparation_outcome raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[finish_or_error]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(authorization_loop_cut call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet)msg fence first owns
Mc (proj1 Live) Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Nonempty:~exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)).
{ unfold gas_cell in Non;rewrite(f_equal fst Eq:memory depth=memory after)in Non;exact Non. }
destruct(Loop call tab written second upper head last te ben auths count r Global Same (ex_intro _ depth(conj To(conj Eq Inside))) Active Target Slot Nonempty H Base Order St New DataHead Fg Site Run Good ltac:(lia) Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(Final & Words).
split.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns last y Rec Region
(mapped_preserved _ head _ _ Run (path_mapped _ _ _ _ Mc Site)) (f_equal (@globals _ _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End) _ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal (@memory _ _) End:memory y=memory last)).
- intros other _ Ot _ _ a Hit.
pose proof(proj1 Ot)as T;rewrite Handle in T;injection T as <-.
destruct Fg as(_ & _ & _ & _ & Before).
destruct(proj1(proj1(proj1 Live)))as(hp & os & fs & wm & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds _ _ Pack)as Bound.
rewrite(f_equal (@memory _ _) End:memory y=memory last),(Words a Hit).
apply Before;exact(authorization_words_outside frame msg tab written pl bo a Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (or_intror Hit)).
Qed.
End Tail.

End ClearArea.
End Qz3be9.

Module Qz3bea.
Import Qz3bd8 Qz35af Qz3bce Qz1ba.
Import Qz35cb Qz2d34 Qz2d35 Qz1eda.
Import Qz35c9.
Import Qzd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.


Import Qzab0 Qz1d6e.

Import SourceSemantics Parameters.
Import Qz1d1d Qz1d6f Qz1d70 Qz1d6d Qz16af Qz170e Qz170b Qz19d2 Qz1d1c Qz6a4 Qz4a Qz159 Qz4f Qze50.

Import Qz1715 Qz1010 Qz1e2f Qz1d1b.

Import Qz1e30 Qz3b8b Qz330f Qz3b86 Qzde Qz4e8.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3bd2 Qz1d8e Qz2d25 Qz2d0a Qz1d8f Qz101e Qz1659.
Local Example accepted_calls:
allcalls(strlit "recover_authority")valid_authority_body=[] /\
allcalls(strlit "validate_authorization_checks")valid_authority_body=[].
Proof. vm_compute;split;reflexivity. Qed.

Section Accepted.
Context (start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a.

Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem accepted_body_run (m last:S) r:
mapped start ->reached Qz1e.entry_call start authorizations_loop head ->
lreach authorizations_loop head valid_authority_body m ->
evaluate(valid_authority_body,m)=(r,last) ->launch_flow r ->lower<=clock last ->
(forall q f xs u b ls rt o t,writer_nowarm f=true ->
f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->
lreach valid_authority_body m q u ->
calls_here q f xs ->Qz81.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->live call ->live t /\(Track call ->Track t)) ->
live m ->live last /\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x /\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B ((Ls & Rs) & J0);split.
2:{ intros First;destruct(J0 First)as(A & C & L & Fee & St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t (proj1(proj1(proj1(proj2 Ls)))) owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(loop_rows_same s t tx Rs (f_equal fst Eq)(f_equal snd Eq) D B)). }
assert(Step:forall q f xs u b ls rt o t,writer_nowarm f=true ->
lreach valid_authority_body m q u ->
calls_here q f xs ->Qz81.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut (Old & J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post & J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,alloc_code_mark q=true ->lreach valid_authority_body m q s ->evaluate(q,s)=(o,t) ->
launch_flow o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut ((((Layout & Tables & Pair & Words) & _ & (Cold & Cache) & Fields) & Rows0) & J0);pose proof(lreach_reached _ _ _ _ Lex)as Visit.
pose proof(publisher_identified start s q (proj1 M)(reached_trans _ _ _ _ _ _ Global (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(registered_publisher_prefix s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)
as(hp & mid & fin & H & Site & Dst & Pub & End & Live & Top & Size & Cells & Names).
pose proof(lreach_reached _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(authorization_tables_floor s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout (proj2 Tables) Ms H Top (aligned_heap_next _ _) ltac:(lia) _ D (reached_byte_order _ _ _ _ PubReached) _).
+ intros k [<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+ intros c Fit;apply Cells;now left.
- apply(authorization_tables_frame s mid written second hp _ Pair H Top (aligned_heap_next _ _) ltac:(lia) D (reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite <- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns
(proj1(proj1 Tables)) owned H Top ltac:(lia) (Names (strlit "bs") ltac:(discriminate)) (Names (strlit "ts") ltac:(discriminate))
D (reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a (or_introl Bound)) L0
(Names journal_key ltac:(discriminate)) Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Lim & _).
pose proof(warm_heap_unique s h0 hp H0 H)as Eq0;subst h0.
refine(tx_rows_ready_low s mid tx hp _ Rows0 H Top ltac:(lia) D (reached_byte_order _ _ _ _ PubReached) ltac:(lia) _).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48
H Top (aligned_heap_next _ _) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (Names (strlit "ws") ltac:(discriminate)) _
D (reached_byte_order _ _ _ _ PubReached) _ Cold Cache).
+ intros k [->| ->];apply Names;discriminate.
+ intros a Low _;apply Cells;now left.
- refine(transfer_fields_message_write s mid bs tx msg fence first addresses hp _ 48 ev owns (proj1(proj1 Tables)) owned
H Top ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D (reached_byte_order _ _ _ _ PubReached)
(Names (strlit "ts") ltac:(discriminate)) _ _ Fields).
+ intros a Low _;apply Cells;now left.
+ unfold gas_cell;apply Cells;right.
destruct rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz & Cap);change(w2n(heap_next hp(n2w 24))<=scratchStart)in Cap.
rewrite frame_slot_offset by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach valid_authority_body m publish_code mid)by(exact(join_lexical_paths _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(mapped_lexical_check publish_code mid Joint (fun _=>false) outside_capture Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(join_lexical_paths _ _ _ _ _ _ At V)as Caller.
pose proof(lreach_reached _ _ _ _ Caller)as VC.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(reached_return_time _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(outside_capture_cases f Write)as(W & Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia)
(Same x (set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC) eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t (mapped_preserved _ _ _ _ Pub Mm) (f_equal (@memory_globals _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End)Fin). }
exact(run_valid_body_writers m last r Joint lower Mbody E Flow Time Same Buffer Step (conj Init(fun J=>J))).
Qed.
End Accepted.

End ClearArea.
End Qz3bea.

Module Qz3beb.
Import Qzd52.
Import Qz3bcd Qz35ce Qz3bce Qz3bc2.
Import Qzdef.
Import Qz3bd7 Qz3312.
Import Qz35c4 Qz35cb Qz3bde Qz2d34.
Import Qz3be0 Qz1e6f.
Import Qz123e.
Import Qz3be1 Qz2d2b Qz2d1c.
Import Qz3bd1 Qz165b.
Import Qz3bd0 Qz3be2 Qz450.
Import Qz35eb Qz2d2f.
Import Qz3bd2 Qz35ea Qz1218 Qz1659.
Import Qz2d0a Qz1d8f Qz3be5.
Import Qz3bd6 Qz17c Qz6ad.
Import Qz3be6 Qz1d2f.
Import Qz3bd8 Qz3be7 Qz6ac Qz1e15 Qzd65 Qz8b7.
Import Qzd2a.
Import Qz3be3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz473 Qz1d2b Qz1e0b Qz618 Qzdc0 Qzaaf Qz61a Qz31e Qz150a Qz3e4 Qz17a Qz1dc7 Qz1e0a Qze48 Qz4e8 Qz3d2 Qz450 Qz170f Qz170e Qz16af Qz170b Qze45 Qze97 Qz15bc Qz15bf Qz15c3 Qzf0d Qz1dc0 Qz1dc2 Qz1d2a Qzd65 Qzd62 Qz8b7 Qz1620 Qz140e Qz670 Qz8af Qz899 Qze11 Qzddd Qz159 Qzd4 Qz4a Qz4f Qze04 Qze47 Qz36e Qze01 Qze03 Qzd78 Qz8b1 Qz321 Qze0 Qz36d Qze3 Qz54 Qz55 Qz8b8 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz1da Qz3b4 Qz1 Qz23 Qz5d5 Qze50 Qz1c7 Qz1dc1 ProtectedGlobal Qz17c Qz2b5.
Import Qz1d30 Qz1d31 Qz1e10 Qzdc6.
Import Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1e0f Qz1e13 Qz1e14 Qz10d5 Qz8d7 Qz1d47 Qz8b1 Qz1e16 Qze28 Qz1d34 Qz870 Qzaa4 Qzaa5.
Import Qz1e2b Qz1d48 Qz1e21 Qz1e23 Qz1e1e Qze39 Qzab4 Qz1e1a Qz1e19 Qz1e1d Qz1d32 Qzd62.
Import Qzde.

Import Qz1e30 Qz1d1d Qz1d6f.
Import Qzcf7.
Import Qz1e57 Qz1d76 Qz1d77 Qzc08 Qz670 Qz1be0 Qz1e2d Qz1010 Qz1e2f Qz1e2e Qz1785 Qz171c.
Import Qz3be8 Qz3bd3 Qz3be9.
Import Qz3bcb Qz3bcc Qz1e2c Qz1d6e Qz1d1c Qz1d4f Qz1d4c Qzab0 Qz6a4 Qz19d2 Qz477 Qz149 Qz54.
Import Qz1631 Qz44f.
Import Qz35be Qz1620 Qzf0d Qz31b Qz5d5 Qz1d2a Qz1e17.
Import Qz1e1b Qzaa3.
Import Qz1e20 Qze11 Qz1e18 Qz3b95 Qze50.
Import Qz1d30 Qz1e24.
Import Qz3b8e Qz1e09.
Import Qz1e15 Qz3b90 Qz873 Qz673.
Import Qz3b91 Qz1d2f.
Import Qz3b92 Qzd65 Qz8b7 Qz8f2.
Import Qz3b8c.
Import Qz3b93 Qze44 Qz8af Qzd0e Qz450 Qz1dc1 Qz4a.
Import Qz150a.
Import Qz3b8f Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3b8b Qz170e Qz16af Qz170b Qz618 Qz81 Qz479 Qz4e8 Qze01.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz3b8a.
Import Qz3b85.
Import Qz3b89 Qz1e6f.

Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3b87 Qz3b82 Qz3b80 Qz3218.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3304 Qz3329 Qz473 Qz3dc Qz3b94 Qz670 Qzde.
Import Qz35f4 Qz15c5 Qz1d74 Qz673 Qz123d Qz2d0c Qz1d95 Qz16af.
Import Qz35f5 Qz35f7 Qz3bea Qz1d8e Qz2d2a Qz101e Qz1010 Qz1d1d Qz1d6e Qz1715.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition joint_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached Qz1e.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last /\(loop_rollback bs tx log fence head ->loop_rollback bs tx log fence last) /\forall a,authorization_header_address frame msg tab a ->memory last a=memory head a.

Theorem dispatch_loop_from_writers input ctxt s0 k (after:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->
owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->
w2n(block_key_address bs)+52<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
mapped start ->reached Qz1e.entry_call start process_child_tail after ->
opened_child_layout after frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\
index_message_separation after msg) ->
process_cache_exit start after bs arr tx msg fence first packet ->
creation_journal_bounds bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p x,reached process_child_tail after p x ->creation_journal_names x log) ->
tx_rows_ready after tx ->
joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same (depth & ToDepth & EqDepth & ToCall) Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite (proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite (Qze50.reached_byte_order _ _ _ _ Global),(Qze50.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(registered_scan_same_data after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter
(f_equal fst Same)(f_equal snd Same) Dom Byte Own Scan)as(CallScan & CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr & Low & High & _);unfold sourceBase in Low;lia).
destruct(authorization_catalog_at_loop_head call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns
Mcall CallScan CallIndex BsFloor H Fg (proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory & _ & Lookup & IndexCover).
pose proof(authorization_layout_initial written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base
(authorization_tables_initial head written second upper Base Order St New)(proj1 New) Directory Lookup IndexCover)as InitialLayout.

pose proof(proj1(proj1 Scan))as(hp & os & fs & ws0 & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as <-.
destruct FreeHead as(w & (Field & Head) & BeforeTab & MsgB & TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as <-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n heap_limit<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA & _)];[|left;lia].
exact(authorization_words_outside frame msg tab hp pl bo a Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet process_child_tail after D Origin (reached_root _ _))as(bs0 & Bs0 & Key0).
rewrite Bs in Bs0;injection Bs0 as <-;exact Key0. }
assert(Link:gas_cell head msg 152=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept by(left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:gas_cell head tab 72=Word(n2w 0)).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept by(left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:gas_cell head frame 168=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo & Hi & _);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x /\tx_rows_ready x tx).
set(Extra:=fun (key p:word 64)(len:N)=>p=key /\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) x /\tx_rows_ready x tx).
set(P:=fun x=>P0 x /\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x /\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm ((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first (with_authority owns key) L0 x y
(proj1(proj1(proj1(proj2 Old)))) (or_introl Own) Eq Dm Bm Fee Store0). }
split;[|exact(loop_rows_same x y tx Ry (f_equal fst Eq)(f_equal snd Eq) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) (or_introl Own) Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',
lreach authorizations_loop head capture_authority sc ->
Qz81.entry_call sc(strlit "recover_authority")[auth_arg]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals sc)z) in
(exists q,lreach capture_authority sc q u) ->Qz81.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->finish_or_error o' ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in
P sc ->exists key,rv=ValWord key /\
Ext key t' /\owned_query 20(with_authority owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u (q & Path) En Run Fin live (Old & J0).
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ Lex))as Rc.
pose proof(reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Path))as Ru.
assert(Cur:active_child u frame).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite <-E in WarmStep.
destruct(WarmStep (reached_trans _ _ _ _ _ _ Global Rc) Enr Er Nz Rec Prefix ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)
Sub Order Link Free TabHead Cur En Run Fin Old)as(k0 & V0 & Live0 & RowsK & Query0 & J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }

pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm ((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y
(proj1(proj1(proj1(proj2 Old)))) Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(loop_rows_same x y tx Ry (f_equal fst Eq)(f_equal snd Eq) Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(loop_head_tx_rows after call head tx hp Rows0 Same Dom Byte ltac:(unfold heap_ptr_at;rewrite(f_equal snd Same:globals call=globals after);exact Ptr) ltac:(lia) Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj (proj1 DataHead)(conj(authorization_tables_initial head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y ((Result & Ry) & J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:runtime_tables_owning y bs tx msg fence first owns).
{ exact(runtime_table_restriction y bs tx msg fence first (with_authority owns key) owns (fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns (Extra key) y
(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) y owns Result Small)). }
assert(Sites:forall selected b entry (R:word 64->N->Prop),
(forall b0 len,owns b0 len ->R b0 len) ->
reached deleg_body call b entry ->mapped entry ->
(forall field x,reached b entry(dispatch_set_call field)x ->field<>transaction_code ->
exists key,has_word x(strlit "addr")key /\owned_query 20 R key) ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra selected) b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)
by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns (Extra selected)
lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia) ltac:(lia) PlBs BoTx KeyBo BeforeTab ltac:(lia) _).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_ & <-).
pose proof(reached_trans _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (proj1 Mcall)
(eq_refl:keeps_key sk_key after_init_name deleg_body=true) Inside));exact Key. }
assert(Child:active_child x frame).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning sub bs tx msg fence first Kx /\owned_query 20 Kx key
end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab (Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M (reached_trans _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab (Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M (reached_trans _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];
match type of Visit0 with
| reached _ _ (dispatch_set_call ?field) _ =>
destruct(Keys field x Visit0 ltac:(discriminate))as(key & Name & Query);
exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))
end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns (Extra selected) D)as StepW.
rewrite <-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth
(reached_trans _ _ _ _ _ _ ToCall(reached_trans _ _ _ _ _ _ At SiteW)) RunW FlowW TimeW (Inc _ _ Prefix)
ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia) Prior)as(PostW & NextW).
split;[exact PostW|].
intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT (NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }

assert(ReadStep:forall q f xs u b ls rt o y selected,
let R:=with_authority owns selected in writer_nowarm f=true ->List.In f loop_readers ->
lreach authorizations_loop head q u ->calls_here q f xs ->Qz81.entry_call u f xs b ls rt ->
let entry:=set_locals ls(dec_clock u) in
evaluate(b,entry)=(o,y) ->finish_or_error o ->lower<=clock y ->
(f=strlit "get_code" \/exists key,has_word entry(loop_key_name f)key /\owned_query 20 R key) ->
E0 selected entry ->E0 selected y /\(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(dispatch_set_call field)x ->field<>transaction_code ->
exists key,has_word x(strlit "addr")key /\owned_query 20 R key).
{ intros field x Vis Ne.
rewrite(Qz1218.entry_body _ _ _ _ _ _ (proj1 Mu) Enter)in Vis.
destruct(authorization_mark_key entry x f field Write Read (proj1 Mu) Vis Ne)as(Nc & Keep).
destruct Addr as[Bad|(key & Nm & Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra selected)
input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time
(reached_trans _ _ _ _ _ _ Global At) Rec (Inc _ _ Own) Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }

assert(Validate:forall sc q u xs b ls rt o y,
lreach authorizations_loop head capture_authority sc ->P sc ->
lreach capture_authority sc q u ->calls_here q(strlit "validate_authorization_checks")xs ->
Qz81.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,y) ->finish_or_error o ->lower<=clock y ->
exists key,has_word u(strlit "rec")key /\Ext key y /\owned_query 20(with_authority owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(join_lexical_paths _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lq))as Mu.
destruct(validation_entry sc u q xs b ls rt owns Ext Mu Path Here Enter Carry
(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>
Captured sc ls0 p rt0 rv z b0 loc sh (Some(panSem.Return v)) t Lex Enr Er Nz
(ex_intro _ recovery_warm Path0) En Run Logic.I Old))
as(key & Name & Arg & Live & Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q (strlit "validate_authorization_checks") xs u b ls rt o y key
ltac:(vm_compute;reflexivity) ltac:(right;left;reflexivity)
Lq Here Enter Eval Fin Time (or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok & J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_ & _ & _ & Words) & DataLast) & _) & J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(run_reserved_selection head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(capture_leaf_calls head sc y o lower P (path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lex)) Lex Run Fin Time SameP _ _ Old).
+ intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
* pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite <-E in StepR.
split.
1:exact(StepR (reached_trans _ _ _ _ _ _ Global Local) Here Enter Eval Flow Rec Prefix
ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite <-E in Ret.
exact(Ret (reached_trans _ _ _ _ _ _ Global Local) Here Enter Eval Flow Prefix
ltac:(apply Sub;left;left;apply active_key_region) Dig Sp PlBs
(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
* destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key & _ & Result & _).
exact(Drop key z Result).
+ intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key & _ & Res & _);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc check_after_warm check [auth_arg;Var Local(strlit "rec")] fn ll shape (Some(panSem.Return ok)) y
Lex Old Path (conj eq_refl eq_refl) En Eval Logic.I Time)as(key' & Name' & Result & Q).
unfold has_word in Name,Name';rewrite Name in Name';injection Name' as <-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=with_authority owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y /\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns (Extra key)
(Inc _ _ Own) Order Rec Outside m y o M (reached_trans _ _ _ _ _ _ Global Site) Lex Eval Flow Cut _ (proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(join_lexical_paths _ _ _ _ _ _ Lex Path)as Lq.
pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Local))as G.
assert(CurEv:active_child u frame)by(unfold active_child;rewrite G;exact Active).
destruct(fee_entry f)eqn:Fee.
+ destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns (Extra key)
Mu CurEv Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (Inc _ _ Own) Fee Enter Run Prior)as(PostF & KeepF).
split;[exact PostF|].
intros(A0 & B0 & L0 & F0 & S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+ destruct(classic(f=strlit "get_code"))as[->|Ncode].
* exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity) Lq Here Enter Run Fin Time (or_introl eq_refl) Prior).
* destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:has_word u(strlit "authority")key).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(body_query_argument head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time (or_intror(ex_intro _ key(conj Arg Q))) Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(writer_nowarm_cases f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];
try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall (R0:word 64->N->Prop) p x y0 v,
(forall a len,R a len ->R0 a len) ->
(p=function_body guestFn_get_account \/p=function_body guestFn_modify_state_commit) ->
reached deleg_body call p x ->has_word x(strlit "addr")key ->owned_query 20 R0 key ->
evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns (Extra key) in
live x ->tx_rows_ready x tx ->(live y0 /\tx_rows_ready y0 tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns (Extra key)
input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX
(reached_trans _ _ _ _ _ _ Global VisX) Rec (Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(getter_mark_key _ x x0 field key (or_intror(or_introl eq_refl)) (proj1 Mx) Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab (Extra key)
input ctxt s0 k lower x nextstate key rv D E U Pa (reached_trans _ _ _ _ _ _ Global VisX) ClockX
(JournalAt _ x (reached_trans _ _ _ _ _ _ ToDepth (reached_trans _ _ _ _ _ _ ToCall VisX)))
Mx Addr Q0 (fun a len O=>Inc0 _ _ (Sub a len O)) Room Rec Geo PlBs BeforeTab ltac:(lia) ltac:(lia) Link EvalX Px)as(FinalX & KeepX & TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qz450.declaration_base _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns (Extra key) tab key q xs b ls rt out
M Base0 Global (reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ Lex)) Auth Q Path Here Enter Run Fin Time Rec
(fun a len O=>Inc _ _ (Sub a len O)) Geo ltac:(lia) Order Sp PlBs BeforeTab ltac:(lia) Link
(fun x AtX=>JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall AtX))) RunStep (proj1 Prior)(proj2 Prior)). }
pose proof(valid_body_mutation_addr m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qz1218.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=function_body guestFn_increment_nonce)in Id;subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(quiet_call_finishes_as_return u z (strlit "increment_nonce") xs _ ls rt out (proj1 Mu) ltac:(vm_compute;reflexivity) Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra key) entry z v Mu Order Outside Rec (Inc _ _ Own) Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(reached_return_time _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(reached_trans _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv (fun _ _ H0=>H0) _ VisX (Bind key Addr) Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold heap_ptr_at;rewrite(f_equal snd Same:globals call=globals after);exact Ptr) Fg
ltac:(lia) Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:has_word u(strlit "authority")key).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qz450.declaration_base _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0 & _ & _ & _).
pose proof New as(_ & _ & (_ & Hi) & _).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
q xs b rt out upper key watch frame owns M Base0 (reached_trans _ _ _ _ _ _ Global Site) Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name
ltac:(lia) Outside Rec Prior Below)as(PostT & _ & KeepT).
exact(conj PostT KeepT).
Qed.

Theorem split_authorization_loop after frame:
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
joint_authorization_loop after frame ->
cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame /\
journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & _ & Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New (DataH & Rest) Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & J & _).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.

End ClearArea.
End Qz3beb.

Module Qz3bec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2093 Qz2097 Qz20f8 Qz2092 Qz20cb Qz1f4d Qzd4 Qz1b3 Qz1b4 Qz8b1 Qz23 Qz189a Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz10 Qz81 Qz234d Qz2f9d Qz2f92 Qz5 Qz1e Qzc Qz3e0 Qz63 Qz3 Qz450 Qz31d3 Qz31b Qz5f7 Qze3 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3ba9 Qz3bc1 Qz3b85 Qz2f92 Qz3b9.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz31f3 Qz31d9 Qz4f Qze97.
Definition ordinary_range_debits (start:state 64 HostMemory.HostMemory) lower:=
forall head x y,reached Qz1e.entry_call start driver head ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->past_meter head (clock y) ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
funded_pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.

Definition ordinary_range_roots (start:state 64 HostMemory.HostMemory) lower:=
forall head,reached Qz1e.entry_call start driver head ->lower<clock head ->
metered_head(Qz2e5.initial_frames head).


(* The reserve at +72 is separate. The additional charge at +192
   records only regular gas spent on state, so the regular startup
   allowance works for both ordinary and system launches. *)
Import Qz3404 Qz31de Qze1.

(* On a fixed live prefix all earlier heads have the same execution
   history. The caller can therefore use a different invariant in
   payment_iteration_heads without replaying the gas argument. *)
Lemma ordinary_prefix_meter s (G:S->Prop) x cut:
live_history G s x ->cut<clock x ->payment_meter_origin s cut G ->
forall Inv,payment_meter_origin s (clock x-1) Inv.
Proof.
intros Hist T Fuel Inv z P On Time _.
exact(Fuel z P On ltac:(lia) (earlier_history G s x Hist z P ltac:(lia))).
Qed.

Section Driver.
Variables (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Variables (s0:S) (k:N).
Local Abbreviation start:=(set_clock k s0).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Entry s x:=(ordinary_storage_entry start s x bs pl rows n bo arr tx log buf dir msg fence first owns G).

Definition ordinary_entries (s:S) :=
forall x,live_history G s x ->enters_loop frame_guard x=true ->lower+1<clock x ->
(forall Inv,payment_meter_origin s (clock x-1) Inv) ->Entry s x.

Theorem ordinary_meter_heads input ctxt s finish out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
mapped start ->reached Qz1e.entry_call start driver s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(driver,s)=(Some(panSem.Return out),finish) ->lower<=clock finish ->
G s ->ordinary_entries s ->ordinary_range_roots start (lower+1) ->ordinary_range_debits start (lower+1) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros D M Root U P RunDriver EndDriver Live Build Roots Due.
assert(Block:forall x:S,G x ->local_block x).
{ intros x (((hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _) & _) & _).
exists bs;split;[exact Bs|change(w2n heap_limit)with scratchStart in Hi;lia]. }
assert(Move:history_meter_edges start s (lower+1) G (banked_buffer_head start)).
{ intros x y Pfx On Run Next Time Hist A B Prev.
exact(Due s x y Root Pfx On Run Next Time Prev). }
enough(Fuel:payment_meter_origin s (lower+1) G).
{ split;[|exact Fuel].
intros x Hist Guard Time.
pose proof(returning_active_ticks s finish x out (path_code _ _ (proj1 M) _ _ Root)
RunDriver (history_linked G s x Hist) Guard)as Tick.
exact(Build x Hist Guard ltac:(lia) (ordinary_prefix_meter s G x (lower+1) Hist ltac:(lia) Fuel)). }
intros last Past On End History.
pose proof(path_clock_bound _ _ _ _ (buffer_prefix_reached s last Past))as Limit.
pose proof(Roots s Root ltac:(lia))as Seed.
assert(Prev:past_meter s (clock last-1)).
{ refine(history_meter_cut input ctxt s0 k s (lower+1) G (clock last-1) D M Root _ _ Seed ltac:(lia) _ _ Move).
- intros p w f args b ls sh C0 S0 A E B;exact(U p w f args b ls sh C0 S0 A E ltac:(lia)).
- intros tag w sp fp S0 B;exact(P tag w sp fp S0 ltac:(lia)).
- intros x Prefix Guard Time.
pose proof(earlier_history G s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E L Succ];subst x.
+ destruct(Block s Live)as(w & WordAt & Small);exists w;exact(conj WordAt Small).
+ exact(Block b (Succ Guard)).
- intros c Le Fuel x H Guard T.
exact(proj1(proj1(proj1(Build x H Guard ltac:(lia) (ordinary_prefix_meter s G x c H T Fuel))))). }
exact(history_meter_sites s _ G Prev last Past On ltac:(lia) History).
Qed.
End Driver.

End ClearArea.
End Qz3bec.

Module Qz3bed.
Import Qz22e9 Qz32fb.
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
Import Qz662 Qzd4 Qz8b1 Qz2e5 Qz673 Qz2fab Qz2faa Qz2fac Qz2e2c Qz60b Qz5 Qz670 Qz3b9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz32fc.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Lemma ordinary_target_seed {F}(s:state 64 F) bs msg (owns:word 64->N->Prop):
(forall ev,active_child s ev ->gas_cell s ev 112=Word msg) ->
((exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\gas_cell s msg 32=Word ptr) \/
(exists key,gas_cell s msg 32=Word key /\aligned 3 key=true /\w2n msg+176<=w2n key /\owned_query 20 owns key)) ->
w2n msg+40<=scratchStart ->
owns (n2w 88:word 64)(w2n bs+80-88) ->
receipt_root_query s msg owns /\
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) /\
balance_target_owned owns s.
Proof.
intros Ptr [(key & Low & High & Name)|(key & Name & A & Beyond & Query)] Fit Area.
2:{ split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intro Root;exact(target_stack_seed (initial_frames s) bs msg Root Ptr (ex_intro _ key(conj Name(conj A Beyond)))).
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))). }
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
Import Qz3b95.
Import Qzd62 Qzd65.
Import Qz332c Qz3290 Qz2f01.
Import Qz31ef.
Import Qz31ee.
Import Qz31e5.
Import Qz31f2.
Import Qz26ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1f3e Qz208f Qz2090 Qz1f4d Qz8b7 Qzf0c Qz46c Qz46d Qz1 Qz1e6f Qz464 Qz44f Qz1a9 Qz1b3 Qz1b4 Qz8b1 Qz15aa Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz55 Qz2fba Qz305f Qz305d Qz2f9d Qz234e Qz3059 Qz3061 Qz234d Qz2467 Qz2f9a Qz303c Qz30e4 Qz30ea Qz30e9 Qz2faa Qz2fac Qz2e2c Qz15bf Qz1dc1 Qz60b Qzf0d Qz5 Qzd2a Qz1e Qz3b9 Qz8f2 Qz22e7.
Import Qz3193 Qz2f7a Qz316a.
Import Qz206a Qz31b2.
Import Qz31b3 Qz306b Qz3060.
Import Qz31f3 Qz31d9 Qz31f0 Qz4f Qz23 Qz2097 Qz2092 Qz20f8 Qzf46 Qz2ac.
Import Qz3 Qze97 Qz3264 Qz3265 Qz3266 Qz3268 Qz3269 Qz326b Qz3270 Qz328d Qzd52.
Import Qz328e Qz328f Qz189a.
Import Qz234c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3bec Qz3ba9 Qz3b85 Qz3290.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3406 Qz33a5 Qz33a1 Qz33a2 Qz304c Qz1631.
Import Qz3b97 Qz3075 Qz1765 Qz114a Qzc08 Qz3b80 Qz2c04 Qz3b96 Qz3bc1 Qz175d Qz1759 Qz3076.
Import Qz348b Qz31de Qz3223 Qz2c1c Qz33f8.
Section Driver.
Variables (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Definition ordinary_reservation_inputs (start s:S) :=
history_read_limit s dir (w2n tx) /\message_warm_order s msg /\
caller_table_links (initial_frames s) /\cache_read_layout s dir /\
(forall ev,active_child s ev ->gas_cell s ev 112=Word msg /\child_message_links s ev msg /\cell_nat s ev 16=0) /\
driver_target s bs tx msg fence first /\
protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames s) /\
ordinary_range_roots start (lower+1) /\ordinary_range_debits start (lower+1).

Theorem reserved_active_heads input ctxt s0 k (s t:S) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver s ->under_output start driver s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->w2n(block_key_address bs)+64<=w2n arr+128 ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_reservation_inputs start s ->
exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) /\
GW start wide s /\
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct Init as(Limit & Warm & Links & Cache & Fields & Dest & Entry & Roots & Due).
destruct(history_reservation_seed s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(proj1 Live) Limit Warm (proj2(proj2(proj2(proj2 Bounds)))))as(hp & parts & records & zones & index & Hptr & Max & Frozen & Group & Span).
set(base:=fun b len=>owns b len \/ (directory_read_piece s hp dir parts records zones b len \/instance_segments index b len)).
destruct(reserve_driver_target s bs tx msg fence first base Group Dest)as(wide & Wide & Incl & TargetSeed).
assert(Cover:covered_reads dir (w2n arr+128) (w2n tx) wide s).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(Incl b len (or_intror Q))(Span b len Q)). }
assert(W:GW start wide s)by exact(conj(conj Wide(proj2(proj1 Live)))(proj2 Live)).
assert(Base:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len)
by(intros b len R;apply Incl;left;exact(Protect b len R)).
pose proof Wide as(h & _ & _ & _ & _ & _ & Hi & BT & _ & _ & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bds).
change(w2n heap_limit)with scratchStart in Hi.
assert(Area:wide (n2w 88:word 64)(w2n bs+80-88)).
{ apply Base;left;left;left;right;right;right;right;right;split;reflexivity. }
destruct(ordinary_target_seed s bs msg wide (fun e E=>proj1(Fields e E)) TargetSeed ltac:(lia) Area)
as(QueryW & Initial & Target).
assert(Stack:driver_stack_placed (initial_frames s)).
{ destruct(proj1(proj1 Entry))as(ev & rec & tail & root & stack & (Start & _ & e & r & Act & C & Fr & Lo & Hi0 & _) & _).
pose proof Start as(A' & C' & _).
unfold active_child in Act,A';rewrite Act in A';injection A' as <-.
rewrite C in C';injection C' as <-.
exists e,r;exact(conj Fr(conj Lo(conj Hi0 Start))). }
set(sel:=selected_cache_reads s (w2n tx) wide).
pose proof(select_cache_reads s dir (w2n arr+128) (w2n tx) wide Cover Cache)as Selected.
assert(Sizes:forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx).
{ intros p len Z;destruct(Bds p len (proj1 Z))as(Lp & Sz & _).
exact(conj Lp(conj Sz(proj1(proj2 Z)))). }
exists wide;refine(conj (fun b len Own=>Incl b len (or_introl Own))(conj Base(conj W _))).
refine(ordinary_meter_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s0 k input ctxt s t rv
D M At U P Run Cut W _ Roots Due).
intros x H O T Fuel.
pose proof Bounds as(BL & LB & BA & AT & AF).
set(cut:=clock x-1).
assert(Le:lower<=cut)by(unfold cut;lia).
assert(Up:unpaired_releases_from Qz1e.entry_call start cut)
by(intros p y f args b ls sh C0 S0 A0 E B0;exact(U p y f args b ls sh C0 S0 A0 E ltac:(lia))).
assert(Sp:saved_pair_words Qz1e.entry_call start cut)
by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
refine(ordinary_live_entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide sel
input ctxt s0 k s cut D Up Sp (fun high Le0=>Seeds high ltac:(lia)) (proj1 M) At Digit Sponge Low ltac:(lia) ltac:(lia)
(fun b len R=>Base b len(or_introl R)) Bound Bounds Journal Wide QueryW Initial
(fun e E=>proj1(proj2(Fields e E))) (fun e E=>proj2(proj2(Fields e E))) Map
(Base _ _ (or_intror(conj eq_refl eq_refl))) Room Target Entry (Fuel _) Nib Out Base
(conj(conj(proj1 W)(caller_table_links_frame (initial_frames s) s eq_refl Links))
(registered_stack_frame (initial_frames s) s eq_refl Stack)) Selected
(selected_cache_clear s (w2n tx) wide) (fun b len R=>proj1 R) Sizes
x (history_linked _ _ _ H) O ltac:(unfold cut;lia) _).
Qed.

Theorem ordinary_reserved_return input ctxt s0 k (s t:S) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver s ->under_output start driver s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->w2n(block_key_address bs)+64<=w2n arr+128 ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~settled_root_entry s ->~matched_empty_root s ->ordinary_reservation_inputs start s) ->
(forall wide:word 64->N->Prop,
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(~settled_root_entry s /\~matched_empty_root s))as[(A & B)|Skip].
2:{ refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Room s t rv Map Live _ Run Cut).
intros A B;exact(False_rect _ (Skip(conj A B))). }
destruct(reserved_active_heads input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut (Init A B))
as(wide & _ & Base & W & Heads).
refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Base _ _ (or_intror(conj eq_refl eq_refl))) Room s t rv Map W _ Run Cut).
intros _ _;exact(Sites wide Base Heads).
Qed.
End Driver.

End ClearArea.
End Qz3bed.

Module Qz3bee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.


Import Qz32fe Qz3301 Qze99 Qz81 Qz54 Qz2ac.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3b80 Qz3218 Qz3240 Qz3242 Qzd65 Qz8b7 Qzd66 Qzd62 Qzddd Qz22f1 Qzd52.


Import Qz1c51.
Import Qz3b87 Qz31e Qz55 Qz4f.
Section Cache.
Variables (start:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Lemma exit_heap (s:S):P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & h & _ & _ & _ & H & A & L & _).
exists h;auto.
Qed.

Lemma exit_transfer (s t:S) hp: mapped s ->table_heap_frame s t hp hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Proof.
intros _ Frame W (w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Tables as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(live_placed_at_open s t bs hp hp w q Frame ltac:(lia) W L Placed)as(NewQ & PQ).
exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(owning_heap_frame s t bs tx msg fence first _ hp hp Tables Frame)))))))).
Qed.

Lemma exit_move (s t:S):mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Proof.
intros M E D B Live;destruct(exit_heap s Live)as(h & H & A & L).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
refine(exit_transfer s t h M _ _ Live);[constructor|now rewrite Gl].
all:try assumption;try now rewrite Gl.
- unfold heap_ptr_at;now rewrite Gl.
- exact(conj(N.le_refl _)L).
- intros;now rewrite Mem.
Qed.

Lemma exit_ev (s:S) val:mapped s ->P s ->P(set_global(strlit "ev")val s).
Proof.
intros M Live;destruct(exit_heap s Live)as(h & H & A & L).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")val s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(exit_transfer s _ h M);[|apply Names;discriminate|exact Live].
constructor;[exact H|unfold heap_ptr_at;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)L)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
End Cache.

End ClearArea.
End Qz3bee.

Module Qz3bef.
Import Qzd4 Qz19d2.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2e06 Qz1e5d Qz2022 Qz2e05 Qz161e Qze0 Qzd7f Qz3b5 Qz3b7 Qz896 Qz3b4 Qzc20 Qz5fa Qz1c6c Qz60c Qz479 Qz55 Qz54 Qz4f5 Qz18 Qz1e Qz2ac Qze3 Qz81 Qze1 Qz31e Qz477 Qz478 Qz473 Qzde Qz3de Qz159 Qz4f Qzddd Qz5 Qz3 Qz1 Qz173 Qz8b8 Qzef Qz9a Qz380 Qz382 Qz67 Qz1da.
Open Scope N_scope.

Import HostMemory.
Import Qz3bee Qz8b1 Qz2025 Qz2024 Qz17c Qz1ef9 Qz1386 Qz1e84 Qz4a.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_create_finish).
Local Opaque evaluate guest_table guestAst.
Section Deposit.
Variables (start s:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun x=>process_cache_exit start x bs arr tx msg fence first packet).
Local Abbreviation ws:=(fun x:S=>FLOOKUP(globals x)(strlit "ws")).

(* During fee charging the table frames expose only the block and
   transaction pointers. Remember the state with the original witness
   pointer and recover that pointer at the two control-flow boundaries. *)
















End Deposit.

End ClearArea.
End Qz3bef.

Module Qz3bf0.
Import Qzd4 Qz19d2.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2e06 Qz1e5d Qz2022 Qz2e05 Qz161e Qze0 Qzd7f Qz3b5 Qz3b7 Qz896 Qz3b4 Qzc20 Qz5fa Qz1c6c Qz60c Qz479 Qz55 Qz54 Qz4f5 Qz18 Qz1e Qz2ac Qze3 Qz81 Qze1 Qz31e Qz477 Qz478 Qz473 Qzde Qz3de Qz159 Qz4f Qzddd Qz5 Qz3 Qz1 Qz173 Qz8b8 Qzef Qz9a Qz380 Qz382 Qz67 Qz1da.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(child_binding(strlit "process_message"))[strlit "msg"]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]creation_child_tail).
Proof. reflexivity. Qed.

Import HostMemory.
Import SourceSemantics.
Import Qz3bee Qz3b80 Qz35ff Qz2e08 Qz5d5 Qz8b1 Qz150a Qz23.

Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guestAst evaluate guest_table creation_child_tail deposit_catch_call.
Section Return.
Variables (start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.

(* The handler and the deposit run after this particular child returned.
   Calls from descendants inside process_message need their own journal. *)
Definition returned_creation_site (q:prog 64)(x:S):=
exists s ls rt fr mid,
caller_path(child_binding(strlit "process_message"))create_route s root entry /\
reached root entry create_route s /\
Qz81.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt /\
let call:=set_locals ls(dec_clock s)in
has_word call(strlit "msg")msg /\
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) /\
lower<=clock mid /\P mid /\
reached creation_child_tail (set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid)) q x.

Definition creation_exit_steps:=
(forall s ls rt fr mid,caller_path(child_binding(strlit "process_message"))create_route s root entry ->
reached root entry create_route s ->Qz81.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s) in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) ->
lower<=clock mid ->P mid) /\
(forall q args s p ls rt r z,calls_here q(strlit "state_restore")args ->
reached root entry q s ->returned_creation_site q s ->P s ->Qz81.entry_call s(strlit "state_restore")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->lower<=clock z ->P z) /\
(forall q args s p ls rt r z child,has_word(set_locals ls(dec_clock s))(strlit "msg")msg ->
calls_here q(strlit "create_finish")args ->reached root entry q s ->returned_creation_site q s ->P s ->
active_child s child ->frame_record child ->
Qz81.entry_call s(strlit "create_finish")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->lower<=clock z ->P z).

End Return.
Local Abbreviation root:=creation_body.
Import Parameters.
Theorem creation_packet_exit (start:S) lower entry last v bs arr tx msg fence first packet:
mapped start ->base_addr start=n2w sourceBase ->global_word entry(strlit "evm_empty") ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start root entry ->
evaluate(root,entry)=(Some(panSem.Return v),last) ->lower<=clock last ->
has_word entry(strlit "msg")msg ->creation_exit_steps start entry lower bs arr tx msg fence first packet ->process_cache_exit start last bs arr tx msg fence first packet.
Proof.
intros Map Base Empty U Saved Root Run Cut Msg (Process & Restore & Finish).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(same:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t;exact(process_exit_frame start s t bs arr tx msg fence first packet). }
pose proof(exit_move start bs arr tx msg fence first packet)as Move.
assert(Timed:forall p a r z,reached root entry p a ->evaluate(p,a)=(r,z) ->lower<=clock z).
{ intros p a r z V E;pose proof(reached_return_time _ _ _ _ V)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
destruct(checked_prefix_path _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s & end_ & Path & At & Slots & Eval).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Eval)as(u & FinalEval & Close);rewrite Run in FinalEval;injection FinalEval as <-.
destruct(returning_binding_state _ _ _ _ _ root entry s end_ v At Eval)as(vs & p & ls & rt & val & mid & last_ & Args & Look & Inside & Child & InTail & Tail & End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)process_decl Look)as ->.
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr & ->).
pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:Qz81.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:has_word(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:has_word s(strlit "msg")msg)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look];reflexivity. }
pose proof(Timed _ _ _ _ Inside Child)as Time.
pose proof(Process s ls rt fr mid Path At Enter MsgCall Child Time)as B.
assert(Fr:frame_record fr).
{ refine(Qz897.wrapper_frame_record start _ mid _ fr lower Map _
_ _ (or_introl eq_refl) (reached_trans _ _ _ _ _ _ Root Inside) Child Time).
- exact Base.
- intros a x f args b lm sh Ok Hit Here Ent High Arena;exact(U a x f args b lm sh Ok Hit Here Ent ltac:(lia) Arena).
- intros tag x scratch frame Hit High Sx A;exact(Saved tag x scratch frame Hit ltac:(lia) Sx A). }
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Name:has_word en(strlit "child")fr)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:has_word en(strlit "msg")msg).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots (strlit "msg") (or_introl eq_refl));exact Msg. }
assert(TailSite:forall q x,reached creation_child_tail en q x ->
returned_creation_site start entry lower bs arr tx msg fence first packet q x).
{ intros q x Hit;exists s,ls,rt,fr,mid.
exact(conj Path(conj At(conj Enter(conj MsgCall(conj Child(conj Time(conj B Hit))))))). }
pose proof(path_mapped _ _ _ _ M InTail)as Me.
assert(RestoreAt:forall q args,calls_here q(strlit "state_restore")args ->
preserves_invocation creation_child_tail en P q(strlit "state_restore")args).
{ intros q args Here x p0 ls0 rt0 r z Hit Ps Ent E Flow.
pose proof(reached_trans _ _ _ _ _ _ InTail Hit)as V.
exact(Restore q args x p0 ls0 rt0 r z Here V (TailSite q x Hit) Ps Ent E Flow
(Timed _ _ _ _ (entry_reached _ _ _ _ _ _ _ _ _ V Here Ent) E)). }
assert(Discard:preserves_phrase creation_child_tail en P restore_snapshot).
{ unfold restore_snapshot.
refine(mapped_invariant_check creation_child_tail en P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore")) _ Me Move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(RestoreAt q es Here).
- cbn[discard_call invariant_check local_destination];apply bool_decide_spec;reflexivity. }
assert(Catch:forall x r out,reached creation_child_tail en deposit_catch_call x ->
P x /\Qz8b1.active_child x fr ->has_word x(strlit "msg")msg ->
evaluate(deposit_catch_call,x)=(r,out) ->launch_flow r ->P out /\Qz8b1.active_child out fr).
{ apply workspace_placed_deposit_catch;[exact Me|exact Fr|exact(reached_global_word _ _ _ _ _ InTail Empty)|exact same|exact Move|
exact(exit_heap start bs arr tx msg fence first packet)|exact(exit_transfer start bs arr tx msg fence first packet)|].
intros q f es [->| ->] Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- pose proof(reached_trans _ _ _ _ _ _ InTail Visit)as V.
destruct(Origin eq_refl)as(-> & Bound).
exact(Finish q _ u p ls0 rt0 r outstate fr (finish_message_entry u p ls0 rt0 msg (path_code _ _ (proj1 M)_ _ V) Bound Enter0)
Here V (TailSite q u Visit) Previous Active Fr Enter0 Exec Flow (Timed _ _ _ _ (entry_reached _ _ _ _ _ _ _ _ _ V Here Enter0) Exec)).
- exact(RestoreAt q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(placed_creation_tail creation_child_tail en P fr msg Me same (exit_ev start bs arr tx msg fence first packet) Catch
Discard
en _ last_ (reached_root _ _) (conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.

End ClearArea.
End Qz3bf0.

Module Qz3bf1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz22e9 Qz8b7 Qz3 Qzd62 Qz16f5 Qz473 Qz18 Qz3b5 Qz2ac Qz123e Qz31e Qz81 Qz3601 Qz15bf Qz15c3 Qz5 Qz173 Qzf41 Qz22e7.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qz3b98 Qz1684 Qz1e6f Qz54 Qze3 Qz479.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Opaque evaluate guest_table guestAst.

Definition creation_undo_rows (s:S) bs arr tx msg fence first:=
caller_table_links s /\exists log0,cache_journal_clear s bs arr tx log0 /\
exists pl rows n bo buf address floor,creation_journal_bounds bs tx log0 bo arr floor /\
floored_live s bs pl rows n bo arr tx first log0(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).

Theorem creation_undo_cache (start s z:S) bs arr tx msg fence first packet args body ls rt r:
mapped s ->Qz81.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
process_cache_exit start s bs arr tx msg fence first packet ->
(forall rv,body=undo ->evaluate(undo,call)=(Some(panSem.Return rv),z) ->
FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
creation_undo_rows call bs arr tx msg fence first) ->
process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Ms Enter call Ev Flow Cache Rows.
pose proof(process_exit_frame start s call bs arr tx msg fence first packet eq_refl Cache)as Live.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
exact(process_exit_frame start call (empty_locals call) bs arr tx msg fence first packet eq_refl Live).
- destruct(Rows rv eq_refl Ev Ne)as(Links & log0 & Clear & pl & rows & n & bo & buf & address & floor & Bounds & prior & Roll & Low).
exact(restore_process_cache start call z bs pl rows n bo arr tx log0 buf address msg fence first floor packet rv prior
Ms Links Bounds Roll Low Clear Ev Live).
Qed.

End ClearArea.
End Qz3bf1.

Module Qz3bf2.
Import Qzd4 Qz19d2.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2e06 Qz1e5d Qz2022 Qz2e05 Qz161e Qze0 Qzd7f Qz3b5 Qz3b7 Qz896 Qz3b4 Qzc20 Qz5fa Qz1c6c Qz60c Qz479 Qz55 Qz54 Qz4f5 Qz18 Qz1e Qz2ac Qze3 Qz81 Qze1 Qz31e Qz477 Qz478 Qz473 Qzde Qz3de Qz159 Qz4f Qzddd Qz5 Qz3 Qz1 Qz173 Qz8b8 Qzef Qz9a Qz380 Qz382 Qz67 Qz1da.
Open Scope N_scope.

Import HostMemory.
Import Qz3bee Qz3bef Qz3bf0 Qz3bf1 Qz8b1 Qz150a Qz201b Qz1e84 Qz17c Qz1ef9 Qz3b87 Qzf0d Qz1c51.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Local Example finish_body:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.

Section Writers.
Variables (start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.









End Writers.

End ClearArea.
End Qz3bf2.

Module Qz3bf3.
Import Qzd4 Qz19d2.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2e06 Qz1e5d Qz2022 Qz2e05 Qz161e Qze0 Qzd7f Qz3b5 Qz3b7 Qz896 Qz3b4 Qzc20 Qz5fa Qz1c6c Qz60c Qz479 Qz55 Qz54 Qz4f5 Qz18 Qz1e Qz2ac Qze3 Qz81 Qze1 Qz31e Qz477 Qz478 Qz473 Qzde Qz3de Qz159 Qz4f Qzddd Qz5 Qz3 Qz1 Qz173 Qz8b8 Qzef Qz9a Qz380 Qz382 Qz67 Qz1da.
Open Scope N_scope.

Import HostMemory.
Import Qz3bee Qz3bef Qz3bf0 Qz3bf1 Qz8b1 Qz150a Qz201b Qz1e84 Qz17c Qz1ef9 Qz3b87 Qzf0d Qz1c51.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics.
Import Qzd62 Qz3bf2 Qz3bba Qz2349 Qz3218 Qz15bf Qzd65 Qz8b7 Qz22e7 Qz1e6f Qz1631 Qz304c Qz1d2a Qz8f2 Qz44f Qz5d5 Qz23.
Import Qz3604 Qz3217 Qz22e9.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first (s:S):=
caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first.
Section Inputs.
Variables (start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.



End Inputs.

(* Only the table and cache inputs at publication remain. *)






End ClearArea.
End Qz3bf3.

Module Qz3bf4.
Import Qz2348 Qz22e7.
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
Import Qz662 Qz233c Qz2345 Qz2346 Qz2025 Qzd4 Qz3 Qz1 Qz4a Qzde Qze50 Qz8b1 Qz473 Qz18 Qz15b0 Qz2ac Qz673 Qz81 Qz8b8 Qz55 Qz2348 Qz15bf Qze3 Qzf0d Qz670 Qz233a Qz159 Qzddd Qz22e7 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import Qz33b6 Qz2349 Qz3b9c Qz3b85 Qz3b87 Qz17c Qz1ef9.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3b9d Qz3bee Qz3b80 Qz3bf3 Qz3217 Qz3218 Qz1f0a Qz54 Qz8b7 Qz308e Qz218c Qz3606.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

(* The root message is in the heap below the frame, unlike a nested
   creation whose message is stored above that frame in scratch. *)
Definition install_key (s:S):=exists key wide,gas_cell s msg 32=Word key /\
runtime_tables_owning s bs tx msg fence first wide /\owned_query 20 wide key.

Lemma install_cache (s:S):creation_restore_input bs pl rows n bo arr tx log buf msg fence first s ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(_ & w & kb & X & _ & item & addr & inner & (Place & Prefix) & Gap & Sep & _).
exists w,item;exact(conj Gap(conj Place(conj(proj1 Prefix)(conj Sep
(cache_owns s w item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix))))).
Qed.

Theorem root_deposit (entry last:S) child r:
mapped entry ->owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
active_child entry child ->frame_record child ->
has_word entry(strlit "child")child ->has_word entry(strlit "msg")msg ->
install_key entry ->caller_table_links entry ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns entry ->
evaluate(function_body guestFn_create_finish,entry)=(r,last) ->
finish_or_error r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Ch Ms (key & wide & Cell & Tables & Query) Links Publish Run Flow Time (Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Cap & _).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(normal_install_prefix entry last child msg ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 Fee);exact H).
destruct(install_target c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(fee_then_install entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
pose proof Tables as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Gap & Fits & _).
unfold heap_ptr_at in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
unfold gas_cell in Read,Cell;rewrite Older in Read.
- rewrite Cell in Read;now injection Read.
- rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
subst addr.
assert(OwnedKey:payment_code_target bs tx msg fence first x).
{
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
{ refine(registered_table_heap_frame entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(payment_runtime_frame entry x bs tx msg fence first owns _ _ (proj1 Reg) Step Links)
(conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
assert(Eq:memory_globals last=memory_globals y)by(rewrite <-Back;exact(f_equal (@memory_globals _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top & _ & _ & _ & Top & _).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room y last top (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M Hit)) Top _ _ _ _ Py).
+ rewrite D,<-(f_equal (@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+ rewrite B,<-(f_equal (@be _ _)Close:be done_=be y),Bi,(Qze50.reached_byte_order _ _ _ _ Visit);reflexivity.
+ now rewrite Globals.
+ split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_deposit_heap entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step & A & I & W).
split.
+ exact(registered_table_heap_frame entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+ exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.

End ClearArea.
End Qz3bf4.

Module Qz3bf5.
Import Qzd4 Qz19d2.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2e06 Qz1e5d Qz2022 Qz2e05 Qz161e Qze0 Qzd7f Qz3b5 Qz3b7 Qz896 Qz3b4 Qzc20 Qz5fa Qz1c6c Qz60c Qz479 Qz55 Qz54 Qz4f5 Qz18 Qz1e Qz2ac Qze3 Qz81 Qze1 Qz31e Qz477 Qz478 Qz473 Qzde Qz3de Qz159 Qz4f Qzddd Qz5 Qz3 Qz1 Qz173 Qz8b8 Qzef Qz9a Qz380 Qz382 Qz67 Qz1da.
Open Scope N_scope.

Import HostMemory.
Import Qz3bee Qz3bef Qz3bf0 Qz3bf1 Qz8b1 Qz150a Qz201b Qz1e84 Qz17c Qz1ef9 Qz3b87 Qzf0d Qz1c51.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qzd62 Qz3bf2 Qz3bba Qz2349 Qz3218 Qz15bf Qzd65 Qz8b7 Qz22e7 Qz1e6f Qz1631 Qz304c Qz1d2a Qz8f2 Qz44f Qz5d5 Qz23.
Import Qz3604 Qz3217 Qz22e9.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first (s:S):=
caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first.
Import Qz3bf3 Qz3607 Qz3608 Qz3606 Qz5d5 Qz23.

Import Qz360b Qz3609 Qz3bf4 Qz3b9d Qz3b85 Qz450.
Local Example root_finish_fn:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Inputs.
Variables (start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
Variables (pl rows n bo log buf ws dir:word 64)(floor:N)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation Data:=(root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Definition root_child_result (process_input:S->word 64->S->Prop):=
(forall s ls rt fr mid,caller_path(child_binding(strlit "process_message"))create_route s root entry ->
reached root entry create_route s ->Qz81.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s) in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) ->
lower<=clock mid ->process_input call fr mid /\Data mid).

Theorem root_exit_steps:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start root entry ->
creation_journal_bounds bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
(forall call,reached root entry (function_body guestFn_create_finish)call ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->
root_child_result (fun _ _ mid=>P mid) ->
creation_exit_steps start entry lower bs arr tx msg fence first packet.
Proof.
intros M Base U Saved Root Geo Owned Room Publish Proc.
assert(Origin:forall q x,returned_creation_site start entry lower bs arr tx msg fence first packet q x ->
exists mid en fr,mapped mid /\Data mid /\frame_record fr /\state_frame en=state_frame mid /\
has_word en(strlit "child")fr /\reached creation_child_tail en q x).
{ intros q x Origin.
destruct Origin as(s & ls & rt & fr & mid & Path & At & Enter & Name & Run & Cut & _ & Tail).
pose proof(proj2(Proc s ls rt fr mid Path At Enter Name Run Cut))as Live.
pose proof(entry_reached root entry create_route s _ _ process_body ls rt At
ltac:(split;reflexivity) Enter)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
assert(Fr:frame_record fr).
{ refine(Qz897.wrapper_frame_record start _ mid _ fr lower M Base
_ _ (or_introl eq_refl) Hit Run Cut).
- intros a y f es b lm sh Ok V Loc Ent High Arena;exact(U a y f es b lm sh Ok V Loc Ent ltac:(lia) Arena).
- intros tag y scratch frame V High Sy A;exact(Saved tag y scratch frame V ltac:(lia) Sy A). }
pose proof(mapped_preserved _ _ _ _ Run (path_mapped _ _ _ _ M Hit))as Mm.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Named:has_word en(strlit "child")fr)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists mid,en,fr;exact(conj Mm(conj Live(conj Fr(conj eq_refl(conj Named Tail))))). }
split;[|split].
- intros s ls rt fr mid Path At Enter call Name Run Cut.
exact(proj1(Proc s ls rt fr mid Path At Enter Name Run Cut)).
- intros q args x body ls rt r z Here At Site Cache Enter E Flow Cut.
refine(creation_undo_cache start x z bs arr tx msg fence first packet args body ls rt r
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At)) Enter E Flow Cache _).
intros rv -> Exec Diff.
destruct(Origin q x Site)as(mid & en & fr & Mm & (Live & _) & Fr & Eq & Named & Tail).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact Mm).
assert(Mk:restore_mark q=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as(-> & _);reflexivity. }
pose proof(tail_restores bs pl rows n bo arr tx log buf msg fence first floor Geo en fr Me Named Fr
(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo mid en Eq Live) q x Tail Mk)as Init.
destruct(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x (set_locals ls(dec_clock x)) eq_refl Init)as(L & Bag).
exact(creation_undo_bag _ bs pl rows n bo arr tx log buf msg fence first floor Geo L Bag).
- intros q args x body ls rt r z child Nm Here At Site Cache Active Fr Enter E Flow Cut.
destruct(Origin q x Site)as(mid & en & fr & Mm & Data0 & Frame & Eq & Named & Tail).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact Mm).
destruct(finish_tail en fr Me Named q x args Tail Here)as(-> & Ch & Ex).
assert(Act:active_child x fr).
{ change(active_child(state_frame x)fr);rewrite Ex;unfold active_child.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord fr)en))(strlit "ev")=Some(ValWord fr)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(ChildEq:fr=child)by(change(Qz8b1.active_child x child)in Active;unfold Qz8b1.active_child in Act,Active;rewrite Act in Active;now injection Active);subst child.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Mx.
assert(Fn:body=function_body guestFn_create_finish).
{ rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);exact root_finish_fn. }
subst body;set(call:=set_locals ls(dec_clock x))in *.
assert(Fc:state_frame call=state_frame(set_global(strlit "ev")(ValWord fr)mid)).
{ unfold call;change(state_frame x=state_frame(set_global(strlit "ev")(ValWord fr)mid));rewrite Ex.
change(state_frame(set_global(strlit "ev")(ValWord fr)(state_frame en))=
state_frame(set_global(strlit "ev")(ValWord fr)(state_frame mid)));now rewrite Eq. }
destruct(finish_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
mid call fr Mm Geo Owned Room Fc Data0)as(Pre & Reg & Key).
pose proof(entry_reached root entry q x _ _ _ ls rt At Here Enter)as Visit.
exact(proj2(proj2(root_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
call z fr r Mx Owned Room Act Frame (finish_bound_child x _ ls rt fr (proj1 Mx) Ch Enter) Nm Key (proj1 Pre)
(Publish call Visit) E Flow Cut
(conj Reg(conj(install_cache bo arr pl rows n bs msg tx log buf fence first call Pre)
(process_exit_frame start x call _ _ _ _ _ _ _ eq_refl Cache)))))).
Qed.
End Inputs.

End ClearArea.
End Qz3bf5.

Module Qz3bf6.
Import Qz1c09 Qz55.
Import Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qzd65 Qz8b7 Qzd4 Qz1 Qz1e6f Qzd62 Qz19d2 Qz2df7 Qz23 Qz18 Qz3b3 Qz1fe2 Qzdbd Qz2df9 Qz382 Qz164a Qz1e08 Qz2e5c Qz2e5b Qz2ac Qz5d5 Qz81 Qz3510 Qz3512 Qz352b Qz3511 Qz348c Qz1620 Qz1d2a Qzd66 Qzf7 Qz5 Qz1e Qz8f2 Qz159 Qz1615 Qz19d1 Qz1e5d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz352c Qz1659 Qz17c Qz6ad Qzfda Qzd54 Qz1776 Qzf0d.

Import alignment.

Import HostMemory.
Import Qz352d Qz3220 Qz3513 Qz351d Qz3218 Qz321a Qz44f.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz1e Qze1 Qze3 Qz54 Qz1 Qz382 Qz175 Qz164a Qz1d27 Qz1659 Qz1d28 Qzd65 Qzf0d Qzd66 Qzd62 Qz3b3 Qz4a2 Qz8b7 Qz13ac Qz118e Qz15bc Qz1394 Qz140e Qzd57 Qzd5d Qzd4f Qzd5e Qz378 Qzddd Qz159 Qz81 Qz8f2 Qzd52 Qzd4 Qz1656 Qz1615 Qzccc Qz1da Qz1393.
Import Qz1620 Qz4a Qz6ac Qz8b8 Qz23 Qzf7.
Import Qz18 Qz2ac Qz173 Qz4f Qz5fa.
Import Qz1d29 Qz15c3.
Import Qz670 Qz107e.
Open Scope N_scope.


Import Qz352e Qz3b80 Qz3301 Qz3325 Qz26ba Qz3b82.
Import Qz3 Qz1d2a Qz1e6c Qz1e6d Qz4fd Qz3b2 Qz15be Qz3de Qz2c2 Qz381 Qz380 Qz894 Qz3b8 Qz1398 Qzd77.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.


Import Qz3b83 Qz3b81 Qz32fd Qz3bf2 Qz3bf3 Qz3218 Qz81 Qz54 Qz2ac.
Import Qz3217 Qz30ba Qz22e9 Qz22e7 Qzd52.
Import Qz2e3e.
Import Qz360e.
Definition creation_watch (msg log packet:word 64)(owns:word 64->N->Prop)(a:word 64):=
contained_word msg 176 a \/
(w2n log+journal_bytes<=w2n a /\w2n a+8<=w2n packet /\
exists b len,owns b len /\contained_word b len a).
Theorem creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall route last packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached Qz1e.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->

table_heap_frame entry route packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
(forall key,List.In key storage_globals ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached message_wrapper entry route_site route ->registered route ->
creation_cache route bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start route bs arr tx msg fence first packet ->
(let cold:=fun s=>creation_cache s bs pl rows n bo arr tx log buf msg fence first in
let exit:=fun s=>process_cache_exit start s bs arr tx msg fence first packet in
(forall ls rt mid val,let en:=set_locals ls(dec_clock route) in
Qz81.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->
reached create_branch route (function_body guestFn_account_deployable)en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
clock last<=clock mid ->registered en ->cold en ->exit en ->
(nonce_fee tx log fence mid /\creation_journal_seed mid bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory mid a=memory route a)) /\registered mid /\caller_table_links mid /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first /\cold mid /\exit mid /\(forall w q,live_cache mid w q ->live_cache route w q)) /\
(forall en mid val,reached create_branch route (function_body guestFn_process_create_message)en ->
evaluate(function_body guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->
clock last<=clock mid ->has_word en(strlit "msg")msg ->
registered en ->cold en ->exit en ->(forall w q,live_cache en w q ->live_cache route w q) ->(nonce_fee tx log fence en /\creation_journal_seed en bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory en a=memory route a)) ->caller_table_links en ->payment_bag en bs pl rows n bo arr tx log buf msg fence first ->exit mid)) ->
process_cache_exit start last bs arr tx msg fence first packet.
Proof.
intros D start M BL LX route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Heap Keys Globals Path Reg Cold Init (Deploy & Create).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
set(Q0:=fun s=>registered s /\creation_cache s bs pl rows n bo arr tx log buf msg fence first).
assert(Fr:forall u v,state_frame v=state_frame u ->P u ->P v)
by(intros u v;exact(process_exit_frame start u v bs arr tx msg fence first packet)).
assert(F0:forall u v,state_frame v=state_frame u ->Q0 u ->Q0 v).
{ intros u v E (T & C);split.
- exact(registered_message_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T).
- exact(creation_cache_frame u v bs pl rows n bo arr tx log buf msg fence first E C). }
set(Q:=fun s=>(forall w q,live_cache s w q ->live_cache route w q) /\Q0 s /\(nonce_fee tx log fence s /\creation_journal_seed s bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory s a=memory route a)) /\caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first).
assert(Fq:forall u v,state_frame v=state_frame u ->Q u ->Q v).
{ intros u v E (Back & T & (Fees & J & Same) & Ln & w & kb & X & Pack).
split.
{ intros a q Z;exact(Back a q (live_cache_same v u a q Z (f_equal memory_globals (eq_sym E))
(f_equal memaddrs (eq_sym E))(f_equal be (eq_sym E)))). }
assert(SameV:forall a,creation_watch msg log packet owns a ->memory v a=memory route a).
{ intros a W;rewrite(f_equal (@memory _ _)E:memory v=memory u);exact(Same a W). }
refine(conj (F0 u v E T)(conj (conj (nonce_fee_frame _ _ _ u v E Fees)(conj (creation_journal_seed_frame u v bs tx log msg fence first owns E J) SameV))(conj (caller_table_links_frame u v E Ln) _))).
exists w,kb,X;exact(store_bundle_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Pack). }
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached route_site route create_branch route).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ (creation_selection route last msg _ Msg Zero Run)). }
assert(Outer:reached Qz1e.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
change(P last).
refine(creation_route_layout route last _ msg packet P Mr Out Msg Zero Run Init _ _).
- intros r mid Ev Good Time.
refine(creation_branch_layout_between_calls route packet P Fr Mr Out Q mid r Fq Ev Good Init _ _ _).
+ intros ls rt z v en Enter To Ex T Live.
destruct(Deploy ls rt z v Enter To Ex ltac:(lia)
(proj1(F0 route en eq_refl (conj Reg Cold))) (proj2(F0 route en eq_refl (conj Reg Cold))) Live)as(J & R & Ln & Bag & C & L & Back).
refine(conj L(conj (conj Back(conj (conj R C)(conj J(conj Ln Bag)))) _)).
refine(global_word_after _ en z _ (strlit "evm_empty") _ Ex).
exact(installed_frame_words input ctxt s0 k _ _ en(strlit "evm_empty") D
(reached_trans _ _ _ _ _ _ Outer To) (or_introl eq_refl)).
+ intros en z v To Ex T Name (Back & (R & C) & J & Ln & Bag) Live.
exact(Create en z v To Ex ltac:(lia) (Name msg Msg) R C Live Back J Ln Bag).
+ intros en z v To Output E Ex Live.
exact(packet_cache_writes start en z bs arr tx msg fence first packet _ _
(path_mapped _ _ _ _ Mr To) Output Room (or_intror(conj eq_refl E)) Ex Live).
- intros post To Ex Output Live.
exact(packet_cache_writes start post last bs arr tx msg fence first packet _ _
(path_mapped _ _ _ _ Mr To) Output Room (or_introl eq_refl) Ex Live).
Qed.

End ClearArea.
End Qz3bf6.

Module Qz3bf7.
Import Qz1c09 Qz21ab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import Qz459 Qz1ef9 Qz8b7 Qz3 Qz17c Qz2e04 Qz1e6f Qz2e03 Qz450 Qz318 Qz44f Qz23 Qz6ad Qze2e Qz927 Qz453 Qz18 Qz8e9 Qz382 Qz5d5 Qz5f7 Qz454 Qze1 Qz81 Qz11c8 Qz30d1 Qz30e0 Qz2fd9 Qz2fa9 Qz15f5 Qz308e Qz1d2a Qze3 Qz8e8 Qz5 Qz1e Qz44d Qz22e7 Qzab6.
Import Qz30e2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz21bc Qz1c09 Qz1f38 Qz21ab Qz8b7 Qz184e Qz1f4a Qz54 Qz22f1 Qz306c Qz3068 Qz30b6 Qz1981 Qz159.
Open Scope N_scope.


Import Qz30b7 Qz3218 Qz32fd Qz1f0a Qz182f Qzf0d Qzc08 Qz670 Qz8f2 Qzd52 Qz1659.

Import Qz3610 Qz30b8 Qz1c13 Qz218c Qzd65 Qz3217.

Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem root_deploy_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower (function_body guestFn_account_deployable)s msg packet ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->caller_table_links s ->creation_journal_names s log ->
creation_deploy_operand s bs tx msg fence first owns ->creation_placement s msg ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall stop:word 64,
runtime_tables_owning t bs tx msg fence first owns ->
owns packet (w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
process_cache_exit start s bs arr tx msg fence first packet ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet /\
(forall v q,live_cache t v q ->live_cache s v q).
Proof.
intros D start (site & ls & ret0 & At & Enter & _ & _ & _ & _ & Later) U P Run Time Sponge Links (J & _)
((key & extra & Name & Group & Query) & Cell) Placement Seed.
pose proof Seed as(_ & item & address & L & Place & Gaps & JGap & Empty & Rows & Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached Qz1e.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(wrapper_after_attempt_init start _ (proj1 M) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
assert(Origin:forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Init). }
pose proof Place as(_ & (hp & _ & _ & _ & _ & (Ws & _)) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ s C (proj2 ws_pointer_after_init) Path))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(attempt_table_bounds input ctxt s0 k st _ s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Init Path RM J)as(High & Order & _ & Before & After & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key (Cell key Name))as(Al & Low).
pose proof(owned_created_key s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1 & T2 & T3 & T4 & T5).
assert(Ob:deploy_getter_obs(function_body guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(paired_source_arena deploy_getter_obs start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)
M (Qz450.declaration_base _ _ _ D) U P Ob (reached_trans _ _ _ _ _ _ Wrapper Later) ltac:(lia))
as(top & fp & sp & (_ & Fp & Sp) & (_ & _ & B1 & B2 & _)).
intros stop Tables PacketOwned Span
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X s Seed)as(stamp & Pin).
pose proof(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp s Pin))as AtStart.
destruct(live_cache_unique s ws (fst stamp) world old AtStart Prior)as(Ew & Ei).
subst world old.
pose proof(deploy_bundle stamp X ws kb initialized_attempt_tail st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Init Path Work Before After U P Run Time Sp ltac:(lia) Sponge Order Name Key Ix Pin)
as Post.
split;[exact(proj1(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp t Post))|].
destruct Post as(_ & newer & ptr & group & (Placed & Prefix) & Loc & JGap' & _ & _ & _ & Eq & _).
subst newer.
pose proof(cache_owns t ws (fst stamp) kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj (proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique t v q ws (fst stamp) Z (proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/cache_ownership ws (fst stamp) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len),(w2n stop-w2n packet).
refine(conj _ (conj MsgGap(conj (or_introl PacketOwned)(conj _ (conj Work(conj Placed
(conj (proj1 Prefix)(conj Gap(conj _ (join_reservations t bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.

End ClearArea.
End Qz3bf7.

Module Qz3bf8.
Import Qz1c09 Qz21ab.
Import Qz304c.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd65 Qz8b7 Qz3 Qz1 Qz2e03 Qzd62 Qz44f Qz15bc Qz5d5 Qz673 Qz81 Qz3217 Qz304e Qz1d2a Qzf0d Qz5 Qz1e Qz1631 Qz22e7.
Import Qz304f Qz18 Qz23 Qz2ac.
Import Qz1e14 Qz17ea Qzcee Qzd14 Qz17e9 Qze3 Qz31e Qze1 Qz4a Qzd4 Qz1e62 Qz15bf Qz670 Qz159.
Import Qz3610 Qz2e04 Qz1e6f Qz308e.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.

Import Qz3bf7 Qz3218 Qz26ec.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first (base:word 64->N->Prop) en mid val packet stop:
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
creation_deploy_operand en bs tx msg fence first owns ->
creation_journal_names en log ->creation_placement en msg ->
wrapper_packet_origin start lower (function_body guestFn_account_deployable) en msg packet ->
reached Qz1e.entry_call start (function_body guestFn_account_deployable) en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
registered en ->caller_table_links en ->payment_bag en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
registered mid /\caller_table_links mid /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first /\
creation_cache mid bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start mid bs arr tx msg fence first packet /\
(forall v q,live_cache mid v q ->live_cache en v q).
Proof.
intros owns registered D start U P Nib Sponge Pl Floor Arr Included OperandSeed Journal Placement Origin Root Run Time Room Fit Init Links Bag Prior.
pose proof OperandSeed as((key & extra & Addr & Gr & Operand) & _).
set(wide:=fun b len=>owns b len \/extra b len).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Protect:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)
by(intros b len R;left;left;exact(Included _ _ R)).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
set(a:=(msg+n2w 16)%w).
assert(Offset:w2n a=w2n msg+16)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt packet);lia).
assert(Sub:forall x len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop x len ->wide x len)
by(intros x len [R|R];left;[left;now apply Included|now right]).
assert(Out:caller_table_links mid /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall q,q=a ->memory mid q=memory en q).
{ refine(payment_observed_links _ (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val
(fun q=>q=a) D U P Nib Sponge Pl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin) Root Run Time Room Sub ltac:(intros q ->;lia) _
(payment_deploy_setters _ (or_introl eq_refl) en lower bs tx msg fence first wide key (path_mapped _ _ _ _ M Root)
ltac:(apply Protect;left;left;left;auto) ltac:(apply Protect;left;right;auto) Addr Operand) (conj Gr (proj2 Init)) Links).
split.
- refine(creation_read_setters _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun q=>q=a) (or_introl eq_refl) (path_mapped _ _ _ _ M Root) Sub _ (ex_intro _ key(conj Addr Operand))).
intros q ->;exists fence,(w2n first-w2n fence);split;[apply Protect;right;auto|unfold contained_word;lia].
- intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Align & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros q ->;pose proof(Fits packet (w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
destruct Out as(Ln & (Wide & Reg) & _).
pose proof(runtime_subset mid bs tx msg fence first owns wide Wide (fun b len Own=>or_introl Own))as Tables.
split;[exact(conj Tables Reg)|]. split;[exact Ln|].
destruct Bag as(world & kb & X & Old).
destruct(root_deploy_cache input ctxt s0 k lower en mid val bs pl rows n bo arr tx log buf msg fence first world kb packet owns X
D Origin U P Run Time ltac:(lia) Links Journal OperandSeed Placement Old stop Tables
(or_intror(conj eq_refl eq_refl)) Fit Prior)as(Bundle & Result).
split;[exists world,kb,X;exact Bundle|exact Result].
Qed.

End ClearArea.
End Qz3bf8.

Module Qz3bf9.
Import Qz1c09 Qz21ab.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2fd0 Qz2ef Qz229a Qz2449 Qz8b7 Qzd4 Qz3 Qz1 Qz250d Qz1e6f Qz2e03 Qz2e06 Qz1b57 Qz19d2 Qz44f Qz23 Qzd52 Qze0 Qz18 Qz3b5 Qz3b7 Qz382 Qz2ac Qz5d5 Qz2022 Qz11fd Qz81 Qz30d2 Qz30e1 Qz30ba Qz2fd9 Qz2fa9 Qz15f5 Qz308e Qz30b5 Qz2e3e Qz1d2a Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz22e7.
Import Qz30e2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import Qz30b9 Qz30b8.
Theorem pinned_creation_prefix stamp input ctxt initial k lower (entry s:S) msg packet bs pl rows n bo arr tx log buf fence first owns world kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+59<=w2n tx ->w2n sponge_frontier<=w2n bs ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->
pinned_bundle stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->
pinned_bundle stamp s bs pl rows n bo arr tx log buf msg fence first world kb X.
Proof.
intros D start U P (site & l & v & Seen & Bound & _ & _ & _ & _ & Later) Msg
(((Storage & _) & Key) & Names & _ & _ & Place & _) Links BL LX Gap Sponge Path Cut Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached Qz1e.entry_call start message_wrapper(set_locals l(dec_clock site))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(wrapper_after_attempt_init start _ (proj1 Map) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Map Wrapper) Later)as M.
destruct(cleared_creation_prefix entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz19d2.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qz19d2.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz1b57.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(creation_key_data entry z bs tx msg fence first owns Data Dom Byte Key)as(key & extra & Field & Gr & Operand).
assert(Target:gas_cell entry msg 32=Word key)by(unfold gas_cell in *;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al & Low).
pose proof(owned_created_key z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:pinned_bundle stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(pinned_operand stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_ & item & address & L & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & RM & _) & _) & _).
pose proof(caller_table_links_data entry z Data Dom Byte Links)as W.
pose proof(receipt_lookup_indexes z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
destruct(W bs tx B T)as(Order & Fields & _).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(plain_call_none z marked _ _ Execute)as(pc & ls & sh & rv & fin & (args & Actual & Lookup & Tick) & Body & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock z))in *.
destruct(prelude_frame_tables z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te & Ke).
pose proof(creation_mark_bundle stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body
(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(resident_mark_created en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf & Keep & _).
pose proof(created_key_keep en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in *.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(plain_call_none m s _ _ Inc)as(b & ll & rt & value & last & Enter & Call & _ & ->).
pose proof Enter as(vs & Act & Look & _).
assert(Decl:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl Look)as(w & -> & Arg & ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as <-.
set(u:=set_locals ll(dec_clock m))in *.
assert(V:reached creation_body entry (function_body guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(prelude_frame_tables fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu & Ku).
pose proof(proj1(creation_journal_reached creation_body entry _ u log (proj1 M) ltac:(split;reflexivity) V Names))as J.
apply(pinned_frame stamp last (set_locals(locals m)last) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl).
exact(attempt_nonce_bundle stamp X world kb input ctxt initial k st u last key lower bs pl rows n bo arr tx log buf msg fence first value
D Init (reached_trans _ _ _ _ _ _ Route V) U P Mm Tu Arg (or_intror Ku) J Sponge Call Cut
(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
Import Qz54 Qz21ab Qz30b7 Qz3218 Qz3b80 Qz32fd Qz1f0a Qz182f Qzf0d Qzc08 Qz670 Qz8f2 Qzd52 Qz1659.

Import Qz3610 Qz30b8 Qz1c13 Qz218c Qzd65 Qz3217.


(* At the actual process_message binding the prefix has kept the same
   cache instance, even though its account rows may have changed. *)
Theorem creation_prefix_caches input ctxt initial k lower (entry s call:S) msg packet bs pl rows n bo arr tx log buf fence first owns (stop:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+59<=w2n tx ->w2n sponge_frontier<=w2n bs ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->
state_frame call=state_frame s ->
payment_bag entry bs pl rows n bo arr tx log buf msg fence first ->
runtime_tables_owning call bs tx msg fence first owns ->
owns packet (w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
process_cache_exit start entry bs arr tx msg fence first packet ->
payment_bag call bs pl rows n bo arr tx log buf msg fence first /\
creation_cache call bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start call bs arr tx msg fence first packet /\
(forall v q,live_cache call v q ->live_cache entry v q).
Proof.
intros D start U P Origin Name Seed Links BL LX Limit Sponge Path Time E
(ws & kb & X & Old) Tables PacketOwned Span
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X entry Old)as(stamp & Pin).
pose proof(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp entry Pin))as AtStart.
destruct(live_cache_unique entry ws (fst stamp) world old AtStart Prior)as(Ew & Ei).
subst world old.
pose proof(pinned_creation_prefix stamp input ctxt initial k lower entry s msg packet bs pl rows n bo arr tx log buf fence first owns ws kb X
D U P Origin Name Seed Links BL LX Limit Sponge Path Time Pin)as Moved.
pose proof(pinned_frame stamp s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Moved)as Post.
split;[exists ws,kb,X;exact(proj1(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp call Post))|].
destruct Post as(_ & newer & ptr & group & (Placed & Prefix) & Loc & JGap' & _ & _ & _ & Eq & _).
subst newer.
pose proof(cache_owns call ws (fst stamp) kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj (proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique call v q ws (fst stamp) Z (proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/cache_ownership ws (fst stamp) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len),(w2n stop-w2n packet).
refine(conj _ (conj MsgGap(conj (or_introl PacketOwned)(conj _ (conj OldWork(conj Placed
(conj (proj1 Prefix)(conj Gap(conj _ (join_reservations call bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.

End ClearArea.
End Qz3bf9.

Module Qz3bfa.
Import Qz26ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import HostMemory.
Import Qz1ef9 Qz229a Qz8b7 Qz3 Qz17c Qz1 Qz44f Qz23 Qz6ad Qzd52 Qze2e Qz927 Qz18 Qz8e9 Qz382 Qz5d5 Qze1 Qz81 Qz11c8 Qz2fd9 Qz3624 Qz15f5 Qz308e Qz1d2a Qze3 Qz8e8 Qzf0d Qz5 Qz1e Qz8f2 Qz22e7 Qzab6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz30b7 Qz3218 Qz32fd Qz1f0a Qz182f Qzf0d Qzc08 Qz670 Qz8f2 Qzd52 Qz1659.

Import Qz3610 Qz30b8 Qz1c13 Qz218c Qzd65 Qz3217.

Import Qz21ab.
Import Qz1c09.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem creation_pre_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first key packet (stop:word 64) owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower (function_body guestFn_get_pre_state_account)s msg packet ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+59<=w2n tx ->caller_table_links s ->
created_key s bs tx msg fence first key ->has_word s(strlit "addr")key ->
runtime_tables_owning t bs tx msg fence first owns ->
owns packet (w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
payment_bag s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet /\
payment_bag t bs pl rows n bo arr tx log buf msg fence first /\
(forall w q,live_cache t w q ->live_cache s w q).
Proof.
intros D start (site & ls & ret0 & At & Enter & _ & _ & _ & _ & Later) U P Run Time Before After Sponge KeyGap Links Key Name Tables PacketOwned Span
(ws & kb & X & _ & item & address & L & Place & Loc & JGap' & Empty & Rows & Sep)
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(live_cache_unique s ws item world old (proj1(proj2 Place)) Prior)as(Ew & Ei).
subst world old.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached Qz1e.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(wrapper_after_attempt_init start _ (proj1 M) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
assert(Origin:forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Init). }
pose proof Place as(_ & (hp & _ & _ & _ & _ & (Ws & _)) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ s C (proj2 ws_pointer_after_init) Path))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first RM Links KeyGap)as Ix.
destruct(created_key_reads s bs tx msg fence first key Key (proj2(proj2 Ix)))as(Tx & Bl).
destruct(pre_getter_rows_placed input ctxt s0 k lower initialized_attempt_tail st s t bs pl rows n bo arr tx first log
(n2w 0) address (BuilderKeyBuffer buf) msg fence first (w2n tx) L key ret ws item kb D Origin M Init Path U P
(conj Place Rows) Before After Sponge Work Tx Bl Name Run Time)as(PlaceT & RowsT).
assert(Bag:payment_bag t bs pl rows n bo arr tx log buf msg fence first).
{ exists ws,kb,(fun _ _=>False);split.
- exact(runtime_subset t bs tx msg fence first _ owns Tables (fun _ _ bad=>False_rect _ bad)).
- exists item,address,L;refine(conj PlaceT(conj Loc(conj JGap'(conj _ (conj RowsT _))))).
+ intros b len Bad;contradiction.
+ intros q I b len c width [Bad|Zone] Seg;[contradiction|exact(Sep q I b len c width (or_intror Zone) Seg)]. }
destruct PlaceT as(Placed & Prefix).
pose proof(cache_owns t ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix)as Current.
split.
- exists ws,item;exact(conj Loc(conj Placed(conj (proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ split;[exact Bag|];intros w q Q.
destruct(live_cache_unique t w q ws item Q (proj1 Prefix))as(-> & ->);exact Prior. }
exists ws,item,(fun b len=>owns b len \/cache_ownership ws item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len),(w2n stop-w2n packet).
refine(conj _ (conj MsgGap(conj (or_introl PacketOwned)(conj _ (conj OldWork(conj Placed
(conj (proj1 Prefix)(conj Gap(conj _ (join_reservations t bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.

End ClearArea.
End Qz3bfa.

Module Qz3bfb.
Import Qz3619.
Import Qzd52.
Import Qz2348 Qz3217 Qz30e2 Qz22e9 Qz308e Qz1ba.
Import Qz3b8a.
Import Qz3b85.
Import Qz3b89 Qz1e6f.

Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3b87 Qz3b82 Qz3b80 Qz3218.
Import HostMemory.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3304 Qz3329 Qz473 Qz3dc Qz3b94 Qz670 Qzde.
Import Qz3b95 Qz3626 Qz2e38 Qz2e39 Qz2e2f Qz2025 Qz4a Qzd4 Qz26ba Qz17c.
Import Qz360e.

Section Creation.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Example after_read_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)after_creation_read)storage_globals=true.
Proof. vm_compute;reflexivity. Qed.


(* The fee suffix changes the child gas words, but keeps its message
   pointer and every word below the old heap cursor. *)
Import Qz1c09 Qz21ab.
Lemma creation_read_suffix raised(s t:S)child ret:
frame_record child ->mapped s ->active_child s child ->
evaluate(after_creation_read,s)=(preparation_outcome raised ret,t) ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
owns(n2w 88)(w2n bs+80-88) ->
live_child_cache s ->transfer_fields s msg tx fence child owns ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owns fence(w2n first-w2n fence) ->nonce_fee tx log fence s ->
caller_table_links s ->payment_bag s bs pl rows n bo arr tx log buf msg fence first ->
(forall v q,live_cache t v q ->live_cache s v q) /\
(live_child_cache t /\transfer_fields t msg tx fence child owns) /\
nonce_fee tx log fence t /\caller_table_links t /\payment_bag t bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell t msg i=gas_cell s msg i) /\
forall a,creation_band tx log owns a ->memory t a=memory s a.
Proof.
intros Fr M Ev Run Owned Room Prefix ((Group & Cat) & Cold & Cache) (Rows & Link & Src & Dst) BL LX Fence Fees Links (w & kb & X & Bundle).
pose proof Group as(hp & os & fs & warm & H & A & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
set(Q:=fun x:S=>heap_ptr_at x hp /\memaddrs x=memaddrs s /\be x=be s /\
gas_cell x child 112=Word msg /\forall a,w2n a+8<=w2n hp ->memory x a=memory s a).
assert(End:Q t).
{ refine(creation_after_read Q child Fr _ _ _ raised s t ret M (conj _ Ev) Run).
- intros x y _ E D B (P & Dom & Byte & Child & K).
unfold Q,heap_ptr_at,gas_cell;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x),D,B.
exact(conj P(conj Dom(conj Byte(conj Child K)))).
- intros x (P & _);exists hp;auto.
- intros x y h _ [P S0 Al Span Bs Ts D B L] _ _ Cells (P' & Dom & Byte & Child & K).
unfold heap_ptr_at in P,P';rewrite P in P';injection P' as ->.
refine(conj S0(conj(eq_trans D Dom)(conj(eq_trans B Byte)(conj _ _)))).
+ unfold gas_cell;rewrite(Cells _ (message_outside_fee_words child Fr));exact Child.
+ intros a I;exact(eq_trans(L a I)(K a I)).
- exact(conj H(conj eq_refl(conj eq_refl(conj Link(fun a _=>eq_refl))))). }
destruct End as(P & D & B & L & Keep).
assert(Keys:forall k,List.In k storage_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 5) after_creation_read
(proj1(forallb_forall _ _)after_read_keys k I) s t _ (proj1 M) Run). }
assert(F:table_heap_frame s t hp hp).
{ constructor;try assumption;[exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto]. }
split.
{ intros v q Q0.
destruct Cold as(world & item & _ & Place & Before & _).
pose proof(Fits _ _ Prefix)as(_ & _ & Size);change(w2n(n2w 88:word 64))with 88 in Size.
destruct(live_placed_at_open s t bs hp hp world item F ltac:(lia)
(Keys (strlit "ws") ltac:(cbn;tauto)) Before Place)as(Z & _).
destruct(live_cache_unique t v q world item Q0 Z)as(-> & ->);exact Before. }
split.
2:{ split;[exact(Qz362c.fee_rows_growth s t bs tx log msg fence first owns hp hp Group Fence F LX (Keys _ (or_introl eq_refl)) Fees)|].
split;[exact(payment_runtime_frame s t bs tx msg fence first owns hp hp Group F Links)|].
split.
- exists w,kb,X;exact(ordinary_world_bundle s t hp hp bs pl rows n bo arr tx log buf msg fence first w kb X
H P A (conj(N.le_refl _)Max) D B Keys BL LX (fun a _=>Keep a) Bundle).
- split.
+ intros i Fit;pose proof(Fits _ _ Owned);unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia.
+ intros a (_ & Hi & _);apply Keep;destruct Group as(_ & _ & _ & _ & _ & _ & _ & _ & BT & FM & _);pose proof(Fits _ _ Owned);lia. }
split.
- split.
+ refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M (conj Group Cat) Owned Room F _ _).
all:exact(full_globals_sound _ _ (preserves_key_sound _ 5) after_creation_read
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run).
+ exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet F
(Keys (strlit "ws") ltac:(cbn;tauto)) Cold Cache).
- refine(conj(commit_rows_heap_frame s t bs tx msg fence first owns hp hp Group Prefix F Rows)(conj L _)).
pose proof(Fits _ _ Owned).
destruct Src as(a & Sa & Qa);destruct Dst as(b & Db & Qb).
split;[exists a;split;[|exact Qa]|exists b;split;[|exact Qb]];unfold gas_cell;rewrite Keep;
[exact Sa|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|exact Db|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia].
Qed.
End Creation.

End ClearArea.
End Qz3bfb.

Module Qz3bfc.
Import Qz3619.
Import Qz304c.
Import Qz2fac Qz1b65 Qz2e5 Qz60b.
Import Qz2e04.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qze50 Qz8b1 Qz23 Qze0 Qz18 Qz3b5 Qz1da Qz3b7 Qz36d Qz8af Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz361c Qz3323 Qz2348 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz1d2a Qz1dc1 Qz3b4 Qze3 Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Import Qz3051.
Import Qze17 Qz2e39 Qz304e Qz304f Qz1631 Qz44f Qzd65 Qzd62 Qz8b7 Qz184 Qz2e0f Qzf0d Qz670 Qz2faa Qz3620 Qz3621 Qzf0c Qz1dc2 Qz361f Qz4a Qz2e3b Qz172e Qz2e1e Qzd08 Qz60f Qz1e68 Qz2e2f Qz361e Qz1e6f.
Import Qz3bfa Qz2fa9 Qz3b8a Qz3b85 Qz3217 Qzd52 Qzde Qz673 Qz621 Qz8f2.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account).
Import Qz1c09.
Theorem creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (depth x fin:S) value key frame cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+59<=w2n tx ->
wrapper_packet_origin start lower pre x msg packet ->
reached Qz1e.entry_call start depth_prepare depth ->
reached depth_prepare depth pre x ->scratch_order cap(globals depth) ->
cap<=w2n(frame+n2w 112)%w ->frame_record frame ->
evaluate(pre,x)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word x(strlit "addr")key ->owned_query 20 owns key ->aligned 3 key ->w2n msg+176<=w2n key ->
caller_table_links x ->payment_bag x bs pl rows n bo arr tx log buf msg fence first ->
live x ->transfer_fields x msg tx fence frame owns ->
(forall w q,live_cache fin w q ->live_cache x w q) /\
(live fin /\transfer_fields fin msg tx fence frame owns) /\
caller_table_links fin /\payment_bag fin bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell fin msg i=gas_cell x msg i) /\
forall a,creation_band tx log owns a ->memory fin a=memory x a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd O RootDepth At Order Cap Rec Read Cut Room Span Sub
Name Query Al Low W Bag (R & Cold & Cache) (Q & Link & Src & Dst).
pose proof(reached_trans _ _ _ _ _ _ RootDepth At)as ToRead.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & A & Max & BT & TF & FM & MF & _).
set(watch:=fun a=>Qz670.contained_word msg 176 a \/creation_band tx log owns a).
assert(Range:forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet).
{ intros a [[Lo Hi]|(Lo & Hi & _)];lia. }
assert(Inside:forall a,contained_word msg 176 a ->contained_word fence (w2n first-w2n fence) a).
{ intros a [Lo Hi];unfold contained_word;lia. }
assert(Slab:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Save:forall a,watch a ->exists b len,owns b len /\contained_word b len a).
{ intros a [A0|(_ & _ & SeenWord)];[exists fence,(w2n first-w2n fence);exact(conj Slab(Inside a A0))|exact SeenWord]. }
pose proof(registered_account_read_updates _ (or_intror eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value key
D U P Nib Sponge Bl Arr Floor O ToRead Read ltac:(lia) Room Range Sub
Save Name Query)as Updates.
destruct(payment_observed_links _ (or_intror(or_intror eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value watch
D U P Nib Sponge Bl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D O) ToRead Read ltac:(lia) Room Sub (fun a A=>proj2(Range a A)) Updates
(payment_deploy_setters _ (or_intror(or_intror eq_refl)) x lower bs tx msg fence first owns key (path_mapped _ _ _ _ M ToRead)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Name Query) R W)as(Wf & Rf & Kf).

destruct(creation_pre_cache input ctxt s0 k lower x fin value bs pl rows n bo arr tx log buf msg fence first key packet stop owns
D O U P Read Cut BL LX ltac:(lia) KeyEnd W
(owned_created_key x bs tx msg fence first owns key (proj1 R) Al Low Query) Name
(proj1 Rf) (Sub _ _ (or_intror(conj eq_refl eq_refl))) Span Bag Cache)as(Cf & Pf & BagF & Back).
split;[exact Back|].
assert(MsgKeep:forall i,i+8<=176 ->gas_cell fin msg i=gas_cell x msg i).
{ intros i Fit;unfold gas_cell;apply Kf;left;unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
split;[|exact(conj Wf(conj BagF (conj MsgKeep(fun a W0=>Kf a (or_intror W0)))))].
split;[exact(conj Rf(conj Cf Pf))|].
split.
{ exact(proj1(regular_account_read _ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value
(or_intror(or_intror eq_refl)) ProofBatch0119.Qz2e0f.pre_getter_checked D U P Nib Sponge Bl O ToRead Read ltac:(lia) Room
(fun a A=>proj2(Range a A)) Sub (ex_intro _ key(conj Name Query)) Updates R Q)). }

split.
- assert(Hi:scratchStart<=w2n(frame+n2w 112)%w).
{ destruct Rec as(F & Top & _);change(w2n frame+280<=2965299200)in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold gas_cell;rewrite(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key (frame+n2w 112)%w cap
D U P Nib Sponge Bl Arr Floor O RootDepth At Order Cap Hi Read Cut Room Sub Name Query R);exact Link.
- destruct Src as(a & Sa & Qa);destruct Dst as(b & Db & Qb);split.
+ exists a;split;[rewrite MsgKeep by lia;exact Sa|exact Qa].
+ exists b;split;[rewrite MsgKeep by lia;exact Db|exact Qb].
Qed.

End ClearArea.
End Qz3bfc.

Module Qz3bfd.
Import Qz3619.
Import Qz304c.
Import Qz2fac Qz1b65 Qz2e5 Qz60b.
Import Qz2e04.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qze50 Qz8b1 Qz23 Qze0 Qz18 Qz3b5 Qz1da Qz3b7 Qz36d Qz8af Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz361c Qz3323 Qz2348 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz1d2a Qz1dc1 Qz3b4 Qze3 Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Import Qz3051.
Import Qze17 Qz2e39 Qz304e Qz304f Qz1631 Qz44f Qzd65 Qzd62 Qz8b7 Qz184 Qz2e0f Qzf0d Qz670 Qz2faa Qz3620 Qz3621 Qzf0c Qz1dc2 Qz361f Qz4a Qz2e3b Qz172e Qz2e1e Qzd08 Qz60f Qz1e68 Qz2e2f Qz361e Qz1e6f.
Import Qz3bfa Qz2fa9 Qz3b8a Qz3b85 Qz3217 Qzd52 Qzde Qz673 Qz621 Qz8f2.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account).
Import Qz3b95 Qz3bfb Qz3bfc Qz30ba Qz2e38 Qz331c Qz17c Qz1da Qz3b80.
Import Qz3626.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.

(* Separate the two possible writers so the fee proof can use the
   globals observed across the whole suffix. *)
Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->state_frame v=state_frame u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->active_child u child ->
evaluate(after_creation_read,u)=(preparation_outcome raised rv,v) ->P v.

Theorem creation_dispatch_entry raised(s t:T) msg key ret:
mapped s ->active_child s child ->leaf_table_slot s child 112 msg ->
gas_cell s msg 24=Word(n2w 0) ->gas_cell s msg 32=Word key ->
evaluate(dispatch_body,s)=(preparation_outcome raised ret,t) ->P s ->
(forall en fin v,reached dispatch_body s (function_body guestFn_get_pre_state_account) en ->
state_frame en=state_frame s ->has_word en(strlit "addr")key ->evaluate(function_body guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
destruct(finished_creation_preparation raised _ _ s t child msg ret (reached_root _ _) Ev Link Zero Run)
as(arm & end1 & To & Name & Fa & Fend & Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:gas_cell arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>gas_cell x msg 32)Fa)Key)).
destruct(finished_creation_read raised _ _ arm end1 msg key ret To (proj1 Ma) Name Ka Body)
as(en & fin & v & post & last & At & Addr & EnFrame & Ex & Post & Pf & Tail & Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(mapped_preserved _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(mapped_preserved _ _ _ _ Tail Mp)as Ml.
assert(Active:active_child post child).
{ unfold active_child in *.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(full_globals_sound _ _ (@checked_keys_sound HostMemory.HostMemory _) _ pre_keeps_active en fin _ (proj1 Me) Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa)) Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf (Read en fin v At (eq_trans EnFrame Fa) Addr Ex (Frame s en M (eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml (eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
Import Qz360e Qz362f.

Import Qz1c09.
Theorem creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (depth finish:S) raised v frame cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+59<=w2n tx ->
wrapper_packet_origin start lower depth_prepare depth msg packet ->
reached Qz1e.entry_call start depth_prepare depth ->scratch_order cap(globals depth) ->
cap<=w2n(frame+n2w 112)%w ->frame_record frame ->
evaluate(depth_prepare,depth)=(preparation_outcome raised v,finish) ->lower<=clock finish ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
active_child depth frame ->gas_cell depth msg 8=Word fence ->gas_cell depth fence 152=Word(n2w 0) ->
gas_cell depth msg 24=Word(n2w 0) ->creation_placement depth msg ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->nonce_fee tx log fence depth ->
caller_table_links depth ->payment_bag depth bs pl rows n bo arr tx log buf msg fence first ->
live depth ->transfer_fields depth msg tx fence frame owns ->
(forall w q,live_cache finish w q ->live_cache depth w q) /\
(live finish /\transfer_fields finish msg tx fence frame owns) /\
nonce_fee tx log fence finish /\caller_table_links finish /\payment_bag finish bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell finish msg i=gas_cell depth msg i) /\
forall a,creation_band tx log owns a ->memory finish a=memory depth a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Origin Root Order Cap Rec Body Time Room Span Sub
Active Env Empty Zero Place BK KL Fees Links Bag Live Fields.
pose proof Fields as(_ & Link & _ & key & Addr & Query).
destruct(Place key Addr)as(Al & Low).
pose proof(path_mapped _ _ _ _ M Root)as Md.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
set(G:=fun s=>(forall w q,live_cache s w q ->live_cache depth w q) /\
(live s /\transfer_fields s msg tx fence frame owns) /\
nonce_fee tx log fence s /\caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first /\
(forall i,i+8<=176 ->gas_cell s msg i=gas_cell depth msg i) /\
forall a,creation_band tx log owns a ->memory s a=memory depth a).
assert(Exit:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E (Back & (L & F) & Fee & C & (w & kb & X & Bundle) & Keep & Band);split.
{ intros vv q Z;apply Back;exact(live_cache_same b a vv q Z
(f_equal memory_globals (eq_sym E))(f_equal memaddrs (eq_sym E))(f_equal be (eq_sym E))). }
split.
2:{ split;[exact(nonce_fee_frame _ _ _ a b E Fee)|].
split;[exact(caller_table_links_frame a b E C)|split].
- exists w,kb,X;exact(store_bundle_frame a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Bundle).
- split;intros i Fit;unfold gas_cell;rewrite(f_equal (@memory _ _) E:memory b=memory a);[exact(Keep i Fit)|exact(Band i Fit)]. }
split.
- exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a b E L).
- exact(transfer_fields_same a b bs tx msg fence first frame owns owns (proj1(proj1 L)) Prefix
(f_equal (@memory_globals HostMemory.HostMemory)E) (f_equal (@memaddrs 64 HostMemory.HostMemory)E)
(f_equal (@be 64 HostMemory.HostMemory)E) F). }
destruct(empty_depth_finished_dispatch raised depth finish frame msg fence v (proj1 Md) Active
(scalar_frame_access depth frame 112 Md Rec ltac:(lia) eq_refl) Link Env Empty Body)
as(dispatch & ended & rv & ToBody & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md ToBody)as Ms.
apply(Exit ended finish End).
refine(creation_dispatch_entry G frame (fun u t _=>Exit u t) _ raised dispatch ended msg key rv Ms _ _ _ _ Eval
(Exit depth dispatch Frame (conj (fun _ _ Z=>Z)(conj(conj Live Fields)(conj Fees(conj Links(conj Bag (conj (fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))) _).
- intros flag fa fb result MapA (Back & (L & F) & Fee & C & B & Words & Band) Act RunA.
destruct(creation_read_suffix start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
flag fa fb frame result Rec MapA Act RunA Owned Room Prefix L F BL LX ltac:(apply Sub;left;right;auto) Fee C B)as(Rev & Next & Ft & Ct & Bt & Kept & ReadBand).
split;[exact(fun w q Z=>Back w q (Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj (fun i Hi=>eq_trans (Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans (ReadBand i Hi) (Band i Hi))))))).
- exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Frame) Active).
- exact(conj(scalar_frame_access dispatch frame 112 Ms Rec ltac:(lia) eq_refl)
(eq_trans(f_equal(fun x=>gas_cell x frame 112)Frame)Link)).
- exact(eq_trans(f_equal(fun x=>gas_cell x msg 24)Frame)Zero).
- exact(eq_trans(f_equal(fun x=>gas_cell x msg 32)Frame)Addr).
- intros x fin value Earlier Same Name Read (Back & (L & F) & Fee & C & B & Words & Band).
pose proof(reached_trans _ _ _ _ _ _ ToBody Earlier)as At.
pose proof(reached_return_time _ _ _ _ At)as Cut;rewrite Body,Read in Cut;cbn[snd]in Cut.
assert(Source:wrapper_packet_origin start lower pre x msg packet).
{ destruct Origin as(o & l & ret & V & E & Ex & C0 & N & Hp & Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 At))))))). }
pose proof(creation_read_fee pre (or_intror(or_intror eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value key
D U P Nib Sponge Bl Arr Floor (Qz304c.wrapper_under_output input ctxt s0 k lower pre x msg packet D Source)
(reached_trans _ _ _ _ _ _ Root At) Room Sub BK KL LX Name Query (proj1 L) Read ltac:(lia) Fee)as Ft.
destruct(creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key frame cap
D M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Source Root At Order Cap Rec Read ltac:(lia) Room Span Sub Name Query Al Low
C B L F)as(Rev & Next & Ct & Bt & Kept & ReadBand).
split;[exact(fun w q Z=>Back w q (Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj (fun i Hi=>eq_trans (Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans (ReadBand i Hi) (Band i Hi))))))).
Qed.

End ClearArea.
End Qz3bfd.

Module Qz3bfe.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd65 Qzd4 Qz1e6f Qze48 Qz1471 Qz158 Qz1664 Qz184e Qzd52 Qz1524 Qzdcb Qz1551 Qz184 Qzc0c Qz1683 Qze97 Qz1844 Qzc08 Qz6a5 Qzd60 Qz8c5 Qz1e5d.
Import Ast HostMemory.
Import SourceSemantics.
Import Qz30e3 Qz306b Qz3217 Qz18b3 Qz1fe6 Qz1ecd Qz1f3e Qz5d5 Qz6f5 Qz81 Qz1da Qz1e Qze3 Qz2e5 Qz673 Qzf0d Qz2e04 Qz1765 Qz34f2 Qz22e9 Qz670.

Open Scope N_scope.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3631 Qz3bed Qz35aa Qz3632 Qz31b3 Qz18 Qze1 Qz1dc1 Qz3b8a Qz3b85 Qz3bec Qz2c04 Qz2c1c Qz35ad Qz3218 Qz8b1 Qzf0c Qz3b9 Qz8f2 Qz34f2 Qz22e7 Qz10d5 Qz4f Qz30eb Qz30ae.

Theorem creation_reservation input ctxt s0 k cut (entry after head finish:S) rv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->
unpaired_releases_from Qz1e.entry_call start cut ->saved_pair_words Qz1e.entry_call start cut ->
payment_seeds start cut ->evaluate(driver,head)=(Some(panSem.Return rv),finish) ->cut<=clock finish ->
w2n msg+176<=w2n packet ->
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names head log ->
message_warm_order entry msg ->
(forall a,contained_word msg 176 a ->memory after a=memory entry a) ->
creation_placement after msg ->transfer_fields after msg tx fence child owns ->
live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head ->
ordinary_range_roots start (cut+1) ->ordinary_range_debits start (cut+1) ->
fee_links tx log head ->untouched_storage head tx fence ->
(forall i,List.In i [24;32;152;160] ->gas_cell head msg i=gas_cell after msg i) ->
history_read_limit head dir (w2n tx) ->cache_read_layout head dir ->
active_child head child ->gas_cell head child 112=Word msg ->child_message_links head child msg ->
gas_cell head child 16=Word(n2w 0) ->
ordinary_reservation_inputs cut bo arr pl rows n bs msg tx log buf dir fence first start head.
Proof.
intros D start At U P Seeds Run Paid End Base BL LX Names Warm Keep Placement Fields
((Tables & _) & Cold & _) Roots Debits (Links & Journal) Storage Words Limit Cache Active Handle Child Height.
destruct(Seeds cut (N.le_refl _))as(Setters & Auth & Transfers & _).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
pose proof(returning_head_ticks head finish rv (path_code Qz1e.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ At) Run)as Ticks.
destruct(creation_launch_words entry after head bs tx msg fence first owns
ltac:(pose proof(w2n_lt packet);lia) Warm Keep Words Placement (proj2(proj2(proj2 Fields))) Tables)
as(Order & Place & key & Name & Query & Owned).
assert(Low:w2n bs<=w2n heap_limit).
{ destruct Tables as(hp & _ & _ & _ & _ & _ & Bound & Before & After & Fm & Mf & Top & _);lia. }
pose proof(untouched_payment_bag head bs pl rows n bo arr tx log buf msg fence first Base
(block_key_above_record bs Low) LX Names Storage Journal Cold)as Bag.
refine(conj Limit(conj Order(conj (caller_table_links_frame head (initial_frames head) eq_refl Links)
(conj Cache(conj _ (conj _ (conj _ (conj Roots Debits)))))))).
- intros ev E;unfold active_child in E,Active;rewrite Active in E;injection E as <-.
split;[exact Handle|split;[exact Child|unfold cell_nat;rewrite Height;reflexivity]].
- right;split;[exact Place|exists key,owns;exact(conj Name(conj Owned Query))].
- destruct Bag as(world & kb & X & Bundle).
refine(protected_initial_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D At Up Sp (Qz308c.setter_tables_next _ _ Setters) Auth (timed_transfer_sites_up start cut (cut+1) ltac:(lia) Transfers) ltac:(lia) _).
intros Root Fields2;exact(root_bundle_head head bs pl rows n bo arr tx log buf msg fence first world kb X BL LX Root Fields2 Bundle).
Qed.

End ClearArea.
End Qz3bfe.

Module Qz3bff.
Import Qz3619.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd65 Qzd4 Qz1e6f Qze48 Qz1471 Qz158 Qz1664 Qz184e Qzd52 Qz1524 Qzdcb Qz1551 Qz184 Qzc0c Qz1683 Qze97 Qz1844 Qzc08 Qz6a5 Qzd60 Qz8c5 Qz1e5d.
Import Ast HostMemory.
Import SourceSemantics.
Import Qz30e3 Qz306b Qz3217 Qz18b3 Qz1fe6 Qz1ecd Qz1f3e Qz5d5 Qz6f5 Qz81 Qz1da Qz1e Qze3 Qz2e5 Qz673 Qzf0d Qz2e04 Qz1765 Qz34f2 Qz22e9 Qz670.
Open Scope N_scope.
Import Qz3b80.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3631 Qz3bed Qz35aa Qz3632 Qz31b3 Qz18 Qze1 Qz1dc1 Qz3b8a Qz3b85 Qz3bec Qz2c04 Qz2c1c Qz35ad Qz3218 Qz8b1 Qzf0c Qz3b9 Qz8f2 Qz34f2 Qz22e7 Qz10d5 Qz4f.


Import Qz3bfe Qz3b4 Qz1759 Qz175d Qz1dc0 Qz1dc7 Qze01 Qz36d Qz3b95.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qz360e.
Import Qz1c09.
Definition creation_prepared (after:S) msg tx log fence frame wide (post:S):=
nonce_fee tx log fence post /\transfer_fields post msg tx fence frame wide /\
(forall i,i+8<=176 ->gas_cell post msg i=gas_cell after msg i) /\
(forall w q,live_cache post w q ->live_cache after w q) /\
forall a,creation_band tx log wide a ->memory post a=memory after a.
Section Sites.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
(* Preparation and its rollback are internal. Only active driver sites remain. *)
Definition replay_sites_for (ready:S->Prop) msg tx log buf dir floor fence first packet stop owns (after last:S) (frame:word 64):=
let live:=Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live post ->ready post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->~settled_root_entry head ->~matched_empty_root head ->
ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start head).

Definition child_replay_sites:=replay_sites_for (fun _=>True).
End Sites.
Section Replay.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(Qz3b85.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_facts:=
forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
fee_links tx log head /\untouched_storage head tx fence /\
(forall i,List.In i [24;32;152;160] ->gas_cell head msg i=gas_cell after msg i) /\
(~settled_root_entry head ->~matched_empty_root head ->
history_read_limit head dir (w2n tx) /\cache_read_layout head dir /\
active_child head frame /\gas_cell head frame 112=Word msg /\child_message_links head frame msg /\
gas_cell head frame 16=Word(n2w 0)).

Theorem creation_replay_from_heads input ctxt s0 k (entry:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1e.entry_call start process_child_tail after ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
payment_seeds start lower ->ordinary_range_roots start (lower+1) ->ordinary_range_debits start (lower+1) ->
w2n msg+176<=w2n packet ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall p s,reached process_child_tail after p s ->creation_journal_names s log) ->
message_warm_order entry msg ->
(forall a,contained_word msg 176 a ->memory after a=memory entry a) ->
creation_placement after msg ->transfer_fields after msg tx fence frame wide ->
creation_launch_facts ->
replay_sites_for start lower bo arr pl rows n bs ws (creation_prepared after msg tx log fence frame wide) msg tx log buf dir floor fence first packet stop wide after last frame /\
(forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
settled_root_entry head \/matched_empty_root head ->
fee_links tx log head /\untouched_storage head tx fence /\gas_cell head msg 32=gas_cell after msg 32).
Proof.
intros D Init Root U P Seeds Roots Debits Room Base BL LX Names Order Keep Place Fields Facts.
split;intros post ToPost Body Active Lp Ready head finish out Visit Run Cut Live.
all:destruct(Facts post ToPost Body Active Lp Ready head finish out Visit Run Cut Live)as(Fee & Untouched & Words & More).
2:{ intro Short;exact(conj Fee(conj Untouched(Words 32 ltac:(cbn;auto)))). }
intros NS NM;destruct(More NS NM)as(Limit & Cache & Ev & Handle & Link & Height).
pose proof(reached_trans _ _ _ _ _ _ ToPost Visit)as ToHead.
pose proof(creation_reservation input ctxt s0 k lower entry after head finish out bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide frame D)as Step.
rewrite <-Init in Step.
exact(Step (reached_trans _ _ _ _ _ _ Root ToHead) U P Seeds Run Cut Room Base BL LX (Names _ _ ToHead)
Order Keep Place Fields Live Roots Debits Fee Untouched Words Limit Cache Ev Handle Link Height).
Qed.
End Replay.

End ClearArea.
End Qz3bff.
