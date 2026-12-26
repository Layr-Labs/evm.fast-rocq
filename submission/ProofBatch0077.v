From Candidate Require Import ProofBatch0047 ProofBatch0069 ProofBatch0053 ProofBatch0009 ProofBatch0034 ProofBatch0067 ProofBatch0057 ProofBatch0051 ProofBatch0068 ProofBatch0044 ProofBatch0043 ProofBatch0052 ProofBatch0013 ProofBatch0054 ProofBatch0000 ProofBatch0055 ProofBatch0015 ProofBatch0014 ProofBatch0030 ProofBatch0066 ProofBatch0004 ProofBatch0063 ProofBatch0023 ProofBatch0005 ProofBatch0073 ProofBatch0018 ProofBatch0045 ProofBatch0046 ProofBatch0070 ProofBatch0076 ProofBatch0021 ProofBatch0042 ProofBatch0006 ProofBatch0001 ProofBatch0024 ProofBatch0036 ProofBatch0064 ProofBatch0012 ProofBatch0071 ProofBatch0037 ProofBatch0026 ProofBatch0059 ProofBatch0022 ProofBatch0008 ProofBatch0016 ProofBatch0011 ProofBatch0039 ProofBatch0025 ProofBatch0075 ProofBatch0027 ProofBatch0007 ProofBatch0019 ProofBatch0056 ProofBatch0003 ProofBatch0040 ProofBatch0035 ProofBatch0062 ProofBatch0020 ProofBatch0038 ProofBatch0048 ProofBatch0049 ProofBatch0058 ProofBatch0061 ProofBatch0041 ProofBatch0074 ProofBatch0010 ProofBatch0033 ProofBatch0029 ProofBatch0050 ProofBatch0072 ProofBatch0065 ProofBatch0031 ProofBatch0028 ProofBatch0032 ProofBatch0060.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.pancake.semantics Require pan_commonProps panSem panProps.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.

Module Qz1900.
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
Import Qz176f Qz1210.
Import Qzd8d.
Import Qz1770.
Theorem catalog_warm_rows_after_peer_set {F}(s t:state 64 F)hp top dir parts records zones more rs zs msg:
catalog_directory s hp dir parts records zones ->directory_growth hp parts records zones more rs zs ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->catalog_warm_rows s hp parts records zones msg ->
(forall a,contained_word msg 176 a ->memory t a=memory s a) ->
(forall warm,List.Forall2(represents_block_row s msg)message_access_rows warm ->(forall r,List.In r warm ->reusable_instance_ready s hp r) ->forall r,List.In r warm ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
catalog_warm_rows t top more rs zs msg.
Proof.
intros Dir Step Grow Dom Byte (Msg & warm & Bind & Items) Fields Keep.
assert(Below:forall b len,catalog_protected_region parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len ((q & cap & Known & Lower & Upper) & _);pose proof(proj1(proj2(proj2(proj2 Dir))) q cap Known);lia. }
assert(Protect:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more rs zs b len).
{ intros b len R;exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ R (Below b len R) Step). }
split;[apply Protect;exact Msg|exists warm;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Below _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom Fields)|exact Bind].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Items r I)as((Base & W & Wide & Live) & Sep);split.
+ split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte (Keep warm Bind (fun q J=>proj1(Items q J)) r I)).
+ intros b len Seg;apply Protect;exact(Sep b len Seg).
Qed.
End Qz1900.

Module Qz1901.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Import Qz15d6 Qz1532 Qz1507 Qz14eb Qz152a Qz1508 Qz14d4 Qz1457 Qz13fc Qz145a Qz15d5.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15dc Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d Qz15dd Qz1565 Qz1569 Qz1509 Qz1564.
Import Qz15e4 Qz18c3 Qz18ff.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz18e2 Qz176e.
Theorem registered_transaction_published_set (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->strong_transaction_target s spec dst ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,heap_ptr_at t hp /\table_address row=dst /\instance_ready t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply registered_runtime_catalog_apart;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(bound_transaction_ready_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M (proj1 Init) Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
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
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:instance_ready s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _ (record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,query_words key(table_bytes item)x ->exists b len,other_segments extended peers b len /\contained_word b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R)) C). }
assert(Fit:w2n key+table_bytes item<=dimword 64)by congruence.
destruct(mixed_insert_preserves_directory s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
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
split.
{ exists top,new;split;[exact P|split;[change(table_address item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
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
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:catalog_protected_region parts records zones packet(w2n stop-w2n packet) ->
catalog_protected_region more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(catalog_warm_rows_after_peer_set s t hp top directory parts records zones more records zones msg Dir Growth (proj1 Span) Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold contained_word in *;lia].
Qed.

Theorem registered_transaction_ready_set_mode (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->strong_transaction_target s spec dst ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M Init In Supported Slot Fit Query T K V Run.
exact(proj2(registered_transaction_published_set track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M Init In Supported Slot Fit Query T K V Run)).
Qed.

Theorem registered_transaction_owned_set_mode (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof. intros regular base Cover Map Init In Offset;apply (registered_transaction_ready_set_mode track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover Map Init In (or_introl Offset)). Qed.

Theorem registered_transaction_owned_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof. apply (registered_transaction_owned_set_mode true). Qed.


Theorem registered_transaction_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,regular b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Tin Supported Slot Fit Q D K V Run.
refine(proj1(registered_transaction_owned_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns (fun _ _ H=>H) M Init Tin Supported Slot Fit _ D K V Run)).
intros a W;destruct(Q a W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R)) C).
Qed.
End Qz1901.

Module Qz1902.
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
Import Qz1569 Qzdff Qzf12 Qzd7a Qz84d Qz15da Qz144a Qzd78.
Theorem block_set_keeps_warm_rows {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->List.In spec(block_rows++[account_index_table]) ->
gas_cell s bs(record_offset spec)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) Member Slot M T K V Run h ws Binding Live r InR b len a Seg Cell.
destruct(row_binding_member s bs _ _ spec Block Member)as(pre & target & post & Old & ((_ & Dptr) & _)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(Inside:forall q,List.In q warm ->List.In q(pre++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(pre++target::tail)).
{ intros q I;exact(proj2(middle_members pre tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(reusable_bound_rows_agree s h hp msg _ _ _ Binding Warm Live (fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R;assert(U:List.In target(pre++target::tail))by apply in_elt.
assert(Ne:table_address target<>table_address r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2 (map table_address pre)(map table_address tail)(table_address target)ND);rewrite <-map_app,E;apply in_map;exact(Inside r InR). }
destruct(proj1(proj1 Gr r R))as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)as(L & Size & Hi).
exact(reusable_set_segment s t hp target key value ret (proj1(proj1 Gr target U)) Ptr Max M T K V Run b len a L Size Hi
(proj1(apart_as_segments _ _)(proj2 Gr target r U R Ne) b len Seg) Cell).
Qed.
End Qz1902.

Module Qz1903.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Import Qz15d6 Qz1532 Qz1507 Qz14eb Qz152a Qz1508 Qz14d4 Qz1457 Qz13fc Qz145a Qz15d5.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15dc Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d Qz15dd Qz1565 Qz1569 Qz1509 Qz1564.
Import Qz15e4 Qz18c3 Qz18ff.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1773 Qz1900 Qz1770 Qz1902.
Import Qz18e2 Qz176e.
Theorem registered_block_query_set_mode (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply registered_runtime_catalog_apart;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(bound_block_query_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BsO TxO FenceO M Runtime Cat Bin D Operand Dst Key Value Run)as(FinalRuntime & Protected).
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
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(catalog_warm_rows_after_peer_set s t hp top directory parts records zones more records zones msg Dir Growth (proj1 Span) Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold contained_word in *;lia].
Qed.

Theorem registered_block_query_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof. apply (registered_block_query_set_mode true). Qed.


Theorem registered_indexed_block_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Bin Tin Sz D S Row T K V Run.
refine(proj1(registered_block_query_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns (fun _ _ H=>H) M Init Bin D _ T K V Run)).
right;exists tr,src;auto.
Qed.
End Qz1903.

Module Qz1904.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18fe Qz18bb Qzf20 Qz1901 Qz1903 Qz18c3 Qz81c Qzd80 Qzd7d Qzd77 Qz2ef Qz1e Qz987 Qz988 Qzd24 Qzc45 Qz848 Qz84d Qz89e Qz1d0 Qz1dd Qz1e3 Qz30f Qz96 Qzb Qzf Qzd Qz1a0 Qz819 Qz1bd Qza1 Qz95a Qz1e2 Qz49f Qz12dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation deploy:=(function_body guestFn_account_deployable).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz18df Qz18dc Qz7f2 Qz310 Qz248 Qz850.
Definition foreign_read_site q:=match q with
|Call _ f _ |DecCall _ _ f _ _=>named_setter f &&negb(read_mark q)
|_=>false end.
Example deploy_reads_only:forallb(excluded_entry foreign_read_site deploy_member)(functions guestAst)=true /\
excludes_site foreign_read_site deploy_member deploy=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition creation_read_root (p:prog 64):=p=deploy \/p=function_body guestFn_get_account \/p=function_body guestFn_get_pre_state_account.
Lemma creation_read_key {F}(root:prog 64)(en u:state 64 F) key actual:creation_read_root root ->
code en=guest_table ->has_word en(strlit "addr")key ->reached root en setter u ->has_word u(strlit "key")actual ->actual=key.
Proof.
intros Source C Addr At Local;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents root en u setter C ltac:(destruct Source as[->|[->| ->]];reflexivity) ltac:(destruct Source as[->|[->| ->]];reflexivity) At eq_refl)
as(site & x & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 deploy_reads_only) root en site x C ltac:(destruct Source as[->|[->| ->]];first [exact(proj2 deploy_reads_only)|vm_compute;reflexivity]) Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
lazymatch goal with |- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(read_key_at_site root en key C ltac:(destruct Source as[->|[->| ->]];first [exact deploy_read_path|vm_compute;reflexivity]) Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold matches_dispatch_set in Mark;destruct site;try discriminate Mark;
repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;
apply andb_true_iff in Mark as(_ & Args);apply matched_arguments in Args;
cbn[calls_here]in Here;destruct Here as[-> Eq];rewrite <-Eq,Args in Enter.
all:match type of Enter with context[table_arguments ?f]=>destruct(account_setter_entry x f _ _ _ (path_code _ _ C _ _ Visit) Enter)
as(_ & holder & dst & k & (_ & _ & _ & _ & Key & _) & Arg)end;
cbn [table_source] in Arg;unfold has_word in *;rewrite Key in Local;rewrite Arg in Word;injection Local as <-;now injection Word.
Qed.

Theorem read_set_destination {F}(root:prog 64)(s u:state 64 F):creation_read_root root ->
code s=guest_table ->reached root s setter u ->
exists field holder tab key,(field=Qz987.transaction_reads \/field=block_reads) /\
field_table_entry u field holder tab key.
Proof.
intros Source C At;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents root s u setter
C ltac:(destruct Source as[->|[->| ->]];reflexivity) ltac:(destruct Source as[->|[->| ->]];reflexivity) At eq_refl)as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 deploy_set_sites_checked) root s site caller C ltac:(destruct Source as[->|[->| ->]];first [exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity]) Visit)as Good.
assert(Mat:deploy_fields args=true).
{ destruct site;cbn [calls_here]in Here;try contradiction;
destruct Here as[-> ->];change(negb(deploy_fields args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold deploy_fields in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:matches_table ?f ?xs=true |- _ =>
rewrite(matched_arguments f xs H)in Enter;
destruct(account_setter_entry caller f setter ls rt (path_code _ _ C _ _ Visit) Enter)
as(_ & h & tab & key & Fields & _);exists f,h,tab,key;auto end.
Qed.
Definition deployable_key_region {F}(en:state 64 F) bs tx msg fence first owns :=
exists key (extra:word 64->N->Prop),has_word en(strlit "addr")key /\
runtime_tables_owning en bs tx msg fence first (fun b len=>owns b len \/extra b len) /\
owned_query 20 (fun b len=>owns b len \/extra b len) key.

Theorem creation_read_setters {F}(root:prog 64)(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
creation_read_root root ->mapped en ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_setters_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch root.
Proof.
intros Source M Sub Watched (arg & Addr & Operand) site f args x body ls rt r z -> At Here Enter call Ev Flow Cut Reg.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination root en call Source (proj1 M) Inside)as(field & holder & dst & key & Kind & Fields).
pose proof(proj1 Reg)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Effects:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->contained_word b len a ->memory z a=memory call a).
{ destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
- rewrite Ts in G;injection G as <-;pose proof(creation_read_key root en call arg key Source (proj1 M) Addr Inside Key)as ->;destruct Operand as(Fit & Words).
exact(registered_transaction_owned_set_mode false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
(Build_record_table 8 20 24 32) dst arg (n2w 1) v owns Sub Mx Reg ltac:(left;reflexivity) ltac:(left;reflexivity) Slot Fit Words Dst Key Val Ev).
- rewrite Bs in G;injection G as <-;pose proof(creation_read_key root en call arg key Source (proj1 M) Addr Inside Key)as ->.
exact(registered_block_query_set_mode false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
account_index_table dst arg (n2w 1) v owns Sub Mx Reg ltac:(apply in_or_app;right;left;reflexivity) Slot
(or_introl Operand) Dst Key Val Ev). }
destruct Effects as(Final & Keep);split;[exact Final|].
intros a W;destruct(Watched a W)as(b & len & O & C);exact(Keep b len a O C).
Qed.
Theorem deployable_read_setters {F}(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
mapped en ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
deployable_setters en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof. apply(creation_read_setters deploy);left;reflexivity. Qed.
End Qz1904.

Module Qz1905.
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
Import Qz1569 Qzdff Qzf12 Qzd7a Qz84d Qz15da Qz144a Qzd78.

Import Qz18c3 Qz18c4 Qz19f Qz1659.
Import pan_commonProps.
Import Qz18c7 Qz18c6 Qz145a Qz150a.
Theorem creation_set_keeps_account_at {F}(s t:state 64 F)bs tx msg fence first owns bound
(in_block:bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[account_index_table] else tx_rows) ->
(if in_block then True else row<>modified_account_spec) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
creation_account_row s tx bound ->gas_cell t tx 16=gas_cell s tx 16 ->
creation_account_row t tx bound.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(creation_account_row_frame s t tx bound Seed D B Field);intros item Cell Ready.
exact(creation_set_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret
modified_account_spec 1%nat item bound R Member eq_refl Diff Slot Cell
(fresh_instance_is_reusable s bound item Ready) M T K V Run).
Qed.

Theorem carried_account_at {F}(s t:state 64 F)bs tx msg fence first owns bound:
runtime_tables_owning s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->w2n tx+72<=w2n bound ->creation_account_row s tx bound ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
creation_account_row t tx bound.
Proof.
intros(h & os & fs & ws & Hp & _ & _ & Bt & Tf & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _) Own TxEnd Seed D B Keep.
apply(creation_account_row_frame s t tx bound Seed D B).
- unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt bound);lia);lia.
- intros r Cell Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(reusable_address_unique s h bound q r Rq (fresh_instance_is_reusable s bound r Ready)).
change(gas_cell s tx 16=Word(table_address q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(instance_span s bound r b len Ready Seg)as(L & H).
unfold segment_apart in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in *;lia.
Qed.

Lemma account_row_at_heap {F}(s:state 64 F)bs tx msg fence first owns bound hp:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
creation_account_row s tx bound ->creation_account_row s tx hp.
Proof.
intros(h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _) Ptr (r & Slot & Ready).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(In:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx In)as(pre & q & post & Eq & (_ & Field) & _).
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Gr q Member))as Rq.
change(gas_cell s tx 16=Word(table_address q))in Field.
pose proof(reusable_address_unique s h bound q r Rq (fresh_instance_is_reusable s bound r Ready) ltac:(congruence))as ->.
exists r;split;[exact Slot|]. destruct Ready as(L & W & S & Min & K & N & O & End & C).
destruct Rq as(_ & _ & _ & _ & _ & _ & _ & Top & _).
exact(conj L(conj W(conj S(conj Min(conj K(conj N(conj O(conj Top C)))))))).
Qed.
End Qz1905.

Module Qz1906.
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
Import Qz1569 Qzdff Qzf12 Qzd7a Qz84d Qz15da Qz144a Qzd78.

Import Qz18c3 Qz18c4 Qz19f Qz1659.
Import pan_commonProps.
Import Qz18c7 Qz18c6.
Theorem creation_set_keeps_storage {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[account_index_table] else tx_rows) ->
(if in_block then True else record_offset row<>32) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
storage_before s tx fence ->gas_cell t tx 32=gas_cell s tx 32 ->
storage_before t tx fence.
Proof.
intros R Member Different Slot M T K V Run (tab & TxName & (Dom & Field) & Root & Below & End) Preserve.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fresh peer Tx InPeer)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:if in_block then True else row<>peer)by(destruct in_block;[exact I|intros ->;apply Different;reflexivity]).
pose proof(creation_set_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl (proj1(proj1 Gr q Iq)) M T K V Run)as Keep.
change(gas_cell s tx 32=Word(table_address q))in Sl;rewrite Field in Sl;injection Sl as ->.
exists(table_address q);split;[rewrite(block_set_names s t ret M Run) by(cbn;tauto);exact TxName|].
split;[split;[now rewrite(proj1(evaluate_invariants _ _ _ _ Run))|now rewrite Preserve]|].
split;[|auto];unfold root_known_empty,gas_cell in *.
rewrite(Keep _ 88 _ (or_introl(conj eq_refl eq_refl)));[exact Root|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.

Import Qz18fe Qz18bb Qzf20 Qz1901 Qz1903 Qz18c3 Qz81c Qzd80 Qzd7d Qzd77 Qz2ef Qz1e Qz987 Qz988 Qzd24 Qzc45 Qz848 Qz84d Qz89e Qz1d0 Qz1dd Qz1e3 Qz30f Qz96 Qzb Qzf Qzd Qz1a0 Qz819 Qz1bd Qza1 Qz95a Qz1e2 Qz49f Qz12dc.
Import panLang.
Import Qz1904 Qz483.

Import Qz1905.
Theorem creation_read_setter_rows {F}(root:prog 64)(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns bound:
creation_read_root root ->mapped en ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
forall site args x body ls rt r z,
reached root en site x ->calls_here site(strlit "htab_set")args ->
Qz1d0.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(storage_before call tx fence /\creation_account_row call tx bound) ->storage_before z tx fence /\creation_account_row z tx bound.
Proof.
intros Source M Sub Key site args x body ls rt r z At Here Enter call Ev Flow Cut Reg (Storage & Account).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & _ & Bl & TxFit & _).
set(seen:=fun a:word64=>a=(tx+n2w 32)%w \/a=(tx+n2w 16)%w).
assert(Watch:forall a,seen a ->exists b len,owns b len /\contained_word b len a).
{ intros a Which;exists tx,72;split;[apply Sub;left;left;right;auto|].
destruct Which as[->| ->];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
destruct(creation_read_setters root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
_ Source M Sub Watch Key site _ args x body ls rt r z eq_refl At Here Enter Ev Flow Cut Reg)as(_ & Keep).
assert(Preserve:gas_cell z tx 32=gas_cell call tx 32)by(apply Keep;left;reflexivity).
assert(Acct:gas_cell z tx 16=gas_cell call tx 16)by(apply Keep;right;reflexivity).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached _ en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination root en call Source (proj1 M) Inside)as(field & holder & dst & key & Kind & Fields).
pose proof(proj1 Reg)as(h0 & os0 & fs0 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & K & Val).
- rewrite Ts in G;injection G as <-;split;[exact(creation_set_keeps_storage call z bs tx msg fence first owns false
(Build_record_table 8 20 24 32) dst key (n2w 1) v (proj1 Reg) (or_introl eq_refl) ltac:(discriminate) Slot Mx Dst K Val Ev Storage Preserve)|].
exact(creation_set_keeps_account_at call z bs tx msg fence first owns bound false
(Build_record_table 8 20 24 32) dst key (n2w 1) v (proj1 Reg) (or_introl eq_refl) ltac:(discriminate) Slot Mx Dst K Val Ev Account Acct).
- rewrite Bs in G;injection G as <-;split;[exact(creation_set_keeps_storage call z bs tx msg fence first owns true
account_index_table dst key (n2w 1) v (proj1 Reg) ltac:(apply in_or_app;right;left;reflexivity) I Slot Mx Dst K Val Ev Storage Preserve)|].
exact(creation_set_keeps_account_at call z bs tx msg fence first owns bound true
account_index_table dst key (n2w 1) v (proj1 Reg) ltac:(apply in_or_app;right;left;reflexivity) I Slot Mx Dst K Val Ev Account Acct).
Qed.

Theorem creation_cold_setter {F}(root:prog 64)(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
creation_read_root root ->mapped en ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
forall site args x body ls rt r z,
reached root en site x ->calls_here site(strlit "htab_set")args ->
Qz1d0.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(storage_before call tx fence /\creation_account_row call tx fence) ->storage_before z tx fence /\creation_account_row z tx fence.
Proof. exact(creation_read_setter_rows root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fence). Qed.
End Qz1906.

Module Qz1907.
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
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz9b Qz18bc.
Theorem journal_keeps_registered_packet {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp top:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IndexGap)
Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(Own:reg log journal_bytes)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg [L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
specialize(Far log journal_bytes b len Own Seg);unfold segment_apart in Far;apply Write;lia. }
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(catalog_directory_journal_frame s t hp top dir parts records zones floor log M Dir Floor FloorLo Stop Grow Dom Byte Accounts Write).
- split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(conj Packet IndexGap).
Qed.

Theorem journal_keeps_registered_heap {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->owns log journal_bytes ->
(forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M (Gr & Cat) Ptr Stop Al Span Before After IxLo FloorLo Own Names Dom Byte Write.
split.
- refine(reserved_tables_across_journal s t bs tx msg fence first hp top owns log Gr Ptr Stop Al Span Before After Own _ _ Dom Byte Write);
apply Names;cbn;tauto.
- pose proof Gr as(h & os & fs & ws0 & Ph & _ & _ & _ & Tf & MF & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as E;injection E as <-.
refine(journal_keeps_registered_packet s t bs pl rows n bo arr tx log buf ws dir floor packet bytes h top M Cat Ptr Stop (proj1 Span)
ltac:(lia) Before After IxLo FloorLo _ _ Dom Byte Write);apply Names;cbn;tauto.
Qed.

Import Qz18c8 Qz18c6 Qz18c4 Qz96.
Theorem journal_keeps_creation_rows {F}(s t:state 64 F)bs tx msg fence first owns hp log cap:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
owns log journal_bytes ->w2n log+journal_bytes<=w2n tx ->
w2n cap<=w2n hp ->storage_before s tx fence ->creation_account_row s tx cap ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
storage_before t tx fence /\creation_account_row t tx cap.
Proof.
intros(h & os & fs & ws & H & _ & _ & Bt & Tf & MF & Ff & Fh & _ & _ & _ & Tx & _ & Group & _) Ptr
Own Before Cap Storage Account Name Dom Byte Write.
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as <-;split.
- apply(carried_storage_before s t tx fence Storage Dom Name);intros;apply Write;lia.
- apply(creation_account_row_frame s t tx cap Account Dom Byte).
+ unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
+ intros item Field Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq & Apart).
assert(Same:q=item).
{ apply(reusable_address_unique s h cap q item Rq (fresh_instance_is_reusable s cap item Ready)).
change(gas_cell s tx 16=Word(table_address q))in Sl;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Far.
destruct(instance_span s cap item b len Ready Seg);apply Write;unfold segment_apart in Far;lia.
Qed.
End Qz1907.

Module Qz1908.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz988 Qz12c Qzd Qzb Qz248 Qzc4 Qz310 Qz957 Qz1d6 Qza0 Qz1dd Qz30f Qz1d0 Qzf Qz1e2.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition journal_set_entry(p:prog 64):bool:=
match p with DecCall k _ f _ (Seq (If (Cmp asm.NotLower _ _) _ _) _) =>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
|_=>false end.
Local Definition account_row_operand(e:exp 64):bool:=
match e with
| panLang.Load One addr=>
match addr with
| Op asm.Add args=>
match args with
| [a;b]=>match a with
| Var Global g=>match b with
| Const off=>bool_decide(g=strlit "ts")&&bool_decide(off=n2w 16)
| _=>false end
| _=>false end
| _=>false end
| _=>false end
| _=>false end.
Local Definition local_operand key(e:exp 64):bool:=
match e with Var Local k=>bool_decide(k=key)|_=>false end.
Local Definition reads_account_slot(xs:list(exp 64)):bool:=
match xs with [field;key;value]=>
account_row_operand field&&local_operand(strlit "addr")key&&local_operand(strlit "a")value
|_=>false end.
Local Definition account_slot_args:=[gas_load(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition wrong_account_write(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "jset")&&negb(reads_account_slot xs)
|_=>false end.
Local Definition commit_functions:=Eval vm_compute in call_closure 5000 [](Qz957.callees commit).
Local Definition commit_callee f:=existsb(fun k=>bool_decide(k=f))commit_functions.
Local Definition is_jset f:=bool_decide(f=strlit "jset").

Local Example commit_jset_checked:
forallb(declaration_origin journal_set_entry is_jset)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent journal_set_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent journal_set_entry(fun _=>false))(fun _=>true)commit=true /\
journal_set_entry commit=false /\journal_set_entry jset=true /\
forallb(excluded_entry wrong_account_write commit_callee)(functions guestAst)=true /\
excludes_site wrong_account_write commit_callee commit=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_set_decl:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma account_row_operand_checked e:account_row_operand e=true ->e=gas_load(strlit "ts")16.
Proof.
destruct e as[ | | | | | |sh addr| | | | | | | | | ];try discriminate.
destruct sh;try discriminate.
destruct addr as[ | | | | | | | | |op args| | | | | | ];try discriminate.
destruct op;try discriminate.
destruct args as[|a[|b[|c args]]];try discriminate.
destruct a as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
destruct b as[off| | | | | | | | | | | | | | | ];try discriminate.
intro Good;cbn[account_row_operand]in Good;apply andb_true_iff in Good as[Name Offset].
apply bool_decide_spec in Name,Offset;subst;reflexivity.
Qed.

Local Lemma local_operand_checked key e:local_operand key e=true ->e=Var Local key.
Proof.
destruct e as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
intro Good;apply bool_decide_spec in Good;subst;reflexivity.
Qed.

Local Lemma account_slot_args_checked xs:reads_account_slot xs=true ->xs=account_slot_args.
Proof.
destruct xs as[|a[|b[|c[|d xs]]]];cbn[reads_account_slot];try discriminate.
intro Check;apply andb_true_iff in Check as[Pair Value];apply andb_true_iff in Pair as[Field Key].
rewrite(account_row_operand_checked a Field),(local_operand_checked _ _ Key),(local_operand_checked _ _ Value).
reflexivity.
Qed.

Theorem commit_jset_operands {F}(en s:state 64 F)tx:
code en=guest_table ->reached commit en jset s ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
exists tab key value,memaddrs s(tx+n2w 16)%w /\gas_cell s tx 16=Word tab /\
has_word s(strlit "t")tab /\has_word s(strlit "key")key /\has_word s(strlit "value")value.
Proof.
intros Code Visit Tx.
destruct commit_jset_checked as(Decl & Parents & Root & Off & Mark & Closed & Safe).
destruct(reached_incoming journal_set_entry (fun _=>false) is_jset Decl Parents
commit en s jset Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(excluded_reach wrong_account_write commit_callee Closed commit en site caller Code Safe Path)as Good.
assert(Exact:args=account_slot_args).
{ apply account_slot_args_checked;destruct site;cbn[calls_here]in Called;try contradiction;
destruct Called as[-> ->];cbn[wrong_account_write]in Good;
apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[gas_load(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(gas_load(strlit "ts")16))as[ptr|]eqn:E;[|discriminate Args].
destruct(table_field_loaded caller(strlit "ts")16 ptr E)as(holder & tab & T & Access & Cell & ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as <-.
destruct(eval caller(Var Local(strlit "addr")))as[key|]in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "a")))as[value|]in Args;[|discriminate Args].
injection Args as <-.
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ Path),journal_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2 as[|? c ? ? C Rest3];subst.
destruct(shaped_one key(eq_sym B))as(k & ->).
destruct(shaped_one value(eq_sym C))as(v & ->).
exists tab,k,v;repeat split;try assumption;reflexivity.
Qed.
End Qz1908.

Module Qz1909.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qzd Qzb Qz248 Qz509 Qz8e Qz957 Qz1dd Qz1d0 Qzf.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation destroy := (function_body guestFn_destroy_account).
Local Abbreviation account := (function_body guestFn_set_account).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition addr:=strlit "addr".
Local Definition key:=strlit "key".

Local Definition journal_set_entry(p:prog 64):bool:=
match p with DecCall k _ f _ (Seq (If (Cmp asm.NotLower _ _) _ _) _) =>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
|_=>false end.

Local Definition outside_names:=Eval vm_compute in call_closure 5000 []
(List.map strlit ["acct_is_empty";"destroy_storage";"htab_get";"trap_with";"alloc";"memcpy";"htab_set"]).
Local Definition outside f:=existsb(fun k=>bool_decide(k=f))outside_names.
Local Definition addr_operand(e:exp 64):bool:=
match e with Var Local n=>bool_decide(n=addr)|_=>false end.
Local Definition forwarded f args:=
match args with
| [a] => bool_decide(f=strlit "destroy_account")&&addr_operand a
| [a;_] => bool_decide(f=strlit "set_account")&&addr_operand a
| [_;a;_] => bool_decide(f=strlit "jset")&&addr_operand a
| _=>false end.
Local Fixpoint follows_addr(p:prog 64):bool:=
negb(journal_set_entry p)&&
match p with
| Seq a b=>framed addr a&&follows_addr a&&follows_addr b
| If _ a b=>follows_addr a&&follows_addr b
| Dec n _ _ b=>negb(bool_decide(addr=n))&&follows_addr b
| DecCall n _ f _ b=>outside f&&negb(bool_decide(addr=n))&&follows_addr b
| Call None f args|Call(Some(_,None))f args=>outside f||forwarded f args
| Call(Some(_,Some _))_ _|While _ _=>false
| _=>true
end.
Local Definition journal_descendants :=
match jset with
| DecCall _ _ f _ b=>outside f&&excludes_site journal_set_entry outside b
| _=>false
end.
Local Example commit_key_checked:
forallb(excluded_entry journal_set_entry outside)(functions guestAst)=true /\
follows_addr commit=true /\follows_addr destroy=true /\follows_addr account=true /\
journal_set_entry jset=true /\journal_descendants=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example commit_key_declarations:
FLOOKUP guest_table(strlit "destroy_account")=Some([(addr,One)],(destroy,One)) /\
FLOOKUP guest_table(strlit "set_account")=Some([(addr,One);(strlit "a",One)],(account,One)) /\
FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(key,One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque functions guest_table evaluate.
Local Strategy opaque [outside].

Local Lemma addr_operand_exact e:addr_operand e=true ->e=Var Local addr.
Proof.
destruct e;try discriminate;destruct v;try discriminate;cbn[addr_operand].
intro E;apply bool_decide_spec in E;now subst.
Qed.

Local Lemma forwarded_binding {F}(s:state 64 F) f args body ls rt w:
code s=guest_table ->forwarded f args=true ->
has_word s addr w ->entry_call s f args body ls rt ->
(body=jset /\has_word(set_locals ls(dec_clock s))key w) \/
(follows_addr body=true /\has_word(set_locals ls(dec_clock s))addr w).
Proof.
intros Code Check Ptr (vs & Args & Lookup & Tick).
destruct args as[|a[|b[|c[|d more]]]];cbn[forwarded]in Check;try discriminate Check.
all:apply andb_true_iff in Check as[Name Arg];apply bool_decide_spec in Name;subst f;
apply addr_operand_exact in Arg;subst;
unfold has_word in Ptr;
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args.
- injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,(proj1 commit_key_declarations)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
right;split;[exact(proj1(proj2(proj2 commit_key_checked)))|].
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- destruct(eval s b)as[value|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite Code,(proj1(proj2 commit_key_declarations))in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
right;split;[exact(proj1(proj2(proj2(proj2 commit_key_checked))))|].
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- destruct(eval s a)as[tab|]in Args;[|discriminate Args].
destruct(eval s c)as[value|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite Code,(proj2(proj2 commit_key_declarations))in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
left;split;[reflexivity|].
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Local Definition key_flow {F} p(s:state 64 F)w:=
(p=jset /\has_word s key w) \/
(follows_addr p=true /\has_word s addr w) \/excludes_site journal_set_entry outside p=true.

Local Lemma address_flow_step {F} p(s:state 64 F)q u w:
code s=guest_table ->follows_addr p=true ->has_word s addr w ->
child_run p s q u ->key_flow q u w.
Proof.
intros Code Check Ptr Step;destruct Step;cbn[follows_addr]in Check;
apply andb_true_iff in Check as[_ Check];try discriminate Check;unfold key_flow.
- apply andb_true_iff in Check as[Keep Next].
right;left;split;[exact Next|].
unfold has_word,set_var,upd_locals;cbn[set_locals locals];rewrite(slot_update_unequal _ _ _ _ Keep);exact Ptr.
- repeat rewrite andb_true_iff in Check;tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Frame & _) & Next).
right;left;split;[exact Next|].
unfold has_word;rewrite(framed_sound _ _ Frame _ _ _ H Logic.I);exact Ptr.
- apply andb_true_iff in Check as[Left Right];destruct(negb _);tauto.
- destruct kind as[[dst [[tag [n h]]|]]|];try discriminate Check;
apply orb_true_iff in Check as [Outside|Forward].
all:try solve[right;right;eapply excluded_body;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside]].
all:destruct(forwarded_binding _ _ _ _ _ _ w Code Forward Ptr H)as[At|Keep];tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Outside & _) & _).
right;right;eapply excluded_body;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside].
- repeat rewrite andb_true_iff in Check;destruct Check as((_ & Keep) & Next).
right;left;split;[exact Next|].
unfold has_word,set_var,upd_locals;cbn[set_locals locals];rewrite(slot_update_unequal _ _ _ _ Keep);exact Ptr.
Qed.

Theorem modify_state_commit_journal_key {F}(en s:state 64 F)w:
code en=guest_table ->has_word en addr w ->reached commit en jset s ->has_word s key w.
Proof.
intros Code Ptr Visit.
assert(Flow:forall p z,reached commit en p z ->key_flow p z w).
{ intros p z R;induction R as[|p u q v Reach IH Step].
- right;left;exact(conj(proj1(proj2 commit_key_checked))Ptr).
- pose proof(path_code _ _ Code _ _ Reach)as C.
destruct IH as[(-> & _)|[(Follow & Same)|Excluded]].
+ right;right.
assert(Desc:journal_descendants=true)by exact(proj2(proj2(proj2(proj2(proj2 commit_key_checked))))).
revert Step Desc;cbn[journal_descendants function_body guestFn_jset];intros Step Desc.
apply andb_true_iff in Desc as(Outside & Suffix);inversion Step;subst;[|exact Suffix].
eapply excluded_body;[exact(proj1 commit_key_checked)|exact C|eassumption|exact Outside].
+ exact(address_flow_step p u q v w C Follow Same Step).
+ right;right;exact(exclusion_step _ _ (proj1 commit_key_checked) _ _ _ _ C Step Excluded). }
destruct(Flow _ _ Visit)as[(_ & Key)|[(Bad & _)|Bad]];[exact Key|discriminate Bad|discriminate Bad].
Qed.
End Qz1909.

Module Qz190a.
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
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Theorem registered_account_jset {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped entry ->reached commit entry jset s ->has_word entry(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->reg s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
commit_rows t tx fence /\reg t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap (Storage & hp & H & Account) Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
destruct(commit_jset_operands entry s tx (proj1 M) At Ts)as(tab & arg & val & _ & Slot & Tab & Key & Value).
pose proof(modify_state_commit_journal_key entry s key (proj1 M) Addr At)as K0.
change(has_word s(strlit "key")key)in K0;unfold has_word in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
destruct(journal_keeps_creation_rows s en bs tx msg fence first owns h log h (proj1 R) H Jown After
(N.le_refl _) Storage Account (Nm _ (or_intror(or_introl eq_refl)))Dom Byte Write)as(Empty & Ready).
assert(TxWord:forall i,i<=64 ->gas_cell en tx i=gas_cell s tx i).
{ intros i Bound;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Field:gas_cell en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Strong:strong_transaction_target en modified_account_spec tab).
{ apply(creation_account_destination en tx h tab Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as <-;lia. }
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct(registered_transaction_published_set false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop modified_account_spec tab key val v owns
Base Me Ren Member Strong Field (proj1 Q)(proj2 Q) T K V Exec)as((hi & row & Hp & Address & New) & Rfin & Cells).
assert(Slots:forall i,i<=64 ->gas_cell fin tx i=gas_cell en tx i).
{ intros i Bound;unfold gas_cell;apply(Cells tx 72);[apply Base;left;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Sf:storage_before fin tx fence).
{ exact(creation_set_keeps_storage en fin bs tx msg fence first owns false modified_account_spec tab key val v (proj1 Ren) Member
ltac:(discriminate) Field Me T K V Exec Empty (Slots 32 ltac:(lia))). }
split.
- change(commit_rows(state_frame t)tx fence);rewrite End;split;[exact Sf|exists hi;split;[exact Hp|exists row;split;[|exact New]]].
change(gas_cell fin tx 16=Word(table_address row));rewrite Slots by lia;congruence.
- split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
intros b len a O Cell Away;change(memory(state_frame t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End Qz190a.

Module Qz190b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qz257 Qz957 Qz1d0 Qzf.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation move := (function_body guestFn_move_ether).

Definition transfer_table_bindings:=List.map strlit ["bs";"ts";"sk_buf";"journal";"journal_cap"].

Local Definition all_callees p:=call_closure 5000 [](Qz957.callees p).
Local Definition commit_names:=Eval vm_compute in all_callees commit.
Local Definition clear_names:=Eval vm_compute in all_callees clear_storage.
Local Definition move_names:=Eval vm_compute in all_callees move.

Local Definition preserve_binding p allowed key:=
forallb(Qz257.entry_ok key allowed)(functions guestAst) &&
keeps_key key allowed p.
Local Definition preserve_transfer_bindings p (names:list funname):=
forallb(preserve_binding p(fun f=>existsb(fun k=>bool_decide(k=f))names))transfer_table_bindings.

Local Example transfer_bindings_checked:
preserve_transfer_bindings commit commit_names=true /\
preserve_transfer_bindings clear_storage clear_names=true /\
preserve_transfer_bindings move move_names=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table commit_names clear_names move_names.
Local Opaque functions keeps_key Qz257.entry_ok forallb.

Local Lemma checked_transfer_binding {F}(en s:state 64 F)root site names key:
preserve_transfer_bindings root names=true ->code en=guest_table ->reached root en site s ->
List.In key transfer_table_bindings ->FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Checked Code Visit Key;unfold preserve_transfer_bindings in Checked.
apply forallb_forall with(x:=key)in Checked;[|exact Key].
apply andb_true_iff in Checked as[Closed Keeps].
exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ Code Keeps Visit)).
Qed.

Theorem transfer_table_bindings_at_reached {F}(en s:state 64 F)root site:
(root=commit \/root=clear_storage \/root=move) ->
code en=guest_table ->reached root en site s ->
forall key,List.In key transfer_table_bindings ->
FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Scope Code Visit key Key;destruct transfer_bindings_checked as(C & D & M).
destruct Scope as[->|[->| ->]].
- exact(checked_transfer_binding en s commit site commit_names key C Code Visit Key).
- exact(checked_transfer_binding en s clear_storage site clear_names key D Code Visit Key).
- exact(checked_transfer_binding en s move site move_names key M Code Visit Key).
Qed.
End Qz190b.

Module Qz190c.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz348 Qzd9d Qzd9c Qz345 Qz4b2 Qz34b Qz4b1 Qzde4 Qz101c Qz156e Qz9e8 Qz353 Qz351 Qz1d1 Qz2c1 Qz112 Qz1e2 Qz209 Qz1a0 Qzdfe Qz13fc Qzdaa Qza14 Qz2c4 Qz171 Qz86b Qz12c Qz63c Qzb Qz2ef Qz96 Qzaf Qz9b Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qza0.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz18bf Qz18c0 Qzf20 Qz176e Qzd7d.

Import Qz1570 Qz345 Qze12 Qz1571 Qz819 Qzd8c Qzd80 Qz1567 Qzd77 Qz1574 ProtectedGlobal Qz257 Qz258 Qz1a0 Qz9b Qzb Qz96 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1569 Qzf20 Qz1568 Qz1575.
Import Qz18ba Qz34a Qz2d0.

Example collision_catalog_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)collision_stores)startup_catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem collision_keeps_registered_packet {F}(s t:state 64 F) packet rv bs pl rows n bo arr tx log buf ws dir floor msg fence first owns bytes:
owns packet bytes ->96<=bytes ->mapped s ->has_word s(strlit "out")packet ->
empty_word s ->w2n msg+176<=w2n packet ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet bytes ->
evaluate(collision_stores,s)=(Some(panSem.Return rv),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
runtime_registered_packet t bs pl rows n bo arr tx log buf ws dir floor packet bytes /\
forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Owned End M Out Empty AfterMsg Tables Catalog Run.
pose proof Tables as(hp & os & fs & warm & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof collision_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) collision_stores (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)collision_rows ->scalar_field [] e).
{ intros d e I;cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;reflexivity. }
destruct(output_scalar_writes collision_rows s t packet rv Out Empty Fields Run)as(_ & Away).
intros a Upper Apart;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;auto. }
rewrite frame_slot_offset in Apart by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(reserved_tables_across_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align (conj(N.le_refl _)High) AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+ refine(packet_edits_keep_registration s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes M Catalog Ptr Top (N.le_refl _)Tables Owned AfterMsg _ _ Domain Byte Same);apply Keys;cbn;tauto.
+ intros a Small;apply Keep;[lia|now left].
Qed.
End Qz190c.

Module Qz190d.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Parameters.
Import Qz348 Qzd9d Qzd9c Qz345 Qz4b2 Qz34b Qz4b1 Qzde4 Qz101c Qz156e Qz9e8 Qz353 Qz351 Qz1d1 Qz2c1 Qz112 Qz1e2 Qz209 Qz1a0 Qzdfe Qz13fc Qzdaa Qza14 Qz2c4 Qz171 Qz86b Qz12c Qz63c Qzb Qz2ef Qz96 Qzaf Qz9b Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qza0.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz2e9 Qz50d Qz34a Qz2d0 Qz8a Qzb0 Qz33b Qz86e Qz344 Qza2 Qzd2.

Local Opaque collision_guard create_branch collision_stores route_site frame_results guestAst.
Lemma selected_if_run {F}(s:state 64 F)g w p q:eval s g=Some(ValWord w) ->
evaluate(If g p q,s)=evaluate(if negb(bool_decide(w=n2w 0))then p else q,s).
Proof. intro G;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0));reflexivity. Qed.

Section Creation.
Context {F:Type}(s:state 64 F)(packet:word 64)(P:state 64 F->Prop).
Hypothesis Frame:forall u v,state_frame v=state_frame u ->P u ->P v.
Hypothesis M:mapped s.
Hypothesis Out:has_word s(strlit "out")packet.

Theorem creation_branch_layout_between_calls (Q:state 64 F->Prop) t r:
(forall u v,state_frame v=state_frame u ->Q u ->Q v) ->
evaluate(create_branch,s)=(r,t) ->finishes r ->P s ->
(forall ls rt mid val,let en:=set_locals ls(dec_clock s)in
Qz1d0.entry_call s(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->
reached create_branch s (function_body guestFn_account_deployable)en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
clock t<=clock mid ->P en ->P mid /\Q mid /\empty_word mid) ->
(forall en mid val,reached create_branch s (function_body guestFn_process_create_message)en ->
evaluate(function_body guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->
clock t<=clock mid ->(forall ptr,has_word s(strlit "msg")ptr ->has_word en(strlit "msg")ptr) ->Q en ->P en ->P mid) ->
(forall en mid val,reached create_branch s collision_stores en ->has_word en(strlit "out")packet ->
empty_word en ->evaluate(collision_stores,en)=(Some(panSem.Return val),mid) ->P en ->P mid) ->
P t /\(r=None ->has_word t(strlit "out")packet).
Proof.
intros FrameQ Run Good Initial Deploy Create Collision;pose proof Run as Orig;rewrite creation_shape in Run.
set(tail:=Seq(If collision_guard collision_stores Skip)creation_call)in *.
assert(Split:exists vs pc ls rt val mid last,
extra.OPT_MMAP(eval s)deploy_arguments=Some vs /\lookup_code(code s)(strlit "account_deployable")vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\
evaluate(tail,set_var(strlit "dep")val(set_locals(locals s)mid))=(r,last) /\t=leave_local s last(strlit "dep")).
{ destruct Good as[->|(v & ->)];[exact(normal_bind _ _ _ _ _ _ _ Run)|exact(returned_bind_state _ _ _ _ _ _ _ _ Run)]. }
destruct Split as(vs & pc & ls & rt & val & mid & last & Args & Look & Body & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *;set(after:=set_var(strlit "dep")val(set_locals(locals s)mid))in *.
assert(Clock:clock s<>0 /\shape_of val=One /\shape_of val=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run;destruct(clock s=?0)eqn:Tick.
- destruct Good as[->|(v & ->)];discriminate Run.
- rewrite fix_clock_evaluate in Run;fold en in Run;rewrite Body in Run;destruct(_ && _)%bool eqn:B in Run.
+ apply andb_true_iff in B as(A & B);apply bool_decide_spec in A,B;apply N.eqb_neq in Tick;auto.
+ destruct Good as[->|(v & ->)];discriminate Run. }
destruct Clock as(Tick & Sh & Shape).
assert(Enter:Qz1d0.entry_call s(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt)
by(exists vs;auto).
assert(At:reached create_branch s (function_body guestFn_account_deployable)en)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Cont:reached create_branch s tail after)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Orig,Body in Time;cbn[snd]in Time.
destruct(Deploy ls rt mid val Enter At Body Time (Frame s en eq_refl Initial))as(Ok & Between & Empty).
assert(Pa:P after)by(exact(Frame mid after eq_refl Ok)).
assert(Oa:has_word after(strlit "out")packet)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sel:reached create_branch s(If collision_guard collision_stores Skip)after)
by(eapply reached_child;[exact Cont|apply seq_left_run]).
unfold tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
set(cond:=If collision_guard collision_stores Skip).
assert(Guard:exists w,eval after collision_guard=Some(ValWord w)).
{ rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after collision_guard)as[[[w]| |]|]eqn:G;[exists w;reflexivity|..];destruct Good as[->|(v & ->)];discriminate Tail. }
destruct Guard as(w & G).
assert(IfRun:evaluate(cond,after)=evaluate(if negb(bool_decide(w=n2w 0))then collision_stores else Skip,after))
by(exact(selected_if_run after collision_guard w collision_stores Skip G)).
fold cond in Tail;rewrite IfRun in Tail.
destruct(negb(bool_decide(w=n2w 0)))eqn:Arm.
- assert(Here:reached create_branch s collision_stores after)
by(pose proof(branch_run collision_guard collision_stores Skip after w G)as Edge;rewrite Arm in Edge;eapply reached_child;eassumption).
destruct(evaluate(collision_stores,after))as[[res|]z]eqn:Writes.
+ injection Tail as <- <-;destruct Good as[Bad|(v & E)];[discriminate Bad|injection E as ->].
split;[exact(Frame z (leave_local s z(strlit "dep")) eq_refl (Collision after z v Here Oa Empty Writes Pa))|discriminate].
+ exfalso;exact(ends_path_sound collision_stores eq_refl after z Writes).
- rewrite(evaluate_eqn Skip)in Tail;cbn[evaluate_body]in Tail.
destruct Good as[->|(v & ->)];[|exfalso;exact(falls_through_sound creation_call eq_refl _ _ _ Tail)].
assert(SkipRun:evaluate(cond,after)=(None,after))by(rewrite IfRun,evaluate_eqn;reflexivity).
assert(Call:reached create_branch s creation_call after)by(eapply reached_child;[exact Cont|apply seq_right_run;exact SkipRun]).
destruct(assignment_call _ _ _ _ _ Tail)as(args & b & env & sh & value & z & A & L & B & ->).
assert(D:FLOOKUP guest_table(strlit "process_create_message")=Some([(strlit "msg",One)],(function_body guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M Call)) D L)as ->.
set(child:=set_locals env(dec_clock after))in *.
assert(Here:reached create_branch s (function_body guestFn_process_create_message)child)
by(eapply reached_child;[exact Call|unfold creation_call,child;eapply called_run;exists args;exact(conj A(conj L(assigned_call_clock _ _ _ _ _ Tail)))]).
pose proof(reached_return_time _ _ _ _ Here)as End;rewrite Orig,B in End;cbn[snd]in End.
assert(ChildMsg:forall ptr,has_word s(strlit "msg")ptr ->has_word child(strlit "msg")ptr).
{ intros ptr Named.
assert(N:has_word after(strlit "msg")ptr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Named).
pose proof L as Lookup;rewrite(path_code _ _ (proj1 M) _ _ Call)in Lookup.
destruct(Qz2e9.unary_entry_value _ _ _ _ _ _ _ _ D Lookup)as(m & -> & ChildLocal & _).
change(extra.OPT_MMAP(eval after)[Var Local(strlit "msg")]=Some[ValWord m])in A.
cbn[extra.OPT_MMAP eval]in A;unfold has_word in N;rewrite N in A;injection A as ->;exact ChildLocal. }
split;[exact(Frame z (leave_local s(set_var(strlit "frame")value(set_locals(locals after)z))(strlit "dep")) eq_refl (Create child z value Here B End ChildMsg (FrameQ mid child eq_refl Between) (Frame after child eq_refl Pa)))|].
intros _;apply leave_word;[discriminate|];unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Oa.
Qed.







End Creation.

Lemma creation_selection {F}(s t:state 64 F)msg rv:
has_word s(strlit "msg")msg ->gas_cell s msg 24=Word(n2w 0) ->
evaluate(route_site,s)=(Some(panSem.Return rv),t) ->eval s route_guard=Some(ValWord(n2w 1)).
Proof.
intros Msg Cell Run;rewrite(proj2 wrapper_route),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s route_guard)as[[[w]| |]|]eqn:G;try discriminate Run.
change(eval s(Cmp asm.Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & Read);unfold has_word in Msg,Ptr;rewrite Msg in Ptr;injection Ptr as <-.
rewrite Cell in Read;injection Read as <-;exact(eq_sym G).
Qed.

Theorem creation_route_layout {F}(s t:state 64 F)rv msg packet(P:state 64 F->Prop):
mapped s ->has_word s(strlit "out")packet ->has_word s(strlit "msg")msg ->gas_cell s msg 24=Word(n2w 0) ->
evaluate(route_site,s)=(Some(panSem.Return rv),t) ->P s ->
(forall r mid,evaluate(create_branch,s)=(r,mid) ->finishes r ->clock t<=clock mid ->
P mid /\(r=None ->has_word mid(strlit "out")packet)) ->
(forall post,reached route_site s frame_results post ->evaluate(frame_results,post)=(Some(panSem.Return rv),t) ->
has_word post(strlit "out")packet ->P post ->P t) ->P t.
Proof.
intros M Out Msg Zero Run Start Branch Results.
pose proof(creation_selection s t msg rv Msg Zero Run)as Guard.
set(sel:=If route_guard create_branch process_call).
assert(Call:evaluate(sel,s)=evaluate(create_branch,s))by(unfold sel;rewrite evaluate_eqn;cbn[evaluate_body];now rewrite Guard).
pose proof Run as Whole;rewrite(proj2 wrapper_route)in Whole;change(evaluate(Seq sel frame_results,s)=(Some(panSem.Return rv),t))in Whole.
rewrite evaluate_eqn in Whole;cbn[evaluate_body]in Whole;rewrite fix_clock_evaluate,Call in Whole.
destruct(evaluate(create_branch,s))as[[r|]mid]eqn:E.
- injection Whole as -> ->;exact(proj1(Branch _ t eq_refl (or_intror(ex_intro _ rv eq_refl)) (N.le_refl _))).
- assert(At:reached route_site s frame_results mid)by(rewrite(proj2 wrapper_route);eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
destruct(Branch _ mid eq_refl (or_introl eq_refl) (evaluate_clock _ _ _ _ Whole))as(Live & O).
exact(Results mid At Whole (O eq_refl) Live).
Qed.
End Qz190d.

Module Qz190e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qz15 Qz1dd Qz1e3 Qza0 Qzb Qz348 Qz250 Qz1757 Qz18cf Qz18d2 Qz18d3 Qzd80 Qzf20 Qzd8c Qzd7d Qz34b Qz4b2 Qzd77 Qz1583 Qz1567 Qz176e Qz1568 Qz15af Qzd71 Qzd78 Qzd69 Qzd79 Qz3c6 Qzdfe Qz1a0 Qz1d0 Qza01 Qzd6c Qz12c Qz1865 Qz1755 Qzd04 Qz2c4 Qz150d.
Import Qz1839 Qz96 Qz84f Qza14 Qz26 Qz1db.
Import Qz1e Qz2ef Qz1e2 Qz9b Qz7ce.
Import Qz18d4 Qz18c0.
Import Qzd Qz18d5 Qz190c Qz190d Qz50d Qz34a Qz18ba Qz377 Qz2d0 Qz345 Qz344 Qz86e Qz351 Qz156f Qzd9d.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.

Section Creation.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=receipt_region_size bo arr)).


Definition creation_child_layouts_between msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
((child=function_body guestFn_account_deployable /\seed en packet stop) \/ (child=function_body guestFn_process_create_message /\has_word en(strlit "msg")msg /\bridge en packet stop)) ->
wrapper_packet_origin start lower child en msg packet ->reached Qz15.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->(child=function_body guestFn_account_deployable ->bridge mid packet stop) /\registered mid /\forall a,watch a ->memory mid a=memory en a.










Theorem creation_route_between_children msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):
(forall s t packet stop,state_frame t=state_frame s ->bridge s packet stop ->bridge t packet stop) ->
mapped start ->empty_word start ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
creation_child_layouts_between msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached Qz15.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall ls rt,Qz1d0.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route)) packet stop) ->
registered route ->registered last /\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Init.
set(P:=fun s:state 64 F=>registered s /\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,state_frame v=state_frame u ->P u ->P v).
{ intros u v E (T & W);split;[exact(registered_message_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|reflexivity]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached route_site route create_branch route).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ (creation_selection route last msg _ Msg Zero Run)). }
assert(Outer:reached Qz15.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=function_body guestFn_account_deployable /\seed en packet stop) \/(p=function_body guestFn_process_create_message /\has_word en(strlit "msg")msg /\bridge en packet stop)) ->
reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en ->(p=function_body guestFn_account_deployable ->bridge mid packet stop) /\P mid).
{ intros p en mid v Kind To Ev T (Reg & W).
destruct(Calls en mid p v packet stop Kind
ltac:(destruct Origin as(site & ls & ret & V & E & R & C & N & Hp & Path);
exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp
(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ At To)))))))))
(reached_trans _ _ _ _ _ _ Outer To) Ev T Room Span Before Reg)as(Next & R & K);split;[exact Next|].
split;[exact R|intros a A;exact(eq_trans(K a A)(W a A))]. }
change(P last).
refine(creation_route_layout route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(creation_branch_layout_between_calls route packet P Fr Mr Out (fun s=>bridge s packet stop) mid r (fun u v=>FrameBridge u v packet stop) Ev Good I _ _ _).
+ intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v (or_introl(conj eq_refl (Seed ls rt Enter))) To Ex ltac:(lia) Live)as(Next & Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(global_word_after _ en z _ (strlit "evm_empty")
(reached_global_word _ _ _ _ _ (reached_trans _ _ _ _ _ _ Outer To) Empty) Ex).
+ intros en z v To Ex T Name Next Live;exact(proj2(Use _ en z v (or_intror(conj eq_refl(conj(Name msg Msg)Next))) To Ex ltac:(lia) Live)).
+ intros en z v To Output E Ex ((Tables & Catalog) & W).
destruct(collision_keeps_registered_packet en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(or_intror(conj eq_refl eq_refl)) ltac:(lia) (path_mapped _ _ _ _ Mr To) Output E Room Tables Catalog Ex)
as(T & C & K);split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
- intros post To Ex Output ((Tables & Catalog) & W).
destruct(wrapper_results_keep_registered_packet post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl)) ltac:(lia)
(path_mapped _ _ _ _ Mr To) Output Room Tables Catalog Ex)as(T & C & K).
split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
Qed.









End Creation.
End Qz190e.

Module Qz190f.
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
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.
Import Qz9af Qzd6e Qz257 Qzd71 Qz1583 Qz18d5 Qz18d2 Qz1755 Qza01 Qzd6c Qz190e Qz34d.
Definition creation_journal_names {F}(s:state 64 F)log:=
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Definition creation_journal_bounds (bs tx log bo arr:word64) floor:=
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr /\
w2n arr+128<=w2n tx /\w2n arr+128<=floor.

Lemma wrapper_creation_journal {F}(s:state 64 F)bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:
transaction_request_invariant bo arr pl rows n bs(fun x=>x=ws)s ->
wrapper_entry_layout bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first ->
creation_journal_names s log /\creation_journal_bounds bs tx log bo arr floor.
Proof.
intros(_ & All)(_ & _ & _ & _ & Geo & Sk & J & _).
destruct(All ws eq_refl)as(_ & idxJ & _);destruct idxJ as(idx & hp & key & j & owner & tab & _ & Key & Log & Cap & _ & After & End & Gap & _).
rewrite Sk in Key;injection Key as <-;rewrite J in Log;injection Log as <-.
destruct Geo as[Buf [BsLo Tail] KeyArr ArrBuf Al Fit Floor].
split;[exact(conj J Cap)|unfold creation_journal_bounds;repeat split;lia].
Qed.

Definition journal_code(p:prog 64):=keeps_key(strlit "journal")after_init_name p=true /\
keeps_key(strlit "journal_cap")after_init_name p=true.

Lemma creation_journal_reached {F} p(s:state 64 F)q t log:
code s=guest_table ->journal_code p ->reached p s q t ->
creation_journal_names s log ->creation_journal_names t log.
Proof.
intros C (J & Cap) At (Name & Limit);split.
- rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ C J At));exact Name.
- rewrite(proj2(reached_keeps_key _ _ (proj2(proj2 journal_globals_fixed)) _ _ _ _ C Cap At));exact Limit.
Qed.
Lemma creation_journal_run {F} p(s t:state 64 F)r log:
code s=guest_table ->journal_code p ->evaluate(p,s)=(r,t) ->
creation_journal_names s log ->creation_journal_names t log.
Proof.
intros C (J & Cap) Ev (Name & Limit);split.
- rewrite(run_keeps_key _ _ (proj2(proj1 journal_globals_fixed))(p,s) C J _ _ Ev);exact Name.
- rewrite(run_keeps_key _ _ (proj2(proj2 journal_globals_fixed))(p,s) C Cap _ _ Ev);exact Limit.
Qed.
End Qz190f.

Module Qz1910.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Definition stack_tables_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=
active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\empty_word s /\placed_stack s ev /\active_message_tables s bs pl rows n bo arr tx log builder msg fence first.
Import Qz13fe Qz13fd Qzf0e Qz1568 Qzf20 Qzd77.
Theorem stack_dispatch_catalog_footprint {F}(s t:state 64 F)ev rec op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static Fetch M Fr Low Gap St Call;set(en:=dispatch_entry s op).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros z r Run Good;unfold opcode_effect_check in Static;destruct(dispatch_route op dispatcher)as[[depth[p|]]|]eqn:R in Static;try discriminate Static.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(stack_phrase_catalog_footprint p en z ev rec fuel r Static M Fr (startup_stack_data s en ev rec eq_refl St)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal (@memory_globals F) End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
End Qz1910.

Module Qz1911.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qz13fe Qz13fd Qzf0e Qz140e.
Lemma heap_dispatch_frame_catalog {F}(s t:state 64 F)ev rec hp op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory z a=memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal (@memory_globals F) End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
change(w2n heap_limit)with scratchStart in Hi;exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.


Theorem push_frame_catalog_footprint {F}(s t:state 64 F)ev rec hp b:
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St Hp Hi.
apply(heap_dispatch_frame_catalog s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r;exact(push_dispatch_catalog b (dispatch_entry s(n2w b)) z ev rec hp r Range eq_refl M Fr St Hp Hi).
Qed.
End Qz1911.

Module Qz1912.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzd5 Qzf18 Qzb4 Qz506.
Import Qz13fe Qz13fd Qzf0e.
Import Qzf46 Qzf48.
Theorem calldata_suffix_catalog_footprint {F}(s t:state 64 F)ev rec hp r:
mapped s ->frame_record ev ->
startup_stack s ev rec ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(calldata_suffix,s)=(r,t) ->finish_or_error r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr (V & C & B & Stack) Hp Hi Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\
w2n hp+32<=w2n heap_limit /\evaluate(calldata_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_allocated_order s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_alloc_exception_order s t hp ex M Hp Hi Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)32 /\evaluate(calldata_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_return_order x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_buffer_exception_order x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:startup_stack u ev rec).
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(stack_phrase_catalog_footprint calldata_push_end u z ev rec 2 r calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as(St & Keys & Low).
pose proof(eq_trans End Last)as Exit;split;[exact(startup_stack_data z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n heap_limit)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
Qed.
End Qz1912.

Module Qz1913.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzd5 Qzf18 Qzb4 Qz506.
Import Qz13fe Qz13fd Qzf0e.
Import Qzf46 Qzf48.
Import Qz1912 Qzf49 Qz785 Qzf43 Qz505.
Definition heap_stack_observation {F}(origin x:state 64 F) ev rec (hp:word 64):=
startup_stack x ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=w2n hp ->memory x a=memory origin a.
Lemma heap_stack_observation_data {F}(origin x y:state 64 F) ev rec hp:
memory_globals y=memory_globals x ->heap_stack_observation origin x ev rec hp ->heap_stack_observation origin y ev rec hp.
Proof.
intros Same (S & K & W);split;[exact(startup_stack_data x y ev rec Same S)|split].
- intros k InK;rewrite(f_equal snd Same:globals y=globals x);exact(K k InK).
- intros a Low;rewrite(f_equal fst Same:memory y=memory x);exact(W a Low).
Qed.
Theorem calldata_body_catalog {F}(s t:state 64 F) ev rec hp r:
mapped s ->frame_record ev ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->startup_stack s ev rec ->
evaluate(function_body guestFn_op_calldataload,s)=(r,t) ->launch_flow r ->heap_stack_observation s t ev rec hp.
Proof.
intros M Fr Hp Hi St Run Flow;set(root:=function_body guestFn_op_calldataload)in *.
set(P:=fun x=>heap_stack_observation s x ev rec hp).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y E _ _;exact(heap_stack_observation_data s x y ev rec hp E)).
assert(Join:forall x y,P x ->heap_stack_observation x y ev rec hp ->P y).
{ intros x y(_ & K & W)(Sy & Ky & Wy);exact(conj Sy(conj(fun k I=>eq_trans(Ky k I)(K k I))(fun a L=>eq_trans(Wy a L)(W a L)))). }
assert(Short:forall x y:state 64 F,stack_catalog_observation x ev rec y ->heap_stack_observation x y ev rec hp).
{ intros x y(S & K & W);split;[exact S|split;[exact K|intros a Low;apply W;change(w2n heap_limit)with scratchStart in Hi;lia]]. }
refine(framed_invariant_check root s P Move _ _ _ _ M root Qzf49.calldata_load_checked s r t
(reached_root _ _) (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Run Flow).
- intros q Ch x out z At L E Good;apply orb_true_iff in Ch as[Spec|Chk];apply(Join x z L).
+ unfold ProofBatch0057.Qzf49.chosen_calldata in Spec;destruct(classical_dec _)as[->|];[|discriminate].
assert(Hx:heap_ptr_at x hp)by(unfold heap_ptr_at;rewrite(proj1(proj2 L)) by(apply in_or_app;right;now left);exact Hp).
destruct out as[o|];[|exfalso;exact(Qzf49.calldata_suffix_exits x z E)].
apply(calldata_suffix_catalog_footprint x z ev rec hp (Some o)(path_mapped _ _ _ _ M At) Fr (proj1 L) Hx Hi E);destruct o;exact Good || contradiction.
+ apply Short;exact(stack_phrase_catalog_footprint q x z ev rec 2 out Chk (path_mapped _ _ _ _ M At) Fr (proj1 L) E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt out z At L Enter E Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
refine(heap_stack_observation_data s x z ev rec hp _ L). exact(arithmetic_reader_sound 5 f Read vs body ls rt Look (set_locals ls(dec_clock x)) z out (proj1 Mx) E).
+ refine(checked_function_invocation root s P Move stack_effect _ M 2 site f args Write Here).
intros site' g argv C H' x body ls rt out z At L Enter E Good.
apply(Join x z L),Short.
exact(stack_call_catalog_observation root s x ev rec M Fr site' g argv C H' x body ls rt out z At
(conj(proj1 L)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Enter E Good).
Qed.
End Qz1913.

Module Qz1914.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import extra.
Import Qz1e Qz15 Qz483 Qza1.
Import Qz1413 Qzf45 Qz1410 Qz1412 Qzf0e Qz13fd Qz166.
Import Qz1913 Qz1414 Qz1911 Qzf46 Qz9b Qz1a0.
Local Transparent dispatcher guest_table.
Lemma calldata_route_entry:
(exists cost,dispatch_route (n2w 53) dispatcher=Some(cost,Some(nullary_leaf(strlit "op_calldataload")))) /\
lookup_code guest_table (strlit "op_calldataload") (@nil(panSem.v 64))=Some(function_body guestFn_op_calldataload,(FEMPTY,One)).
Proof.
split;[vm_compute;eexists;reflexivity|].
unfold lookup_code;match goal with |-context[FLOOKUP guest_table ?f]=>match goal with |-_=Some(?p,_) =>
assert(H:FLOOKUP guest_table f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem calldata_frame_catalog {F}(s t:state 64 F)ev rec hp:
eval s frame_opcode_fetch=Some(ValWord(n2w 53)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi;apply(heap_dispatch_frame_catalog s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r Run Good;set(en:=dispatch_entry s(n2w 53))in *;destruct calldata_route_entry as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>heap_stack_observation s x ev rec hp) r Route Look eq_refl M
(fun x y=>heap_stack_observation_data s x y ev rec hp));[|exact Run|exact Good].
intros t' out Body Flow;apply(calldata_body_catalog (set_locals FEMPTY(dec_clock en)) t' ev rec hp out M Fr Hp Hi St Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Qz1914.

Module Qz1915.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qzd Qzf Qz1e3 Qz1d0 Qz49d Qz95.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz49e Qz49f Qz4a1 Qz2d9 Qz2d7 Qz18f Qz49c Qz12c.
Import Qz4a2 Qz4a3.
Import asm.
Import Qz4a4 Qz499 Qzb Qz8e Qz129 Qz472.
Import Qzc4 Qz190 Qz12b Qza0 Qz483 Qz9c.
Local Abbreviation guard_body:=(function_body guestFn_require_not_static).
Definition static_msg_flag:exp 64:=panLang.Load One (Op Add[frame_slot 112;panLang.Const(n2w 144)]).
Definition static_message {F}(s:state 64 F)ev msg flag:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memaddrs s(ev+n2w 112)%w /\gas_cell s ev 112=panSem.Word msg /\
memaddrs s(msg+n2w 144)%w /\gas_cell s msg 144=panSem.Word flag /\flag<>n2w 0.
Lemma static_flag_read {F}(s:state 64 F)ev msg flag:
static_message s ev msg flag ->eval s static_msg_flag=Some(ValWord flag).
Proof.
intros(Ev & D & M & Dm & Cell & NZ);pose proof(frame_slot_read s ev 112 msg Ev D M)as Read.
unfold static_msg_flag;cbn[eval extra.OPT_MMAP];rewrite Read.
change(mem_load One (word_add msg (word_add(n2w 144)(n2w 0))) (memaddrs s)(memory s)(structs s)=Some(ValWord flag)).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _)as[Ok|Bad];[unfold gas_cell in Cell;rewrite Cell;reflexivity|contradiction].
Qed.
Lemma static_guard_exit {F}(s:state 64 F)ev msg flag:
static_message s ev msg flag ->
evaluate(guard_body,s)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 8))),empty_locals s) \/
evaluate(guard_body,s)=(Some Error,s).
Proof.
intros S;pose proof(static_flag_read _ _ _ _ S)as Read;destruct S as(_ & _ & _ & _ & _ & NZ).
assert(G:eval s(Cmp NotEqual static_msg_flag(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Read;cbn[ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
change guard_body with (Seq(If(Cmp NotEqual static_msg_flag(panLang.Const(n2w 0)))(Raise(strlit "EvmErr")(panLang.Const(n2w 8)))panLang.Skip)(panLang.Return(panLang.Const(n2w 0)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord bool_decide negb].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(eshapes s)(strlit "EvmErr"));[destruct(_ && _)%bool|];auto.
Qed.
Definition static_check:prog 64:=panLang.Call(Some(None,None))(strlit "require_not_static")[].
Lemma nullary_lookup (f:mlstring)(body:prog 64):
FLOOKUP guest_table f=Some([],(body,One)) ->lookup_code guest_table f ([]:list(panSem.v 64))=Some(body,(FEMPTY,One)).
Proof. unfold lookup_code;intros Fn;rewrite Fn;repeat match goal with |-context[bool_decide ?P]=>let B:=fresh in assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. Qed.
Theorem static_prefix_exit {F}(s t:state 64 F) ev msg flag tail r:
code s=guest_table ->static_message s ev msg flag ->evaluate(Seq static_check tail,s)=(r,t) ->finish_or_error r ->
r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\state_frame t=state_frame s.
Proof.
intros Code Static Run Good;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn static_check)in Run;cbn[static_check evaluate_body extra.OPT_MMAP]in Run.
assert(Fn:lookup_code guest_table(strlit "require_not_static")([]:list(panSem.v 64))=Some(guard_body,(FEMPTY,One)))by(apply nullary_lookup;vm_compute;reflexivity).
rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(static_guard_exit (set_locals FEMPTY(dec_clock s))ev msg flag Static)as[R|R];rewrite R in Run;injection Run as <- <-;[split;reflexivity|contradiction].
Qed.
End Qz1915.

Module Qz1916.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf19 Qz9db Qz99 Qz197 Qz190 Qz36b.
Import Qz13e9 Qz13d7 Qz122e Qz122f Qz3c6 Qzf0e.
Lemma suspended_bank_store {F}(s t:state 64 F)ev rec parent base cap dst a e r:
frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 232=panSem.Word cap ->
w2n base<=w2n dst ->w2n dst+32<=w2n base+32*w2n cap ->
eval s a=Some(ValWord dst) ->(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
suspended_stack_state s ev rec parent ->evaluate(panLang.Store a e,s)=(r,t) ->
suspended_stack_state t ev rec parent /\gas_cell t ev 8=panSem.Word base /\gas_cell t ev 232=panSem.Word cap.
Proof.
intros Fr Fp Gap Above Ptr Cap Lo Hi A Width ((Ev & C & Empty & Stack) & Bank & P) E.
destruct Stack as(b & h & c & fp & top & B & H & K & Size & Limit & Floor & Fit & T & FpKey & FL & FT & Top).
rewrite Ptr in B;injection B as <-;rewrite Cap in K;injection K as <-.
destruct Bank as(b' & c' & top' & B & K & T' & Below & Apart).
rewrite Ptr in B;injection B as <-;rewrite Cap in K;injection K as <-;rewrite T in T';injection T' as <-.
destruct(bounded_store_effect a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia) ltac:(intros v Read;pose proof(Width v Read);lia) E)as(Gl & Keep).
assert(Header:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|rewrite (Header 8 ltac:(lia)),(Header 232 ltac:(lia));auto].
split;[|split].
- split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
exists base,h,cap,fp,top;rewrite (Header 8 ltac:(lia)),(Header 16 ltac:(lia)),(Header 232 ltac:(lia)),Gl;repeat split;try assumption;lia.
- exists base,cap,top;rewrite (Header 8 ltac:(lia)),(Header 232 ltac:(lia)),Gl;auto 7.
- apply(holds_local _ (memory s)(memory t));[|exact P];intros addr In.
pose proof(suspended_location parent ev rec addr Fp Gap Above In);apply Keep;unfold outside_interval;lia.
Qed.
Lemma suspended_swap_return {F}(s t:state 64 F)ev rec parent i j sp rv:
mapped s ->frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
suspended_stack_state s ev rec parent ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
suspended_stack_state t ev rec parent.
Proof.
intros M Fr Fp Rec Above I J Height Li Lj Live Run;pose proof Live as((Ev & _ & _ & St) & _);pose proof St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
rewrite Height in Ht;injection Ht as <-.
assert(Rd:forall k v,List.In k [8;16] ->gas_cell s ev k=panSem.Word v ->eval s(gas_load(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(frame_slot_read s ev k v Ev);[apply(scalar_frame_access s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & A1 & B1 & ->).
change(eval s(gas_load(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto) Height)in A1;injection A1 as <-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & A2 & B2 & ->).
change(eval s1(gas_load(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(gas_load(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto) Ptr).
rewrite D in A2;injection A2 as <-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & A3 & B3 & ->).
change(eval s2(swap_address(strlit "i"))=Some v3)in A3.
assert(Sa:has_word s2(strlit "stk")base)by(apply bind_same).
assert(Sh:has_word s2(strlit "sp")sp)by(apply bind_other;[discriminate|apply bind_same]).
assert(Si:has_word s2(strlit "i")i)by(unfold s2,s1;repeat apply bind_other;try discriminate;exact I).
rewrite(swap_address_value s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as <-.
set(pa:=swap_pointer base sp i);set(pb:=swap_pointer base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4 & u4 & A4 & B4 & ->).
change(eval s3(swap_address(strlit "j"))=Some v4)in A4.
assert(Sj:has_word s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply bind_other;try discriminate;exact J).
assert(Sa3:has_word s3(strlit "stk")base)by(apply bind_other;[discriminate|exact Sa]).
assert(Sh3:has_word s3(strlit "sp")sp)by(apply bind_other;[discriminate|exact Sh]).
rewrite(swap_address_value s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as <-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va & u5 & ReadA & B5 & ->).
pose proof(quad_setup_width _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb & u6 & ReadB & B6 & ->).
pose proof(quad_setup_width _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(return_after_store _ _ _ _ _ _ B6)as(u & WriteA & After);destruct(return_after_store _ _ _ _ _ _ After)as(z & WriteB & End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(swap_pointer_bounds base sp i cap ev Gap Size Li)as(LoA & HiA);destruct(swap_pointer_bounds base sp j cap ev Gap Size Lj)as(LoB & HiB).
assert(Bound:forall k,w2n k<w2n sp ->w2n(swap_pointer base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold swap_pointer;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
destruct(suspended_bank_store s6 u ev rec parent base cap pa _ _ None Fr Fp Rec Above Ptr Cap LoA (Bound i Li) A ltac:(intros v H;rewrite VB in H;injection H as <-;exact WidthB) Live WriteA)as(Lu & Pu & Cu).
destruct(store_keeps_bindings _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(suspended_bank_store u z ev rec parent base cap pb _ _ None Fr Fp Rec Above Pu Cu LoB (Bound j Lj) B ltac:(intros v H;rewrite VA in H;injection H as <-;exact WidthA) Lu WriteB)as(Lz & _).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-;exact Lz|discriminate End].
Qed.
End Qz1916.

Module Qz1917.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzd5 Qzf18 Qzb4 Qz506.
Import Qz11 Qz166 Qz6eb Qz6ec Qz6f5.
Import Qz257 Qzf0e Qz13e9 Qz13d9 Qz13ea Qzf1a Qzf1d Qz274 Qz203.
Lemma suspended_immediate_body {F}(s t:state 64 F)ev rec parent hp nbytes r:
mapped s ->frame_record ev ->frame_record parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
suspended_stack_state s ev rec parent ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->suspended_stack_state t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size (Stack & Bank & Packet) Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(suspended_phrase_flow (push_charge nbytes) s u ev rec parent 1 _ (push_charge_checked nbytes) M Fr Fp Gap Above Stack Bank Packet E Good).
- pose proof(suspended_phrase_flow (push_charge nbytes) s u ev rec parent 1 _ (push_charge_checked nbytes) M Fr Fp Gap Above Stack Bank Packet E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
exact(suspended_immediate_suffix u t ev rec parent hp nbytes r (mapped_preserved _ _ _ _ E M) Fr Fp Low Gap Above (eq_trans Ptr Hp) Hi A Size Lu Run Good).
Qed.
Theorem suspended_immediate_dispatch {F} b (s t:state 64 F)ev rec parent hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->frame_record parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
suspended_stack_state s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
suspended_stack_state t ev rec parent.
Proof.
intros Range O M Fr Fp Low Gap Above Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
apply(stack_state_data u t ev rec parent End);exact(suspended_immediate_body en u ev rec parent hp _ result M Fr Fp Low Gap Above Hp Hi A Size Live Body G).
Qed.
Theorem suspended_placed_byte_frame {F}(s t:state 64 F)ev rec parent hp b:
placed_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->frame_record parent ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->suspended_stack_state s ev rec parent ->
evaluate(frame_dispatch_call,s)=(None,t) ->suspended_stack_state t ev rec parent.
Proof.
intros Test Fetch M Fr Fp Low Gap Above Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(suspended_stack_frame_call s t ev rec parent _ 3 Static Fetch M Fr Fp Gap Above Live Call). }
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
set(en:=dispatch_entry s (n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->suspended_stack_state z ev rec parent).
{ intros z r Run Good;exact(suspended_immediate_dispatch b en z ev rec parent hp r (conj A B) eq_refl M Fr Fp Low Gap Above Hp Hi Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(stack_state_data u t ev rec parent (f_equal (@memory_globals _)End)).
exact(suspended_exception entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
Qed.
End Qz1917.

Module Qz1918.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf19 Qz9db Qz99 Qz197.
Import Qz4a1 Qz49e Qzeec Qzf1a Qz11 Qz190 Qz36b.
Import asm.
Import lemmas.
Import Qzf3d Qz11c0 Qz11be Qz11c2 Qzf1c Qz11c1.
Import Qz13e9 Qz13d9 Qz1916 Qz1917 Qz274 Qz203 Qzf1d Qzf40.
Import Qz1915.
Definition static_guard_bytes:list N:=[85;93;240;245;255].
Definition guarded_leaf (f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
Lemma static_guard_routes b:List.In b static_guard_bytes ->exists f tail,
Qzf1c.routed_leaf b=Some(guarded_leaf f) /\
lookup_code guest_table f ([]:list(panSem.v 64))=Some(Seq static_check tail,(FEMPTY,One)).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:lazymatch goal with
| |- context[Qzf1c.routed_leaf 85]=>exists(strlit "op_sstore")
| |- context[Qzf1c.routed_leaf 93]=>exists(strlit "op_tstore")
| |- context[Qzf1c.routed_leaf 240]=>exists(strlit "op_create")
| |- context[Qzf1c.routed_leaf 245]=>exists(strlit "op_create2")
| |- context[Qzf1c.routed_leaf 255]=>exists(strlit "op_selfdestruct")end.
all:eexists;split;[vm_compute;reflexivity|apply nullary_lookup;vm_compute;reflexivity].
Qed.
Theorem static_write_dispatch {F} b(s t:state 64 F)ev msg flag r:
List.In b static_guard_bytes ->has_word s(strlit "op")(n2w b) ->code s=guest_table ->
static_message s ev msg flag ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\state_frame t=state_frame s.
Proof.
intros Byte Op Code Static Run Good;destruct(static_guard_routes b Byte)as(fn & tail & L & Fn).
unfold Qzf1c.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s Op)as(_ & Path & _);rewrite Path in Run.
unfold guarded_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s))in *.
destruct(evaluate(Seq static_check tail,en))as[[o|]u]eqn:Body;[destruct o|];try solve[injection Run as <- <-;contradiction].
- destruct(static_prefix_exit en u ev msg flag tail _ Code Static Body Logic.I)as[Bad _];discriminate.
- injection Run as <- <-;destruct(static_prefix_exit en u ev msg flag tail _ Code Static Body Good)as[Tag Eq];split;[exact Tag|exact Eq].
Qed.
End Qz1918.

Module Qz1919.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import asm.
Import panLang.
Import Qzc4 Qz9d Qz280 Qz2db Qz207 Qz202 Qz2de Qz96 Qz9c Qz474 Qz6f Qzeb Qz2df Qz203 Qz274.
Import lemmas.
Import Qz197 Qz1e5 Qz8e Qzb1 Qz8a Qzec.
Import Qzef1 Qz1915.
Local Opaque guest_table evaluate dispatcher.

Lemma rejecting_plain_call f args tail params b sh:
FLOOKUP guest_table f=Some(params,(b,sh)) ->rejects_empty_stack b ->
rejects_empty_stack(Seq(Call(Some(None,None))f args)tail).
Proof.
intros Fn Body F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I || reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_ && _)%bool;[|split;exact I || reflexivity];destruct(clock st=?0);[split;exact I || reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(Body F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No & Same);try contradiction No;split;exact I || exact Same.
Qed.

Lemma rejecting_local k sh e tail:rejects_empty_stack tail ->rejects_empty_stack(Dec k sh e tail).
Proof.
intros Body F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval st e);[destruct(bool_decide _)|];try solve[split;exact I || reflexivity].
lazymatch goal with |-context[evaluate(tail,?en)]=>pose proof(Body F en C Empty)as Out;
destruct(evaluate(tail,en))as[r z]end;exact Out.
Qed.

Definition static_reader(f:mlstring):bool:=bool_decide(f=strlit "require_not_static").
Lemma guard_call_frame {F}(s t:state 64 F)r:code s=guest_table ->evaluate(static_check,s)=(r,t) ->
state_frame t=state_frame s /\forall v,r<>Some(panSem.Return v).
Proof.
intros C Run;split.
- eapply(@read_only_observation F _ (fun x:state 64 F=>x)static_reader _ static_check ltac:(vm_compute;reflexivity) s t r C Run).
Unshelve.
intros f H;unfold static_reader in H;apply bool_decide_spec in H;subst f;intros vs p ls sh L.
assert(Fn:FLOOKUP guest_table(strlit "require_not_static")=Some([],(function_body guestFn_require_not_static,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
exact(@read_only_observation F _ (fun x:state 64 F=>x)(fun _=>false)
ltac:(intros f H;discriminate H) (function_body guestFn_require_not_static) eq_refl).
- intros v ->;unfold static_check in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls sh]]|]in Run;[|discriminate Run];destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[res|]u]in Run;[destruct res|];try discriminate Run.
destruct(bool_decide _)in Run;discriminate Run.
Qed.

Lemma rejecting_static_prefix tail:rejects_empty_stack tail ->rejects_empty_stack(Seq static_check tail).
Proof.
intros Body F s C Zero;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(static_check,s))as[r u]eqn:Guard.
destruct(guard_call_frame s u r C Guard)as(Same & Bad).
destruct r as[r|].
- destruct r;split;first[exact I|exact Same|exact(False_rect _ (Bad _ eq_refl))].
- assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)C).
assert(Zu:eval u(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(state_frame u)(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
pose proof(Body F u Cu Zu)as Out;destruct(evaluate(tail,u))as[v z];exact(conj(proj1 Out)(eq_trans(proj2 Out)Same)).
Qed.

Fixpoint rejection_check (fuel:nat)(p:prog 64):bool:=
if starts_stack_pop p then true else match fuel with O=>false|S d=>
match p with
| Dec _ _ _ tail=>rejection_check d tail
| Seq(Call(Some(None,None)) f args)tail=>
if bool_decide(f=strlit "require_not_static") && (match args with []=>true|_=>false end) then rejection_check d tail
else match FLOOKUP guest_table f with Some(_,(b,_))=>rejection_check d b|None=>false end
| _=>false end end.

Local Opaque starts_stack_pop rejects_empty_stack.
Lemma rejection_check_sound fuel p:rejection_check fuel p=true ->rejects_empty_stack p.
Proof.
revert p;induction fuel as[|d IH];intro p.
- change((if starts_stack_pop p then true else false)=true ->rejects_empty_stack p).
destruct(starts_stack_pop p)eqn:First;[intros _;exact(starts_pop_rejects p First)|discriminate].
- cbn[rejection_check];destruct(starts_stack_pop p)eqn:First;[intros _;exact(starts_pop_rejects p First)|].
destruct p;try solve[intro Bad;change(false=true)in Bad;discriminate Bad].
all:try solve[intro C;apply rejecting_local;exact(IH _ C)].
destruct p1;try discriminate.
match goal with k:option(option _ * option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _ && _)%bool eqn:G.
+ apply andb_true_iff in G as(Name & Args);apply bool_decide_spec in Name;subst.
destruct l;[intro C;apply rejecting_static_prefix;now apply IH|discriminate Args].
+ destruct(FLOOKUP guest_table _)as[[ps[b sh]]|]eqn:Fn;[intro C;exact(rejecting_plain_call _ _ _ _ _ _ Fn(IH b C))|discriminate].
Qed.

Definition rejecting_opcode (op:word 64):=match dispatch_route op dispatcher with
|Some(_,Some leaf)=>rejection_check 4 leaf|_=>false end.
Lemma rejecting_dispatch {F}(s t:state 64 F)op r:
rejecting_opcode op=true ->has_word s(strlit "op")op ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->
state_frame t=state_frame s.
Proof.
intros Check Arg C Zero Run;unfold rejecting_opcode in Check;destruct(dispatch_route op dispatcher)as[[d[p|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R s Arg)as(_ & Eq & _);rewrite Eq in Run.
pose proof(rejection_check_sound 4 p Check F s C Zero)as Out;rewrite Run in Out;exact(proj2 Out).
Qed.
End Qz1919.

Module Qz191a.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qz785 Qz505 Qza12 Qzf38 Qzf43.
Import Qz120e Qz120d Qz11f0.
Section Regions.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>indexed_stack_state x ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma indexed_stack_writer:
mapped start ->frame_record ev ->
forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Gx) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k (map strlit ["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(preserves_key_sound k 7 f ((proj1(forallb_forall _ _))Ks f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ split;[unfold active_child;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_placed x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width);exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Width Body Good). }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_lookup_handles x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(pop_lookup_handles (set_locals ls(dec_clock x)) z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr (lookup_handles_data x (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl) Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width).
exact(push_lookup_handles (set_locals ls(dec_clock x)) z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width (lookup_handles_data x (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl) Body Good).
Qed.
Lemma checked_indexed_regions (leaf:prog 64->bool) fuel:
mapped start ->frame_record ev ->
(forall p,leaf p=true ->preserves_phrase root start P p) ->
forall p,invariant_check (fun q=>leaf q ||checked_effects(effect_function stack_effect fuel)q)
(writes_or_reads(effect_function stack_effect fuel)) p=true ->preserves_phrase root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>indexed_stack_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first)).
refine(framed_invariant_check root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(indexed_stack_phrase_flow q x t ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Old (path_mapped _ _ _ _ M At) Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) E)as Eq.
exact(T x z Eq (proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) L).
+ exact(checked_function_invocation root start P T stack_effect (indexed_stack_writer M Fr) M fuel site f args Write Here).
Qed.
End Regions.
End Qz191a.

Module Qz191b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qz785 Qz505 Qza12 Qzf38 Qzf43.
Import Qz120e Qz120d Qz11f0.
Import Qz962 Qz1e5 Qz352 Qz960 Qzef0 Qz191a.
Import Qz4a1 Qz49e Qzf7e Qz120c Qz1ff Qz11e9.
Lemma operand_indexed_invocation {F} (site:prog 64)(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first f args cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->calls_here site f args ->
forall p ls rt r z,indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Qz1d0.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(indexed_stack_writer site s ev rec bs pl rows n bo arr tx log builder msg fence first M Fr site (strlit "stack_pop") args eq_refl Here s p ls rt r z (reached_root _ _) Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs & Args & Look & _);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look (set_locals ls(dec_clock s)) z ex (proj1 M) Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev & Cur & Empty & St) & Ix).
set(cont:=set_var (strlit "masked") v(set_locals(locals s)z)).
assert(At:binding_reaches s cont (strlit "masked")(strlit "to_address_masked")args)by(exists vs,p,ls,rt,v,z;rewrite(proj1 M);auto).
pose proof(operand_binding_lookup_handles s cont (strlit "masked")(strlit "to_address_masked")args ev 0 bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Ev At Ix)as Iz.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code (code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L0)as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev v (proj1 M) Ev ltac:(lia) Body)as(Gl & Mem).
assert(Header:forall i,i<=232 ->gas_cell z ev i=gas_cell s ev i)by(intros;unfold gas_cell;apply Mem;left;rewrite frame_slot_offset by lia;lia).
split;[|exact(lookup_handles_data cont z bs pl rows n bo arr tx log builder msg fence first Iz eq_refl eq_refl eq_refl)].
split;[unfold active_child;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|]]].
destruct St as(base & sp & cap & fp & top & P & H & C & Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.
End Qz191b.

Module Qz191c.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qz785 Qza12 Qzf38 Qzf43.
Import Qz120e Qz120d Qz11f0.
Import Qz962 Qz1e5 Qz352 Qz960 Qzef0 Qz191a.
Import Qz191b.
Import Qz505 Qzf17.
Fixpoint leading_pops (p:prog 64):N :=
match p with DecCall _ _ f _ q=>match operand_binding_price f with Some cost=>cost+leading_pops q|None=>0 end
|Seq a q=>if arithmetic_read_only(arithmetic_reader 3)a then leading_pops q else 0
|Dec _ _ _ q=>leading_pops q
| _=>0 end.
Lemma placed_height_bounds {F}(s:state 64 F)ev:placed_stack s ev ->stack_in_bounds s ev.
Proof. intros(base & h & cap & fp & top & _ & H & C & Le & Sz & _);unfold stack_in_bounds,cell_nat;rewrite H,C;cbn;lia. Qed.
Section Prefix.
Context {F:Type}(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Definition P (s:state 64 F):=indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma short_pop_prefix p:forall (s t:state 64 F)r,mapped s ->frame_record ev ->P s ->cell_nat s ev 16<leading_pops p ->
evaluate(p,s)=(r,t) ->finish_or_error r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(cell_nat st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_ =>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as <- <-;contradiction];
destruct(bool_decide _)in E;[|injection E as <- <-;contradiction];
lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;
destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as <- <-;
pose proof(IHp en last o M Fr (indexed_stack_transfer st en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Short Tail Flow)as Out;
match goal with |- P ?dst=>exact(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Out) end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>
cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(a,st))as[o u]eqn:A in E;
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) a R st u o (proj1 M) A)as Same;
pose proof(mapped_preserved _ _ _ _ A M)as Mu;
pose proof(indexed_stack_same_data st u ev rec bs pl rows n bo arr tx log builder msg fence first Same ltac:(now rewrite(proj2 Mu),(proj2 M)) (evaluated_byte_order _ _ _ _ A) Live)as Lu;
assert(H:cell_nat u ev 16=cell_nat st ev 16)by(unfold cell_nat,gas_cell;now rewrite (f_equal fst Same:memory u=memory st));
destruct o;[injection E as <- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia) E Flow)] end. }
cbn[leading_pops]in Short;destruct(operand_binding_price m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:Qz1d0.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:finish_or_error o ->P u).
{ exact(operand_indexed_invocation site st ev rec bs pl rows n bo arr tx log builder msg fence first m0 l cost Price M Fr (conj eq_refl eq_refl) body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:binding_reaches st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(operand_binding_height st cont m m0 l ev cost Price M Fr (proj1(proj1 Live)) (placed_height_bounds st ev (proj2(proj2(proj2(proj1 Live))))) At)as(_ & _ & Height & _).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as <- <-.
assert(Next:P cont)by(exact(indexed_stack_transfer u cont ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl (Kept Logic.I))).
pose proof(IHp cont last o (mapped_preserved _ _ _ _ Body M) Fr Next ltac:(lia) Tail Flow)as Last.
match goal with |- P ?dst=>exact(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Last)end.
- injection E as <- <-;match goal with |- P ?dst=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl (Kept Flow))end.
Qed.
End Prefix.
End Qz191c.

Module Qz191d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf38 Qzf33 Qzf19.
Import Qz120e Qz120c.
Lemma indexed_pc_store {F}(s t:state 64 F)ev rec a e r bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr A Width ((V & C & B & Stack) & G) E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(bounded_store_effect a e s t r (ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia) ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia) E)as(Gl & Keep).
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold gas_cell in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;rewrite Off by lia;lia.
Qed.
End Qz191d.

Module Qz191e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf38 Qzf33 Qzf19.
Import Qzf41 Qzf42 Qzf44 Qz785 Qz799 Qz509 Qz248 Qz798 Qz2da.
Definition jump_body (conditional:bool):prog 64:=function_body(if conditional then guestFn_op_jumpi else guestFn_op_jump).
Definition jump_dest_write(p:prog 64):bool:=match p with panLang.Store addr (RField 0 (Var Local k))=>
match frame_offset addr with Some w=>bool_decide(w=n2w 0) && bool_decide(k=strlit "dest")|_=>false end|_=>false end.
Definition jump_dest_helpers:=member_name(map strlit ["stack_pop";"charge_gas";"is_valid_jumpdest";"pc_add";"u256_is_zero"]).
Example jump_helpers_exclude_dest:forallb(excluded_entry jump_dest_write jump_dest_helpers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example jump_scoped_dest conditional:projection_store_scope jump_dest_write jump_dest_helpers FEMPTY(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Example jump_checked_dest conditional:invariant_check (fun q=>jump_dest_write q ||checked_effects(effect_function stack_effect 2)q)(writes_or_reads(effect_function stack_effect 2))(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Lemma jump_mark_shape p:jump_dest_write p=true ->p=panLang.Store(gas_addr(strlit "ev")0)(RField 0(Var Local(strlit "dest"))).
Proof.
destruct p;cbn[jump_dest_write];try discriminate.
lazymatch goal with |-context[match ?e with _=>_ end]=>destruct e end;try discriminate.
repeat first[match goal with |-context[match ?v with _=>_ end]=>destruct v eqn:? end|discriminate];intro H;apply andb_true_iff in H as(W & D);apply bool_decide_spec in W,D;subst.
match goal with A:frame_offset _=Some _ |- _=>unfold frame_offset in A;
repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end];injection A as ->;reflexivity end.
Qed.
Import Qz120e Qz191d Qz191a.
Theorem jump_body_indexed {F} conditional(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow.
refine(checked_indexed_regions _ s ev rec bs pl rows n bo arr tx log builder msg fence first jump_dest_write 2 M Fr _ _ (jump_checked_dest conditional) s r t(reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(indexed_pc_store x y ev rec _ _ res bs pl rows n bo arr tx log builder msg fence first Fr (gas_address_eval x _ ev 0 Ev) _ Live E).
exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest (jump_body conditional) FEMPTY (jump_scoped_dest conditional) s x _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Ch).
Qed.
End Qz191e.

Module Qz191f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819 Qz818.
Import Qz197 Qz1e2 Qzd12 Qzafd Qz505 Qza1 Qz1dd Qz2ef Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze0e Qze84 Qzd7f Qza01.
Import Qze85 Qzd78.
Import Qzfc5 Qz37c Qz5eb.
Import Qzf2c Qzf88 Qze02 Qz19f.
Import Qza12 Qzd7b Qze66.
Import Qza0c Qzf95 Qze32 Qzd80.
Import Qz1169 Qz116a.
Import Qz116b.
Import Qze6d Qzf0f Qzf8b Qzf96 Qzf8d Qze6a.
Import Qz116e Qz84d.
Import Qz116f.
Import Qzd97 Qzf12 Qzc45 Qzd79.
Import Qz1170 Qz1171.
Import Qzd81 Qz11e9 Qz11a8 Qz11b9 Qz769.
Import Qz11ea Qzeb2.
Import Qz120b Qzf33 Qzdff Qze74.
Lemma lookup_handles_below_heap {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
heap_ptr_at s hp ->heap_ptr_at t hp ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Pin P ((Rt & Cache & Idx) & Handles) Keys D B Keep.
pose proof Rt as(h & _ & _ & _ & H & Al & Lim & _ & _ & _ & Top & End & _).
unfold heap_ptr_at in H;rewrite Pin in H;injection H as <-.
split;[split;[apply(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt Pin P Al (conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(bounded_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply Keep]]|].
assert(Slots:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j Off;unfold load_table;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
Qed.
End Qz191f.

Module Qz1920.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzd5 Qzf18 Qzb4 Qz506.


Import Qzf38 Qzf33 Qzdff Qzf30 Qzd81 Qzf11 Qzf1f.
Import Qzf46.
Example calldata_end_checked:checked_effects(effect_function stack_effect 2)calldata_push_end=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz120e Qz191f Qz11e9.
Theorem calldata_suffix_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(calldata_suffix,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Good;pose proof Live as((V & C & B & Stack) & Ix).
pose proof Ix as((G & _ ) & _).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\
w2n hp+32<=w2n heap_limit /\evaluate(calldata_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_allocated_order s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_alloc_exception_order s t hp ex M Hp Hi Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)32 /\evaluate(calldata_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_return_order x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_buffer_exception_order x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(lookup_handles_below_heap s u bs pl rows n bo arr tx log builder msg fence first hp Hp);[unfold heap_ptr_at;now rewrite Gl|exact Ix|intros;now rewrite Gl|now rewrite(proj2 Mu),(proj2 M)|congruence|intros addr Bound;rewrite Outside by(left;exact Bound);now rewrite Mem]. }
pose proof(indexed_stack_phrase_flow calldata_push_end u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
apply(indexed_stack_same_data z t ev rec bs pl rows n bo arr tx log builder msg fence first (eq_trans End Last));[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qz1920.

Module Qz1921.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzd5 Qzf18 Qzb4 Qz506.


Import Qzf38 Qzf33 Qzdff Qzf30 Qzd81 Qzf11 Qzf1f.
Import Qzf46.
Import Qz22 Qzf47 Qzf44 Qzf48 Qz4cb Qz785 Qz27c.
Local Definition chosen_calldata (p:prog 64):bool:=if classical_dec(p=calldata_suffix) then true else false.
Local Definition data_leaf p:=chosen_calldata p ||checked_effects(effect_function stack_effect 2)p.
Local Definition data_call:=writes_or_reads(effect_function stack_effect 2).
Lemma calldata_load_checked:invariant_check data_leaf data_call (function_body guestFn_op_calldataload)=true.
Proof.
cbn[function_body guestFn_op_calldataload body];apply checked_binding_node;[vm_compute;reflexivity|apply checked_sequence_node].
- apply checked_leaf_node;unfold data_leaf;apply Bool.orb_true_iff;right;vm_compute;reflexivity.
- apply checked_declaration_node,checked_binding_node;[vm_compute;reflexivity|].
change(invariant_check data_leaf data_call calldata_suffix=true);apply checked_leaf_node;unfold data_leaf,chosen_calldata;destruct(classical_dec _);[reflexivity|contradiction].
Qed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(calldata_suffix,s)<>(None,t).
Proof.
intro E;unfold calldata_suffix in E;cbn[function_body guestFn_op_calldataload body]in E.
destruct(bind_done_state _ _ _ _ _ s t E)as(vs & p & ls & rt & v & u & z & _ & _ & _ & E1 & _).
destruct(bind_done_state _ _ _ _ _ _ _ E1)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & z2 & _ & _ & _ & E2 & _).
destruct(seq_done _ _ _ _ E2)as(mid & _ & E3).
destruct(bind_done_state _ _ _ _ _ _ _ E3)as(vs3 & p3 & ls3 & rt3 & v3 & u3 & z3 & _ & _ & _ & E4 & _).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(no_fallthrough p eq_refl u z3 E4)end.
Qed.
Import Qz120e Qz1920 Qz191a.
Theorem calldata_load_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_op_calldataload,s)=(r,t) ->launch_flow r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow;set(prog:=function_body guestFn_op_calldataload)in *.
refine(checked_indexed_regions prog s ev rec bs pl rows n bo arr tx log builder msg fence first chosen_calldata 2 M Fr _ prog calldata_load_checked s r t (reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;unfold chosen_calldata in Ch;destruct(classical_dec _)as[->|];[|discriminate].
destruct res as[o|];[|exfalso;exact(calldata_suffix_exits x y E)].
apply(calldata_suffix_indexed x y ev rec (Some o) bs pl rows n bo arr tx log builder msg fence first (path_mapped _ _ _ _ M At) Fr Live E);destruct o;exact Good || contradiction.
Qed.
End Qz1921.

Module Qz1922.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf33 Qzf39 Qzf38 Qzf0e.
Import Qz166 Qzf3a Qz165 Qz4c5.
Import Qzf45 Qzf49 Qzf4a Qzf4b Qzf40.
Import Qzf4c Qz191e Qz1921 Qz1415 Qz121a Qz1219 Qz120e.
Theorem indexed_load_jump_byte_frame {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
load_jump_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|exact(indexed_byte_frame s t ev rec b bs pl rows n bo arr tx log builder msg fence first Old Fetch M Fr Low Gap Live Call)].
apply(indexed_handler_frame_call s t ev rec (n2w b) bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=dispatch_entry s(n2w b))in *.
pose proof(indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
unfold load_or_jump in New;repeat rewrite orb_true_iff in New;destruct New as[[E|E]|E];apply N.eqb_eq in E;subst b.
- apply(nullary_indexed_dispatch en z (n2w 53)(strlit "op_calldataload")(function_body guestFn_op_calldataload) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(calldata_load_indexed entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(nullary_indexed_dispatch en z (n2w 86)(strlit "op_jump")(jump_body false) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(jump_body_indexed false entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(nullary_indexed_dispatch en z (n2w 87)(strlit "op_jumpi")(jump_body true) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(jump_body_indexed true entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.
End Qz1922.

Module Qz1923.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf33 Qzf39 Qzf38 Qzf0e.
Import Qz166 Qzf3a Qz165 Qz4c5.
Import Qzf45 Qzf49 Qzf4a Qzf4b Qzf40.
Import Qzf4c Qz191e Qz1921 Qz1415 Qz121a Qz1219 Qz120e.
Import Qz1922 Qz1406 Qz140c.
Import Qz191c Qz352.
Definition operand_handler (p:prog 64):option (mlstring*list(exp 64)):=
match p with Seq(panLang.Call(Some(None,None)) f args)(panLang.Return(panLang.Const w))=>if bool_decide(w=n2w 0)then Some(f,args) else None|_=>None end.
Lemma operand_handler_sound p f args:operand_handler p=Some(f,args) ->p=Seq(panLang.Call(Some(None,None))f args)(panLang.Return(panLang.Const(n2w 0))).
Proof.
destruct p;cbn[operand_handler];try discriminate;destruct p1;try discriminate.
repeat first[discriminate|match goal with |-context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:Z;[apply bool_decide_spec in Z;subst;intros[= <- <-];reflexivity|discriminate] end|match goal with |-context[match ?x with _=>_ end]=>destruct x end].
Qed.
Definition forwarded_count (p:prog 64):N:=
match operand_handler p with Some(f,_)=>match FLOOKUP guest_table f with Some(_, (b,_))=>leading_pops b|_=>0 end|_=>0 end.
Lemma forwarded_short {F}(en z:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
cell_nat en ev 16<forwarded_count p ->mapped en ->frame_record ev ->indexed_stack_state en ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(p,en)=(r,z) ->finish_or_error r ->indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short M Fr Live Run Good;unfold forwarded_count in Short;destruct(operand_handler p)as[[f args]|]eqn:Shape;[apply operand_handler_sound in Shape;subst p|lia].
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn;[|lia].

rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code en=guest_table)by exact(proj1 M);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:finish_or_error(Some o) ->indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first)by(exact(short_pop_prefix ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Short Body)).
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(indexed_stack_transfer u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(indexed_stack_transfer u);[reflexivity|exact(Kept Good)].
Qed.
Fixpoint nested_operand_count (p:prog 64):N:=match p with Dec _ _ _ q=>nested_operand_count q|_=>forwarded_count p end.
Lemma forwarded_handler_short {F}p:forall(en z:state 64 F) ev rec r bs pl rows n bo arr tx log builder msg fence first,
cell_nat en ev 16<nested_operand_count p ->mapped en ->frame_record ev ->indexed_stack_state en ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(p,en)=(r,z) ->finish_or_error r ->indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
induction p;intros en z ev rec r bs pl rows n bo arr tx log builder msg fence first Short M Fr Live Run Good;
try solve[eapply forwarded_short;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as <- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as <- <-.
pose proof(IHp entry u ev rec o bs pl rows n bo arr tx log builder msg fence first Short M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Tail Good)as Out.
eapply(indexed_stack_transfer u);[reflexivity|exact Out].
Qed.
Definition opcode_pop_prefix (op:word 64):N:=
match dispatch_route op dispatcher with Some(_,Some leaf)=>
match operand_handler leaf with Some(f,_)=>match FLOOKUP guest_table f with
|Some(_,(p,_))=>N.max(leading_pops p)(nested_operand_count p)|_=>0 end|_=>0 end|_=>0 end.
Theorem short_pop_frame {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:
cell_nat s ev 16<opcode_pop_prefix op ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short Fetch M Fr Low Gap Live Call;unfold opcode_pop_prefix in Short.
destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(operand_handler leaf)as[[f args]|]eqn:Name;[apply operand_handler_sound in Name;subst leaf|lia].
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn;[|lia].
apply(indexed_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;set(en:=dispatch_entry s op)in *.
destruct(dispatch_route_sound _ _ _ Route en eq_refl)as(_ & Path & _);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code en=guest_table)by exact(proj1 M);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:finish_or_error(Some o) ->indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ destruct(N.lt_ge_cases (cell_nat s ev 16)(leading_pops p))as[Direct|Rest].
- exact(short_pop_prefix ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr (indexed_stack_transfer s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Direct Body).
- assert(Forward:cell_nat s ev 16<nested_operand_count p)by lia;exact(forwarded_handler_short p entry u ev rec _ bs pl rows n bo arr tx log builder msg fence first Forward M Fr (indexed_stack_transfer s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body). }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(indexed_stack_transfer u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(indexed_stack_transfer u);[reflexivity|exact(Kept Good)].
Qed.
End Qz1923.

Module Qz1924.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz191c Qz1923 Qzf0e Qz962 Qz1e5 Qz352 Qz1e Qz15 Qza0 Qz505 Qza1 Qz1d0 Qz1dd Qzd Qzf Qz1e3 Qz96 Qz136 Qz483 Qzfa Qz165 Qz200 Qz1e2 Qzeec Qzef0 Qz960 Qz30f Qzb Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher.
Section Prefix.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->startup_stack s ev rec.
Hypothesis Data:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis Calls:forall site s f args cost,operand_binding_price f=Some cost ->mapped s ->frame_record ev ->calls_here site f args ->
forall p ls rt r z,P s ->Qz1d0.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->P z.
Local Lemma Same(s t:state 64 F):state_frame t=state_frame s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal (@memory_globals F)E)). Qed.
Lemma operand_prefix_preserves p:forall (s t:state 64 F)r,mapped s ->frame_record ev ->P s ->cell_nat s ev 16<leading_pops p ->
evaluate(p,s)=(r,t) ->finish_or_error r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(cell_nat st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_ =>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as <- <-;contradiction];
destruct(bool_decide _)in E;[|injection E as <- <-;contradiction];
lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;
destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as <- <-;
pose proof(IHp en last o M Fr (Same st en eq_refl Live) Short Tail Flow)as Out;
match goal with |- P ?dst=>exact(Same last dst eq_refl Out) end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>
cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(a,st))as[o u]eqn:A in E;
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) a R st u o (proj1 M) A)as Eq;
pose proof(mapped_preserved _ _ _ _ A M)as Mu;
pose proof(Data st u Eq Live)as Lu;
assert(H:cell_nat u ev 16=cell_nat st ev 16)by(unfold cell_nat,gas_cell;now rewrite (f_equal fst Eq:memory u=memory st));
destruct o;[injection E as <- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia) E Flow)] end. }
cbn[leading_pops]in Short;destruct(operand_binding_price m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:Qz1d0.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:finish_or_error o ->P u).
{ exact(Calls site st m0 l cost Price M Fr (conj eq_refl eq_refl) body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:binding_reaches st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(operand_binding_height st cont m m0 l ev cost Price M Fr (proj1(Stack st Live)) (placed_height_bounds st ev (proj2(proj2(proj2(Stack st Live))))) At)as(_ & _ & Height & _).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as <- <-.
assert(Next:P cont)by(exact(Same u cont eq_refl (Kept Logic.I))).
pose proof(IHp cont last o (mapped_preserved _ _ _ _ Body M) Fr Next ltac:(lia) Tail Flow)as Last.
match goal with |- P ?dst=>exact(Same last dst eq_refl Last)end.
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl (Kept Flow))end.
Qed.
Lemma forwarded_operand_call (en z:state 64 F)p r:
cell_nat en ev 16<forwarded_count p ->mapped en ->frame_record ev ->P en ->
evaluate(p,en)=(r,z) ->finish_or_error r ->P z.
Proof.
intros Short M Fr Live Run Good;unfold forwarded_count in Short;destruct(operand_handler p)as[[f args]|]eqn:Shape;[apply operand_handler_sound in Shape;subst p|lia].
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn;[|lia].

rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code en=guest_table)by exact(proj1 M);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:finish_or_error(Some o) ->P u)by(exact(operand_prefix_preserves p entry u _ M Fr (Same en entry eq_refl Live) Short Body)).
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
Lemma forwarded_operand_prefix p:forall(en z:state 64 F) r,
cell_nat en ev 16<nested_operand_count p ->mapped en ->frame_record ev ->P en ->
evaluate(p,en)=(r,z) ->finish_or_error r ->P z.
Proof.
induction p;intros en z r Short M Fr Live Run Good;
try solve[eapply forwarded_operand_call;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as <- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as <- <-.
pose proof(IHp entry u o Short M Fr (Same en entry eq_refl Live) Tail Good)as Out.
eapply(Same u);[reflexivity|exact Out].
Qed.
Theorem short_operand_dispatch(s t:state 64 F)op r:
cell_nat s ev 16<opcode_pop_prefix op ->has_word s(strlit "op")op ->mapped s ->frame_record ev ->P s ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros Short Op M Fr Live Run Good;unfold opcode_pop_prefix in Short.
destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(operand_handler leaf)as[[f args]|]eqn:Name;[apply operand_handler_sound in Name;subst leaf|lia].
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn;[|lia].
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Path & _);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code s=guest_table)by exact(proj1 M);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock s=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock s))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:finish_or_error(Some o) ->P u).
{ destruct(N.lt_ge_cases (cell_nat s ev 16)(leading_pops p))as[Direct|Rest].
- exact(operand_prefix_preserves p entry u _ M Fr (Same s entry eq_refl Live) Direct Body).
- assert(Forward:cell_nat s ev 16<nested_operand_count p)by lia;exact(forwarded_operand_prefix p entry u _ Forward M Fr (Same s entry eq_refl Live) Body). }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
End Prefix.
End Qz1924.

Module Qz1925.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qz785 Qz505 Qza12 Qzf38 Qzf43.
Import Qz120e Qz120d Qz11f0.
Import Qz962 Qz1e5 Qz352 Qz960 Qzef0 Qz191a.
Import Qz4a1 Qz49e Qzf7e Qz120c Qz1ff Qz11e9.
Import Qz1924 Qz13fe Qz1410 Qz1412 Qz13fd Qz1923 Qze04.
Lemma operand_catalog_invocation {F}(origin:state 64 F)(site:prog 64)(s:state 64 F)ev rec f args cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->calls_here site f args ->
forall p ls rt r z,swap_catalog_state origin s ev rec ->
Qz1d0.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
swap_catalog_state origin z ev rec.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(stack_call_catalog_observation site s origin ev rec M Fr site (strlit "stack_pop") args eq_refl Here s p ls rt r z (reached_root _ _) Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs & Args & Look & _);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look (set_locals ls(dec_clock s)) z ex (proj1 M) Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev & Cur & Empty & St) & Keys & Words).
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code (code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L0)as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev v (proj1 M) Ev ltac:(lia) Body)as(Gl & Mem).
assert(Header:forall i,i<=232 ->gas_cell z ev i=gas_cell s ev i)by(intros;unfold gas_cell;apply Mem;left;rewrite frame_slot_offset by lia;lia).
split.
2:{ split;[intros k In;rewrite Gl;exact(Keys k In)|intros a Low;rewrite Mem;[exact(Words a Low)|left;pose proof(proj1 Fr);lia]]. }
split;[unfold active_child;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|]]].
destruct St as(base & sp & cap & fp & top & P & H & C & Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.

Definition short_stack_at {F}(s:state 64 F)(op:word 8):=
exists ev,active_child s ev /\cell_nat s ev 16<opcode_pop_prefix(w2w op).
Theorem short_stack_frame_catalog {F}(s t:state 64 F)ev rec(op:word 8):
short_stack_at s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros(other & Active & Short) Fetch M Fr Low Gap St.
unfold active_child in Active;rewrite(proj1 St)in Active;injection Active as <-.
apply(dispatch_frame_from_catalog s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=dispatch_entry s(w2w op))in *.
refine(short_operand_dispatch ev rec (fun x=>swap_catalog_state s x ev rec) (fun x H=>proj1 H)
(fun x y=>swap_catalog_data s x y ev rec) _ en z (w2w op) r Short eq_refl M Fr
(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Run Good).
intros site x;exact(operand_catalog_invocation s site x ev rec).
Qed.
End Qz1925.

Module Qz1926.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf33 Qzf39 Qzf38 Qzf0e.
Import Qz166 Qzf3a Qz165 Qz4c5.
Import Qzf45 Qzf49 Qzf4a Qzf4b Qzf40.
Import Qzf4c Qz191e Qz1921 Qz1415 Qz121a Qz1219 Qz120e.
Import Qz1922 Qz1406 Qz140c.
Definition extended_indexed_byte b:=((b=?231)||(b=?232))||load_or_jump b.
Theorem extended_indexed_frame {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
extended_indexed_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|apply(indexed_load_jump_byte_frame s t ev rec b bs pl rows n bo arr tx log builder msg fence first ltac:(unfold load_jump_byte_check;now rewrite Old) Fetch M Fr Low Gap Live Call)].
apply(indexed_handler_frame_call s t ev rec (n2w b) bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=dispatch_entry s(n2w b))in *.
pose proof(indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
apply orb_true_iff in New as[Sw|Ex];[apply N.eqb_eq in Sw|apply N.eqb_eq in Ex];subst b.
- apply(nullary_indexed_dispatch en z (n2w 231)(strlit "op_swapn")(function_body guestFn_op_swapn) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(op_swapn_indexed entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(nullary_indexed_dispatch en z (n2w 232)(strlit "op_exchange")(function_body guestFn_op_exchange) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(op_exchange_indexed entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.
End Qz1926.

Module Qz1927.
Import Base.
Import words.
Import Qz1923 Qz1926 Qzf40 Qzfa.
Open Scope N_scope.
(* The list only selects which proof to compute. Check all 256 bytes. *)
Definition check_operands:list nat:=
[4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;
160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.
Definition empty_operand_alternative (b:N):bool:=
if List.existsb (Nat.eqb (N.to_nat b)) check_operands then
(0 <? opcode_pop_prefix(n2w b)) || extended_indexed_byte b || (b=?71) || (b=?74)
else extended_indexed_byte b || swap_byte_check b.
Example empty_operand_alphabet:forallb(fun i=>empty_operand_alternative(N.of_nat i))opcode_bytes=true.
Proof. vm_compute;reflexivity. Qed.
Theorem empty_residual_byte (b:word 8):opcode_pop_prefix(w2w b)=0 ->extended_indexed_byte(w2n b)=false ->
swap_byte_check(w2n b)=false ->w2n b=71 \/ w2n b=74.
Proof.
intros P E S;pose proof empty_operand_alphabet as All.
apply forallb_forall with(x:=N.to_nat(w2n b))in All.
- rewrite N2Nat.id in All;unfold empty_operand_alternative in All;change(opcode_pop_prefix(n2w(w2n b))=0)in P;rewrite P,E,S in All.
destruct(List.existsb _ _) in All;[|discriminate All].
cbn in All;apply orb_true_iff in All as[A|B];[left|right];now apply N.eqb_eq.
- unfold opcode_bytes;apply in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End Qz1927.

Module Qz1928.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf0e Qz13fd Qz1910 Qz1911 Qz9b Qz1a0 Qze14.
Import Qz1412 Qz1414 Qz1914 Qz1417.
Definition driver_stack_placed {F}(s:state 64 F):=exists ev rec,frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\startup_stack s ev rec.
Definition priced_stack_opcode (op:word 8):=opcode_effect_check stack_effect 3(w2w op)=true \/95<=w2n op<=127 \/144<=w2n op<=159 \/w2n op=53 \/ (exists conditional,w2n op=jump_byte conditional) \/exists exchange,w2n op=extended_swap_byte exchange.
Import Qzef1 Qzc4 Qz1410 Qz1915 Qz1918 Qz1919.
Definition early_dispatch_exit {F}(s:state 64 F)(op:word 8):=
(rejecting_opcode(w2w op)=true /\eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0))) \/
(List.In (w2n op) static_guard_bytes /\exists owner msg flag,static_message s owner msg flag).
Import Qz1925.
Definition priced_stack_at {F}(s:state 64 F)(op:word 8):=priced_stack_opcode op \/early_dispatch_exit s op \/short_stack_at s op.

Import Qz1927 Qz1926 Qz1923 Qzf40 Qzf1d Qzf4c Qz352.
Theorem unpriced_operands {F}(s:state 64 F)(op:word 8)ev:
~priced_stack_at s op ->active_child s ev ->
opcode_pop_prefix(w2w op)<=cell_nat s ev 16 /\
(cell_nat s ev 16=0 ->List.In(w2n op)[71;74]).
Proof.
intros No Ev.
assert(Enough:opcode_pop_prefix(w2w op)<=cell_nat s ev 16).
{ apply N.nlt_ge;intro Short;apply No;right;right;exists ev;auto. }
split;[exact Enough|intro Zero].
assert(P:opcode_pop_prefix(w2w op)=0)by lia.
destruct(extended_indexed_byte(w2n op))eqn:E.
- unfold extended_indexed_byte,load_or_jump in E.
repeat rewrite orb_true_iff in E;repeat rewrite N.eqb_eq in E.
exfalso;apply No;left;unfold priced_stack_opcode.
destruct E as[[A|A]|[[A|A]|A]].
+ right;right;right;right;right;exists false;exact A.
+ right;right;right;right;right;exists true;exact A.
+ right;right;right;left;exact A.
+ right;right;right;right;left;exists false;exact A.
+ right;right;right;right;left;exists true;exact A.
- destruct(swap_byte_check(w2n op))eqn:S.
+ exfalso;apply No;left;unfold swap_byte_check,placed_byte_check in S.
repeat rewrite orb_true_iff in S;repeat rewrite andb_true_iff in S;repeat rewrite N.leb_le in S.
destruct S as[Swap|[Push|Static]];unfold priced_stack_opcode;tauto.
+ destruct(empty_residual_byte op P E S)as[A|A];cbn;auto.
Qed.

Lemma early_exit_frame_catalog {F}(s t:state 64 F)ev rec (op:word 8):
early_dispatch_exit s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Check Fetch M Fr Low Gap St.
apply(dispatch_frame_from_catalog s t ev rec (w2w op) Fetch M Fr Low Gap St).
intros z r Run Good.
assert(Same:state_frame z=state_frame s).
{ destruct Check as[(Pop & Zero)|(Byte & owner & msg & flag & Static)].
- exact(rejecting_dispatch (dispatch_entry s(w2w op)) z (w2w op) r Pop eq_refl (proj1 M) Zero Run).
- exact(proj2(static_write_dispatch (w2n op)(dispatch_entry s(w2w op)) z owner msg flag r Byte eq_refl (proj1 M) Static Run Good)). }
apply(swap_catalog_data s s z ev rec);[exact(f_equal (@memory_globals F) Same)|].
exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
Qed.

Theorem priced_dispatch_footprint {F}(a out:state 64 F)ev rec hp(op:word 8):
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack a ev rec ->heap_ptr_at a hp ->w2n hp<=w2n heap_limit ->
evaluate(frame_dispatch_call,a)=(None,out) ->
startup_stack out ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\
forall p,w2n p+8<=w2n hp ->memory out p=memory a p.
Proof.
intros Test Fetch Ma Fr Low Gap St H Max Body.
destruct Test as[[Static|[Range|[Range|[Data|[(conditional & Byte)|(exchange & Byte)]]]]]|[Early|Short]].
- destruct(stack_dispatch_catalog_footprint a out ev rec (w2w op) 3 Static Fetch Ma Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- exact(push_frame_catalog_footprint a out ev rec hp (w2n op) Range Fetch Ma Fr Low Gap St H Max Body).
- destruct(swap_byte_catalog a out ev rec (w2n op) Range Fetch Ma
Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Data in Fetch.
exact(calldata_frame_catalog a out ev rec hp Fetch Ma Fr Low Gap St H Max Body).
- change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(jump_frame_catalog conditional a out ev rec Fetch Ma
Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(extended_swap_frame exchange a out ev rec Fetch Ma Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- destruct(early_exit_frame_catalog a out ev rec op Early Fetch Ma
Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- destruct(short_stack_frame_catalog a out ev rec op Short Fetch Ma Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
Qed.

Theorem placed_catalog_driver_return {F}(s t:state 64 F)rv lower (G:state 64 F->Prop):
let L:=fun u=>G u /\driver_stack_placed u in
mapped s ->L s ->(forall x y,state_frame y=state_frame x ->G x ->G y) ->
(forall x,G x ->exists hp,heap_ptr_at x hp /\w2n hp<=w2n heap_limit) ->
(forall x y hp,reached driver s frame_dispatch_call x ->evaluate(frame_dispatch_call,x)=(None,y) ->heap_ptr_at x hp ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->L a ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros L M Start Gf Heap Transfer Finish Other Run Limit.
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->L x ->L y).
{ intros x y E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
apply(driver_continuing_invariant L G s t rv lower Lf Gf Start (proj1 Start));[|exact Run|exact Limit].
intros x y j At Iter Work Time Before.
destruct(iteration_launch_results driver s x y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- destruct(Finish _ _ Site Done End Time (Lf _ _ Frame Before))as(R & [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+ intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word x fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection x)pc)in *.
pose proof(Lf x a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Next:L out).
{ destruct(classic(priced_stack_at a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
destruct La as(Ga & ev & rec & Fr & Low & Gap & St). destruct(Heap a Ga)as(hp & H & Max).
assert(Lift:startup_stack out ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(priced_dispatch_footprint a out ev rec hp op Test Fetch (path_mapped _ _ _ _ M Site) Fr Low Gap St H Max Body). }
destruct Lift as(S & K & W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qz1928.

Module Qz1929.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qz47e Qz47d Qzf54 Qzf4f Qz1e3 Qz47c Qz280 Qz22 Qz474 Qz275 Qz47b Qz2de Qzf55 Qzc4.
Import Qz178c Qzf56 Qz257.
Import Qz311 Qz99 Qz33d Qz483 Qz480 Qz143.
Import Qz18bb Qz18c0 Qzf20 Qzdfe Qz1a0 Qz9b Qza14.
Section RegisteredFinish.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition registered_frame_step(s t:state 64 F):=reg s ->reg t /\forall a,watch a ->memory t a=memory s a.
Lemma root_finish_registered(s t:state 64 F):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(root_finish,s)=(None,t) ->registered_frame_step s t.
Proof.
intros M Owned Room Run Reg;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(run_keeps_key k (fun _=>false) _ (root_finish,s)(proj1 M) Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(root_restore_memory _ _ Run)as Mem;split;[|intros;now rewrite Mem].
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
apply(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.
Definition finish_frame_sites(s:state 64 F)lower:=
(forall ep,evaluate(Qz47d.epilogue_call,s)=(None,ep) ->
eval s(gas_load(strlit "ev")160)<>Some(ValWord(n2w 0)) ->
~(exists w,eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)) ->
lower<=clock ep ->registered_frame_step s ep) /\
(forall en res z,reached frame_finish_select s Qz33d.finish_body en ->finish_or_error res ->
evaluate(Qz33d.finish_body,en)=(res,z) ->lower<=clock z ->registered_frame_step en z) /\
(forall h last exn,reached frame_finish_select s child_catch h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->
evaluate(child_catch,h)=(None,last) ->lower<=clock last ->registered_frame_step h last).
Theorem registered_finish_select(s t:state 64 F)lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->has_word s(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,s)=(None,t) ->lower<=clock t ->finish_frame_sites s lower ->registered_frame_step s t.
Proof.
intros M Owned Room Done Exec Cut (Rollback & Finish & Catch) Init.
set(G:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory s a).
assert(L:G s)by(split;[exact Init|reflexivity]).
assert(Transfer:forall x y,state_frame y=state_frame x ->G x ->G y).
{ intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Pass:forall x y,registered_frame_step x y ->G x ->G y).
{ intros x y Step (R & W);destruct(Step R)as(End & Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
assert(Time:forall p x r z,reached frame_finish_select s p x ->evaluate(p,x)=(r,z) ->lower<=clock z).
{ intros p x r z Site E;pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Exec,E in H;cbn[snd]in H;lia. }
change(G t);pose proof Exec as Run;pose proof(proj1 M)as C.
assert(On:eval s finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached frame_finish_select s finish_when_done s).
{ apply(reached_child _ _ _ _ _ _ (reached_root _ _));change(child_run(If finish_condition finish_when_done panLang.Skip)s finish_when_done s);
exact(branch_run _ _ _ _ _ On). }
change(evaluate(If finish_condition finish_when_done panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run.
rewrite choose_child_shape in Run,At.
destruct(seq_done _ _ _ _ Run)as(x & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Choice).
assert(E:G ep).
{ destruct(classic(eval s(gas_load(strlit "ev")160)=Some(ValWord(n2w 0))))as[Clean|Dirty].
- exact(Transfer s ep (clean_epilogue_state s ep C Clean Epi) L).
- destruct(classic(exists w,eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)))as[(w & Snap & Count)|Changes].
+ exact(Transfer s ep (matched_epilogue_state s ep w C Snap Count Epi) L).
+ apply(Pass s ep);[apply(Rollback ep Epi Dirty Changes);pose proof(evaluate_clock _ _ _ _ Choice);lia|exact L]. }
assert(Path:reached frame_finish_select s choose_child ep).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Epi]. }
unfold choose_child in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval ep kind_test)as[[[w]| |]|]eqn:Kind;try discriminate Choice.
pose proof(branch_run kind_test root_finish child_arm ep w Kind)as B.
destruct(negb _)eqn:Side.
- exact(Pass ep t(root_finish_registered ep t (path_mapped _ _ _ _ M Path) Owned Room Choice) E).
- pose proof(reached_child _ _ _ _ _ _ Path B)as Arm.
destruct(step_decl_path _ _ _ _ _ _ _ _ Arm Choice)as(v & u & [= <-] & Invoke & Body & ->).
destruct(normal_finish_invocation _ _ _ _ (path_code _ _ C _ _ Invoke) Invoke Body)as(en & Here & Entry & [(rv & z & Ret & Exit)|(exn & z & Throw & h & last & Caught & H & Err & Hand & End)]).
+ apply(Transfer z (leave_local ep u(strlit "err2")) Exit).
exact(Pass en z(Finish en (Some(panSem.Return rv)) z Here Logic.I Ret (Time _ _ _ _ Here Ret))(Transfer ep en Entry E)).
+ apply(Transfer last (leave_local ep u(strlit "err2")) End).
apply(Pass h last(Catch h last exn Caught Err Hand (Time _ _ _ _ Caught Hand)));apply(Transfer z h H).
exact(Pass en z(Finish en (Some(Exception(strlit "EvmErr")exn)) z Here eq_refl Throw (Time _ _ _ _ Here Throw))(Transfer ep en Entry E)).
Qed.
End RegisteredFinish.
End Qz1929.

Module Qz192a.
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
Theorem cold_catalog_grows_located {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,catalog_directory s hp dir parts records zones ->
catalog_address_floor dir records zones floor ->forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->w2n arr+128<=w2n(table_address ix) ->
forall b len,instance_segments ix b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M (h & parts & records & zones & os & fs & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Registered & IndexAway)
(Ptr & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds) Cold Stop Grow Accounts Key Dom Byte Pieces Ix.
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
pose proof(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow (or_introl eq_refl)Accounts(Pieces _ _ _ Dir Floor))as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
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
* split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- exact(joint_ready_frame s t hp top index Ready Grow Dom Byte (fun b len a S=>Ix index Name Ready Start b len S a)).
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj (N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
Theorem cold_catalog_grows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,catalog_directory s hp dir parts records zones ->
forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
forall b len,instance_segments ix b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Cat L Keep Stop Grow Accounts Key Dom Byte Pieces Ix.
exact(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm
M Cat L Keep Stop Grow Accounts Key Dom Byte (fun ps rs zs D _=>Pieces ps rs zs D) (fun ix N R _=>Ix ix N R)).
Qed.
Theorem cold_rollback_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp old fresh warm:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,catalog_directory s hp dir parts records zones ->
forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
forall b len,instance_segments ix b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog Layout Cold Keys Dom Byte Pieces Ix.
refine(cold_catalog_grows s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Catalog Layout Cold _ (N.le_refl _) (Keys _) (Keys _) Dom Byte Pieces Ix).
unfold heap_ptr_at;rewrite Keys;exact(proj1 Layout).
Qed.
End Qz192a.

Module Qz192b.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz192a Qz18bb Qz176f Qz1723 Qzd81 Qzdff Qzf20 Qz14d4 Qzd74 Qz14fd Qz1a0 Qzc42 Qza12 Qz18d2 Qz13fc Qz9b Qz1e Qz1210 Qz3c6 Qz819 Qzc45 Qzd7b Qzd78 Qz84d Qz89e Qzd80 Qz12c Qz136 Qzd71 Qzf.
Open Scope N_scope.

Section Footprint.
Context {F:Type}(s:state 64 F)(bs tx msg fence first dir hp:word 64)(owns:word 64->N->Prop).
Local Abbreviation bound os fs warm:=
(List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os /\
List.Forall2(represents_block_row s tx)tx_rows fs /\List.Forall2(represents_block_row s msg)message_access_rows warm).
Definition registered_read_cell (a:word 64):=
(exists os fs warm,bound os fs warm /\w2n bs+80<=w2n hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\reusable_instance_group s hp owns((os++fs)++warm) /\
lookup_layout_cell bs tx msg((os++fs)++warm)a) \/
(exists parts records zones b len,catalog_directory s hp dir parts records zones /\
directory_read_piece s hp dir parts records zones b len /\contained_word b len a) \/
(exists ix b len,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) /\
instance_ready s hp ix /\instance_segments ix b len /\contained_word b len a).

Lemma registered_read_below a:registered_read_cell a ->w2n a+8<=w2n hp.
Proof.
intros[(os & fs & ws & _ & B & T & H & Group & Cell)|[(ps & rs & zs & b & len & D & P & C)|(ix & b & len & Name & R & S & C)]].
- destruct Cell as[C|[C|[C|(r & b & len & In & S & C)]]];unfold contained_word in C;try lia.
destruct(proj1 Group r In)as((Low & _ & Str & Ready) & _).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Ready Low Str b len S);lia.
- pose proof(directory_piece_bounds _ _ _ _ _ _ D b len P);unfold contained_word in C;lia.
- pose proof(instance_span s hp ix b len R S);unfold contained_word in C;lia.
Qed.

Theorem registered_read_frame (t:state 64 F) pl rows n bo arr log buf ws floor packet bytes top:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,registered_read_cell a ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M (Group & Catalog) Ptr Stop Al Grow Keys Dom Byte Keep.
pose proof Group as(h & os & fs & warm & L).
assert(H:heap_ptr_at s h)by exact(proj1 L).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
change(owned_rollback_layout s bs tx msg fence first hp os fs warm owns)in L.
pose proof L as(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
assert(W:forall os fs warm,bound os fs warm ->reusable_instance_group s hp owns((os++fs)++warm) ->forall a,lookup_layout_cell bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros os0 fs0 warm0 Bound G a C;apply Keep;left;exists os0,fs0,warm0;split;[exact Bound|];repeat (split;[lia|]);exact(conj G C). }
split.
- destruct(runtime_group_snapshot s bs tx msg fence first hp owns Group H)as(os' & fs' & w' & B & T & A & Gr' & Recover).
exact(Recover t top Stop Al Grow (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) Dom Byte (W _ _ _ (conj B(conj T A)) Gr')).
- refine(cold_catalog_grows s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top os fs warm
M Catalog L _ Stop (proj1 Grow) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [B|[T|[Msg|(r & b & len & In & S & C)]]];apply(W _ _ _ (conj Block(conj Tx Warm)) Gr);unfold lookup_layout_cell;try tauto.
right;right;right;exists r,b,len;repeat split;try assumption;try apply C;apply in_or_app;auto.
+ intros ps rs zs D b len P a C;apply Keep;right;left;exists ps,rs,zs,b,len;auto.
+ intros ix Name Ready b len S a C;apply Keep;right;right;exists ix,b,len;auto.
Qed.
End Footprint.
End Qz192b.

Module Qz192c.
Import Qz84b Qz84d.
Import alignment.
Import Qzd78 Qz847 Qza01.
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
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qz819 Qzd7b Qz84b Qzd81 Qzd80 Qzdff Qze0e Qza01 Qzd5 Qza07.
Lemma message_prefix_region bs pl rows n bo arr tx log builder msg_fence first:
message_table_regions bs pl rows n bo arr tx log builder msg_fence first (n2w 88)(w2n bs+80-88).
Proof. left;left;do 5 right;auto. Qed.
Lemma table_segment_above_prefix {F}(s:state 64 F)hp r (bs:word 64) base len:
reusable_instance_ready s hp r ->instance_segments r base len ->
segment_apart(n2w 88)(w2n bs+80-88)base len ->w2n bs<=w2n base.
Proof.
intros(Base & Width & Wide & Rep) Seg Sep.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(Low & Pos & _).
unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;lia.
Qed.
Lemma runtime_below_block_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:

runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->

globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Seg [L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away _ _ b len (message_prefix_region bs pl rows n bo arr tx log builder fence first) Seg).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg Away);apply W;lia.
Qed.
End Qz192c.

Module Qz192d.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz192a Qz192b Qz18bb Qz192c Qz176f Qzd75 Qz1210 Qz1723 Qza0c Qz3c6 Qz150a Qz14ff Qz14d4 Qz176e Qz14fe Qz1e Qz9b Qz9f6 Qz18c0 Qzf20 Qz84d Qz1a0 Qzd78 Qza0 Qz136 Qzc45.
Import Qz14fd Qzc42 Qzdff Qz13fc Qzd81 Qz819.
Open Scope N_scope.
Theorem registered_heap_above {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes lo:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
owns(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k [strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n heap_limit ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M (G & Cat) Prefix Low Floor Arr Keys Dom Byte Words.
destruct G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact H).
assert(RowWords:forall items,reusable_instance_group s hp owns items ->
forall a,lookup_layout_cell bs tx msg items a ->memory t a=memory s a).
{ intros items Group a [C|[C|[C|(r & b & len & R & Seg & C)]]];unfold contained_word in C;try solve[apply Words;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg (Apart _ _ b len Prefix Seg)).
destruct Ready as(Base & _ & Str & Live).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Str b len Seg).
apply Words;lia. }
split.
- assert(G:runtime_tables_owning s bs tx msg fence first owns)by(exists hp,old,fresh,warm;exact L).
destruct(runtime_group_snapshot s bs tx msg fence first hp owns G H)as(os & fs & ws & _ & _ & _ & Group & Recover).
exact(Recover t hp Stop Al (conj(N.le_refl _)Max) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte (RowWords _ Group)).
- refine(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop (N.le_refl _) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs D Floors b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ D b len Piece);destruct D as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir ps rs zs floor Lists Floors b len Piece).
apply Words;unfold contained_word in C;lia.
+ intros ix Name Ready Start b len Seg a C.
pose proof(instance_span s hp ix b len Ready Seg).
apply Words;unfold contained_word in C;lia.
Qed.
End Qz192d.

Module Qz192e.
Import Base.
Import words.
Import string.
Import mlstring.
Import Qzeec Qzeeb.
Open Scope N_scope.
Definition blob_effect f:=stack_effect f ||bool_decide(f=strlit "calculate_blob_gas_price").
Example blob_opcode_checked:opcode_effect_check blob_effect 3(n2w 74)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz192e.

Module Qz192f.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qzd Qzf Qz1e3 Qz1d0 Qz49d Qz95.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz49e Qz49f Qz4a0.
Fixpoint primitive_evm_error_free (allow:mlstring->bool)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>primitive_evm_error_free allow a && primitive_evm_error_free allow b
|Dec _ _ _ q|While _ q=>primitive_evm_error_free allow q
|panLang.Call None f _|panLang.Call (Some(_,None)) f _=>allow f
|panLang.Call _ _ _=>false
|DecCall _ _ f _ q=>allow f && primitive_evm_error_free allow q
|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr"))
|panLang.Primitive _ _ _|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Lemma primitive_evm_error_free_sound {F} allow: (forall f,allow f=true ->@callee_avoids F f) ->
forall p,primitive_evm_error_free allow p=true ->@avoids_evm_error F p.
Proof.
intros Env p;induction p;intro B;cbn [primitive_evm_error_free] in B.
all:try solve[intros s t err C;exact(nonthrowing_loop_sound (_,s) B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)in E;[destruct(pan_primop _ _)in E;[destruct(is_valid_value _ _ _)in E|]|];discriminate E].
all:try solve[apply avoids_dec;auto|apply avoids_loop;auto|apply avoids_shared_store|apply avoids_external_call].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_seq;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_branch;auto].
all:try solve[apply avoids_foreign_raise;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_bound;auto].
destruct o as[[dst [[tag[key h]]|]]|];[discriminate B|apply avoids_plain_call;auto|apply avoids_tail_call;auto].
Qed.
Fixpoint primitive_evm_safe_callee (fuel:nat)(name:mlstring):bool:=
match fuel with O=>false|S k=>match FLOOKUP guest_table name with
|Some(_, (p,_))=>primitive_evm_error_free(primitive_evm_safe_callee k)p|None=>false end end.
Lemma primitive_evm_safe_callee_sound {F} fuel name:primitive_evm_safe_callee fuel name=true ->@callee_avoids F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn [primitive_evm_safe_callee] in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP guest_table name) as[[ps[b sh]]|] eqn:Fn;[|discriminate H];destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exact(primitive_evm_error_free_sound _ (fun f=>IH f) b H).
Qed.

Import Qz16b7.
Example blob_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)blob_price_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma blob_price_avoids_error {F}:@avoids_evm_error F blob_price_body.
Proof. exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 11) _ blob_cannot_raise_evm). Qed.
End Qz192f.

Module Qz1930.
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
Open Scope N_scope.
Import Parameters.
Import Qz1e2 Qzb Qz1d0 Qzd Qzf Qz8a Qz1e Qza0 Qz486 Qz48f Qzef5 Qzd9 Qzfa Qz200 Qz206 Qz490 Qz480 Qz1e3 Qz9f4 Qz203.
Local Opaque evaluate guest_table.
Lemma call_handler_return {F} root (start s z:state 64 F) op ret:
op=244 \/op=250 -> code s=guest_table ->has_word s(strlit "op")(n2w op) ->
reached root start dispatcher s -> evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->
exists en t value,reached root start(function_body(opcode_decl op))en /\
state_frame en=state_frame s /\evaluate(function_body(opcode_decl op),en)=(Some(panSem.Return value),t) /\state_frame z=state_frame t.
Proof.
intros Op C O At Run.
assert(Route:exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf(activation_name op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n & R).
pose proof(reached_dispatch_route _ _ _ _ _ _ _ R O At)as Leaf.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Same & _);rewrite Same in Run.
destruct(call_then_return _ _ _ _ _ _ Run)as(vs & p & ls & sh & val & t & [= <-] & L & Body & Post).
assert(Fn:FLOOKUP guest_table(activation_name op)=Some([], (function_body(opcode_decl op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body) as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn [evaluate_body extra.OPT_MMAP] in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:Qz1d0.entry_call s(activation_name op)[](function_body(opcode_decl op))ls sh)by(exists [];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _ <-;reflexivity]].
Qed.

Lemma normal_call_has_clock {F} kind f args (s t:state 64 F) :
evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z. rewrite evaluate_eqn in E. cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate E].
rewrite Z in E;discriminate E.
Qed.
Lemma reached_dispatch_entry {F} root(start s t:state 64 F) op:
code s=guest_table ->reached root start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
evaluate(frame_dispatch_call,s)=(None,t) ->reached root start dispatcher(dispatch_entry s op).
Proof.
intros C At Fetch E.
assert(Fn:FLOOKUP guest_table(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
assert(L:lookup_code(code s)(strlit "op_dispatch")[ValWord op]=Some(dispatcher,((FEMPTY |+ (strlit "op",ValWord op)),One))).
{ unfold lookup_code;rewrite C,Fn;match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
assert(Tick:clock s<>0).
{ exact(normal_call_has_clock _ _ _ s t E). }
assert(Enter:Qz1d0.entry_call s(strlit "op_dispatch")[frame_opcode_fetch] dispatcher(FEMPTY |+ (strlit "op",ValWord op))One).
{ exists [ValWord op];split;[cbn[extra.OPT_MMAP];rewrite Fetch;reflexivity|exact(conj L Tick)]. }
eapply reached_child;[exact At|apply(called_run _ _ _ _ _ _ _ Enter)].
Qed.
End Qz1930.

Module Qz1931.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz16b7 Qz130d Qz7a5 Qz7a6 Qz8a6 Qzd44 Qz1e Qz15 Qzf Qzd Qz26 Qz45f Qz1d0 Qz1a0 Qz9b.
Import Parameters.
Import Qz1412 Qz13fe Qz1410 Qze14 Qzeeb Qzeec Qz13fd Qz192e Qzef3 Qzef0 Qzf0e Qz258 Qz192f Qz1930 Qz12c Qz136 Qz96 Qz36b Qz489 Qz2ef Qz1e3 Qza0 Qza1 Qzc4 Qz6f Qz1e2 Qzb Qz257 ProtectedGlobal Qzd9f Qz200 Qz206 Qz1dd Qz483 Qzfa Qza12 Qz203 Qz8e Qz509 Qz2e3 Qz30f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher.
Definition blob_words_above {F}(initial:state 64 F)lo:=forall en t rv,
reached Qz15.entry_call initial blob_price_body en ->
evaluate(blob_price_body,en)=(Some(panSem.Return rv),t) ->
forall a,lo<=w2n a ->memory t a=memory en a.
Example blob_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 10)blob_price_body)
(catalog_leaf_keys++[strlit "scratch_ptr";strlit "frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.

Theorem blob_interval_dispatch {F}(initial s t:state 64 F) ev rec lo:
mapped initial ->reached Qz15.entry_call initial frame_dispatch_call s ->blob_words_above initial lo ->lo<=scratchStart ->
eval s frame_opcode_fetch=Some(ValWord(n2w 74)) ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Words Low Fetch Fr Rec Gap St Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(dispatch_frame_interval s t ev rec _ lo Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(reached_dispatch_entry _ initial s t (n2w 74)(proj1 Ms) Site Fetch Call)as At.
set(P:=fun x=>catalog_interval s x ev rec lo).
intros z r Run Good.
refine(checked_opcode_effects Qz15.entry_call initial P
(fun x y D _ _=>catalog_interval_data s x y ev rec lo D) blob_effect _ M 3 (n2w 74)
(dispatch_entry s(n2w 74)) z r blob_opcode_checked eq_refl At (conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl))) Run Good).
intros site f args Check Here x p ls rt o u Visit (Sx & Kx & Wx) Enter Body Flow.
apply orb_true_iff in Check as[Basic|Price].
- destruct(stack_call_catalog_observation Qz15.entry_call initial x ev rec M Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k I)(Kx k I))(fun a A B=>eq_trans(Wu a B)(Wx a A B)))).
- apply bool_decide_spec in Price;subst f.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Inside:reached Qz15.entry_call initial blob_price_body en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(blob_price_avoids_error en u ex(proj1 Mx) Body). }
pose proof(Words en u v Inside Body)as W.
assert(Key:forall k,List.In k(catalog_leaf_keys++[strlit "scratch_ptr";strlit "frame_mem_ptr"]) ->
FLOOKUP(globals u)k=FLOOKUP(globals x)k).
{ intros k I;pose proof(proj1(forallb_forall _ _) blob_catalog_keys k I)as Checked.
exact(full_globals_sound k _ (preserves_key_sound k 10) _ Checked en u _ (proj1 Mx) Body). }
assert(Field:forall off,off<=232 ->gas_cell u ev off=gas_cell x ev off).
{ intros off H;apply W;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B & H & Cap & Rest).
split.
+ split;[unfold active_child in *;rewrite Key by(cbn;tauto);exact Ex|split;[rewrite Key by(cbn;tauto);exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Key by(cbn;tauto);exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Key by(cbn;tauto);auto.
+ split;[intros k I;rewrite Key by(apply in_or_app;auto);exact(Kx k I)|].
intros a A Bnd;exact(eq_trans(W a A)(Wx a A Bnd)).
Qed.
End Qz1931.

Module Qz1932.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1928 Qz18bb Qz1929 Qz200 Qz206 Qz136 Qz1e Qzf0e Qz13fd Qz1910 Qz1911 Qz1412 Qz1414 Qz1914 Qz9b Qz1a0 Qzdfe Qz1e3 Qz30f Qzd80 Qz12c Qza0.
Open Scope N_scope.

Theorem registered_catalog_data_words {F}(a out:state 64 F)hp
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped a ->heap_ptr_at a hp ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall x,watch x ->w2n x+8<=w2n packet) ->memaddrs out=memaddrs a ->be out=be a ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->
registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Dom Byte Keys Words Reg.
pose proof(proj1 Reg)as(h & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
- refine(registered_table_heap_frame a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros x W;destruct(Fits _ _ Owned)as(_ & _ & Limit);pose proof(Before x W);apply Words;lia.
Qed.

Theorem registered_catalog_dispatch_words {F}(a out:state 64 F)hp
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped a ->heap_ptr_at a hp ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall x,watch x ->w2n x+8<=w2n packet) ->evaluate(frame_dispatch_call,a)=(None,out) ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->
registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Body Keys Words.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
eapply registered_catalog_data_words;eassumption.
Qed.
End Qz1932.

Module RegisteredStackPhrase.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1928 Qz18bb Qz1929 Qz200 Qz206 Qz136 Qz1e Qzf0e Qz13fd Qz1910 Qz1911 Qz1412 Qz1414 Qz1914 Qz9b Qz1a0 Qzdfe Qz1e3 Qz30f Qzd80 Qz12c Qza0.
Import Qz192d Qz1931 Qz15 Qz1d0 Qz2ef Qzf20 Qz18c0 Qzd81 Qz13fc.
Open Scope N_scope.
Import Qz1932 Qz13fe Qzeeb Qze14 Qzeec Qz96 Qz487 Qza1.
Section RegisteredStackPhrase.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition registered_stack_observation(s:state 64 F):=reg s /\ startup_stack s ev rec /\
forall x,watch x ->memory s x=memory origin x.
Lemma registered_stack_frame s t:state_frame t=state_frame s ->
registered_stack_observation s ->registered_stack_observation t.
Proof.
intros Frame (R & St & W);split;[exact(registered_message_frame s t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Frame R)|split].
- apply(startup_stack_data s t ev rec);[exact(f_equal (@memory_globals F) Frame)|exact St].
- intros x X;exact(eq_trans(f_equal(fun z=>memory z x)Frame)(W x X)).
Qed.
Theorem registered_stack_phrase stmt s t o fuel:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_stack_observation s ->evaluate(stmt,s)=(o,t) ->launch_flow o ->registered_stack_observation t.
Proof.
intros Check M Fr Owned Room Before (R & St & W) Run Flow.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel o Check M Fr St Run Flow)as(St1 & Keys & Low).
pose proof(proj1 R)as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(registered_catalog_data_words s t hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
M Ptr Owned Room Before Dom Byte (fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(fun p B=>Low p(N.le_trans _ _ _ B Max)) R)as(R1 & W1).
split;[exact R1|split;[exact St1|intros a A;exact(eq_trans(W1 a A)(W a A))]].
Qed.
End RegisteredStackPhrase.
End RegisteredStackPhrase.

Module Qz1934.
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
Open Scope N_scope.
Import Qz15fd.

(* Every registered storage table pointer lies at or above lo. *)
Definition pointer_floor(lo:N)(prior:list table_instance):=forall p,registered_storage_table prior p ->lo<=w2n p.

Lemma pointer_floor_nil lo:pointer_floor lo [].
Proof. intros p(src & I & _);destruct I. Qed.




Lemma pointer_floor_cons lo prior fresh:
pointer_floor lo prior ->lo<=w2n(table_address fresh) ->pointer_floor lo(fresh::prior).
Proof.
intros Fl Lo p(src & I & A & B);destruct I as[<-|I];[rewrite <-A;exact Lo|exact(Fl p(ex_intro _ src(conj I(conj A B))))].
Qed.

(* The storage write result shape: same sources, or a fresh table at the new heap pointer, with the heap pointer nondecreasing. *)
End Qz1934.

Module Qz1935.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.

Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1706 Qz1700.
Import Qzf Qz1e Qz1029 Qz1d0 Qz30f Qzb Qzd81 Qzdec Qzdee Qzdeb Qzd6c Qz9b Qzb0 Qz422 Qzd5 Qz11 Qzfe Qz1b8 Qz1d6 Qz505 Qza1 Qz1707 Qzdf4 Qz169b Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz1701 Qz96 Qz95.
Import alignment.

Import Qz1210 Qz428 Qz429 Qz424 Qz3c6 Qz422 Qz45e.
Import Qz170b Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc7 Qzc4 Qz1e4 Qzd5 Qz505.
Import Qz1706 Qz1705 Qz84d Qz170a.
Import Qz170f Qz171b Qz1716 Qz170c Qz170e Qzf1f Qz769 Qzd80 Qz136 Qz956 Qz248 Qz348 Qz1709 Qz1708 Qzf Qz170d Qze02 Qz89e Qz848 Qzd77 Qze13 Qz84f Qzd6c.
Open Scope N_scope.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz2ef Qz1636 Qz162b.
Import Qz1707 Qza0.
Import Qza12 Qzd80 Qzd7d Qzd79 Qzd78 Qzdff.
Import Qzf20 Qzf0f Qze32.
Import Qz172b.
Import Qz15ea Qz822 Qz846 Qzd81.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730.

Import Qzc45 Qz1bd Qze6a Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qze35.


Import Qz1738 Qz1736 Qzd7b.
Import Qz1739.
Import Qz173a Qz1733 Qz1634.
Import Qz1629 Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745 Qz1740 Qz173c Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172c Qz172d Qz172a Qz1210.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz169b Qz1708 Qz1729 Qz281.
Import Qz1749 Qz1748 Qz173b Qz1732 Qz162c Qz1607 Qz162f Qz1608 Qz162e Qz819 Qzdec Qz96 Qzdfe.
Local Opaque guest_table guestAst evaluate.
(* The rollback facts that the frame_epilogue restore needs, as a frame invariant of run_frames. *)

Import Qz174a Qz1934.

(* rollback_live with the registered storage tables fixed as a parameter. *)
Definition rollback_live_p {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:=
exists rn L,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=journal_capacity /\
full_journal_directory x tx floor log kbuf address prior(w2n rn) /\
journal_targets x log(w2n rn)(known_journal_table x tx address prior) /\
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first /\owner_hist x tx log /\
inner_extended x bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p).

Lemma rollback_live_p_live {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(rn & L & R);exists rn,prior,L;exact R. Qed.

Lemma rollback_live_some_p {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->exists prior,rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof. intros(rn & prior & L & R);exists prior,rn,L;exact R. Qed.

(* The strengthened driver invariant: the rollback invariant for some registered tables, all at or above lo. *)
Definition floored_live {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=
exists prior,rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior /\pointer_floor lo prior.

Lemma floored_live_live {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(prior & R & _);exact(rollback_live_p_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R). Qed.

Lemma rollback_live_p_frame {F}(x y:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
state_frame y=state_frame x ->rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->
rollback_live_p y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros Fr(rn & L & N & Cap & D & T & R & O & E & Cv).
exists rn,L;refine(conj _(conj Cap(conj _(conj _(conj _(conj _(conj _ Cv))))))).
- rewrite<-N;exact(f_equal(fun z=>FLOOKUP(globals z)journal_key)Fr).
- exact(full_directory_frame x y _ _ _ _ _ _ _ Fr D).
- change(journal_targets(state_frame y)log(w2n rn)(known_journal_table(state_frame y)tx address prior));rewrite Fr;exact T.
- exact(rt_frame x y _ _ _ _ _ _ _ _ _ _ _ _ R Fr).
- exact(hist_frame x y _ _ Fr O).
- exact(ext_frame x y _ _ _ _ _ _ _ _ _ _ _ _ L Fr E).
Qed.

Theorem rollback_live_p_heap {F}(x y:state 64 F) hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->table_heap_frame x y hp stop ->
FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->
FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->
FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rollback_live_p y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros(rn & L & N & Cap & D & T & R & O & E & Cv)[H Pt Al Span Bs Ts Dom Byt Keep]Kj Kl Kc Before After.
pose proof R as(hq & old & fresh & warm & Hq & _ & _ & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold x hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(below_hp_frame x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(Ry & Ey).
assert(Ny:FLOOKUP(globals y)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
pose proof(owner_hist_below x y bs pl rows n bo arr tx log builder msg fence first hp stop rn R O H Pt(proj1 Span)N Ny Cap Before After Dom Byt Keep)as Oy.
exists rn,L;refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(heap_fold x hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro & _ & Rws & _).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+ apply(transaction_storage_directory_frame x y tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
* intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Ts|exact Kl|exact Kc].
* intros b n0 a Rg Cw;apply Keep;unfold contained_word in Cw;destruct Rg as[(-> & ->)|[Seg|(r & Ir & Seg)]].
-- lia.
-- pose proof(row_segments_below x hp outer b n0 Tro Seg);lia.
-- pose proof(row_segments_below x hp r b n0(proj1(Rws r Ir))Seg);lia.
+ intros i I C0 C16.
rewrite(journal_cell_keep x y log tx hp i 0 ltac:(lia) After ltac:(lia) ltac:(lia) Keep)in C0.
rewrite(journal_cell_keep x y log tx hp i 16 ltac:(lia) After ltac:(lia) ltac:(lia) Keep)in C16.
destruct(Ptr i I C0 C16)as(ptr & P24 & Rp);exists ptr;split;[|exact Rp].
rewrite(journal_cell_keep x y log tx hp i 24 ltac:(lia) After ltac:(lia) ltac:(lia) Keep);exact P24.
+ exact(rjk_heap x y log tx hp stop _ outer Keys Cap After ltac:(lia)(proj1 Span)Keep).
+ intros r Ir;destruct(Inner r Ir)as(Lo & Rk);split;[exact Lo|exact(rjk_heap x y log tx hp stop _ r Rk Cap After ltac:(lia)(proj1 Span)Keep)].
- intros i I;destruct(T i I)as(tab & key & o & W0 & W8 & W24 & Kn).
exists tab,key,o;rewrite(journal_cell_keep x y log tx hp i 0 ltac:(lia) After ltac:(lia) ltac:(lia) Keep),(journal_cell_keep x y log tx hp i 8 ltac:(lia) After ltac:(lia) ltac:(lia) Keep),(journal_cell_keep x y log tx hp i 24 ltac:(lia) After ltac:(lia) ltac:(lia) Keep).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
unfold gas_cell in *;rewrite Keep;[exact Gc|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.

Lemma floored_live_frame {F}(x y:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
state_frame y=state_frame x ->floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->floored_live y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof. intros Fr(prior & R & Fl);exists prior;exact(conj(rollback_live_p_frame x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Fr R)Fl). Qed.
End Qz1935.

Module Qz1936.
Import Qz483.
Import Qzfa Qz165 Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1928 Qz18bb Qz1929 Qz200 Qz206 Qz136 Qz1e Qzf0e Qz13fd Qz1910 Qz1911 Qz1412 Qz1414 Qz1914 Qz9b Qz1a0 Qzdfe Qz1e3 Qz30f Qzd80 Qz12c Qza0.
Import Qz192d Qz1931 Qz15 Qz1d0 Qz2ef Qzf20 Qz18c0 Qzd81 Qz13fc.
Open Scope N_scope.
Import Qz1932 Qz13fe Qzeeb Qze14 Qzeec Qz96 Qz487 Qza1.
Import RegisteredStackPhrase Qz6f Qzeb Qzf0d Qz2e8 Qzf3a Qz4c7 Qz200 Qz202 Qz49f.
Import Qz257.
Import Ast.
Import Qzf Qzd.
Import Qz361.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz174a Qz173e Qz17cd Qzd6c Qz281 Qze14 Qzeed Qzd77 Qze74.
Section RollbackDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P := (fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.




End RollbackDispatch.
End Qz1936.

Module Qz1937.
Import Qz483.
Import Qzfa Qz165 Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1928 Qz18bb Qz1929 Qz200 Qz206 Qz136 Qz1e Qzf0e Qz13fd Qz1910 Qz1911 Qz1412 Qz1414 Qz1914 Qz9b Qz1a0 Qzdfe Qz1e3 Qz30f Qzd80 Qz12c Qza0.
Import Qz192d Qz1931 Qz15 Qz1d0 Qz2ef Qzf20 Qz18c0 Qzd81 Qz13fc.
Open Scope N_scope.
Import Qz1932 Qz13fe Qzeeb Qze14 Qzeec Qz96 Qz487 Qza1.
Import RegisteredStackPhrase Qz6f Qzeb Qzf0d Qz2e8 Qzf3a Qz4c7 Qz200 Qz202 Qz49f.
Import Qz257.
Import Ast.
Import Qzf Qzd.
Import Qz361.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz174a Qz173e Qz17cd Qzd6c Qz281 Qze14 Qzeed Qzd77 Qze74.
Import asm.
Import panLang.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.
Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qz1d0 Qz30f Qzb Qzdeb Qz9b Qzb0 Qz11 Qzfe Qz1b8 Qz1d6 Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz95.

Import Qz428 Qz429 Qz424 Qz422 Qz45e.
Import Qz170b Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc4 Qz1e4 Qz505.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qzf1f Qz769 Qz136 Qz956 Qz248 Qz348 Qz1709 Qzf Qze13 Qz84f Qzd6c.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz5cd Qz1633 Qz1631 Qz1638 Qz2ef Qz1636 Qz162b.
Import Qz1707 Qza0.
Import Qza12 Qzd80 Qzd7d Qzd79 Qzd78 Qzdff.
Import Qzf20 Qzf0f Qze32.
Import Qz172b.
Import Qz15ea Qz822 Qz846 Qzd81.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730.

Import Qzc45 Qz1bd Qze6a Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qze35.


Import Qz1738 Qz1736 Qzd7b.
Import Qz1739.
Import Qz173a Qz1733 Qz1634.
Import Qz1629 Qz163a.
Import Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172c Qz172d Qz172a Qz1210.
Import Qz169b Qz1708 Qz1729 Qz281.
Import Qz1740 Qz173e Qz173c Qz1746 Qz174c Qz174b Qz163d Qz1639 Qz1650 Qz1657 Qz15fd Qz47d.
Import Qz1749 Qz1748 Qz173b Qz1732 Qz162c Qz1607 Qz162f Qz1608 Qz162e Qz819 Qzdec Qz96 Qzdfe.
Import Qz174a.
Import Qz1935 Qz1936 Qz17cd Qz1934.

Theorem floored_live_heap {F}(x y:state 64 F) hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->table_heap_frame x y hp stop ->
FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->
FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->
FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_live y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior & R & Fl) Hf Kj Kl Kc Bf Af;exists prior;
exact(conj(rollback_live_p_heap x y hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R Hf Kj Kl Kc Bf Af)Fl).
Qed.

Section FlooredDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation P := (fun x:state 64 F=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Lemma floored_dispatch_words (s t:state 64 F) stmt r:
P s ->evaluate(stmt,s)=(r,t) ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(floored_live_heap s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);
[|apply Journal;cbn;tauto|apply Journal;cbn;tauto|apply Journal;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem floored_dispatch_call (s t:state 64 F)(op:word 64) ev rec:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->P z /\startup_stack z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->P t.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(L & _).
exact(floored_live_frame z (set_locals(locals s)z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L & Ez & Cz & Bz & Sz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Words).
apply(floored_live_frame u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End).
apply(floored_dispatch_words entry u exception_fn _ (floored_live_frame z entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L) Body).
+ intros key In;apply Keys;apply in_or_app;now left.
+ intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Body);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+ intros a E;apply Words;lia.
Qed.
End FlooredDispatch.

Theorem restore_head_live_p {F}(e w:state 64 F) tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=journal_capacity ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->full_journal_directory e tx floor log kbuf address prior(w2n rn) ->
journal_targets e log(w2n rn)(known_journal_table e tx address prior) ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->owner_hist e tx log ->
inner_extended e bs pl rows n bo arr tx log builder msg fence first L ->
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p) ->
witer Qz281.journal_guard journal_body e w ->
rollback_live_p w bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(restore_heads_all e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After
(conj Re(conj OH(dir_ext_from_ext e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)
as((At & Dw & count & Le & Count & Keep & Dfull) & (Rw & Ow & Xw)).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp & outer & rws & Reg & _ & Id & Dir & _).
pose proof Dir as(_ & _ & _ & _ & H & _).
exists count,(List.filter(fun r=>bool_decide(table_bytes r=32))rws).
assert(Cc:w2n count<=journal_capacity)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab & key & o & W0 & W8 & W24 & Kn).
destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
assert(Jc:forall off,off+8<=32 ->gas_cell w(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros off O;unfold gas_cell;apply Keep;right;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold gas_cell in *;rewrite Keep;[exact Gc|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src & Is & Ad & B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.

(* epilogue_live for the floored invariant: the restore keeps the registered tables. *)
Theorem epilogue_floored {F}(mid ep:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
mapped mid ->floored_live mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
evaluate(epilogue_call,mid)=(None,ep) ->floored_live ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Live Tx Ord Low Regs Before After Run.
destruct(epilogue_exit mid ep(proj1 M)Run)as[Fr|(e & w & sw & Fe & _ & _ & W & _ & Fw)].
- exact(floored_live_frame mid ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Live).
- apply(floored_live_frame w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct Live as(prior & Rm & Fl);exists prior;split;[|exact Fl].
destruct(rollback_live_p_frame mid e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn & L & N & Cap & D & T & R & O & E & Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(restore_head_live_p e w tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.
End Qz1937.

Module Qz1938.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15d4 Qzd7a Qza12 Qza0c Qz819 Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qzb Qz1a0 Qz9b Qz2ef Qz1e3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_set).

Import Qz15d6 Qz15d9 Qzd81.
Import Qz15d7 Qz80b Qz143c.
Import Qzdff Qza0f Qza0c Qz81e Qz1c0.
Lemma catalog_relocated_reusable {F}(s t:state 64 F)hp top tab segments records zones r q:
catalog_directory s hp tab segments records zones ->catalog_separates_table segments records zones r ->
reusable_instance_ready t top q ->table_address q=table_address r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
catalog_separates_table(external_regions segments hp top) records zones q.
Proof.
intros Dir Sep (Base & W & Wide & Live) Addr Origin.
pose proof Dir as(P & Name & Floor & Bounds & I & [Lists Rows Cov Apart Pairs Limit]).
assert(Ext:forall b n,segments b n ->external_regions segments hp top b n)by(intros b n S;unfold external_regions;destruct(decide _);[left|];exact S).
assert(Old:forall p n,instance_segments r p n ->covers_list_region(external_regions segments hp top)p n /\outside_catalog records zones p n).
{ intros p n R;destruct(Sep p n R)as((b & len & S & L & H) & A);split;[exists b,len;auto|exact A]. }
intros b len Seg;destruct Origin as[->|Low];[exact(Old b len Seg)|].
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb & Min & End).
assert(Header:b=table_address q /\ len=88 \/w2n hp<=w2n b).
{ destruct Live as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
destruct Lay as((F0 & N0 & O0) & K0 & K1 & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[rewrite Addr;exact(Old _ _ (or_introl(conj eq_refl eq_refl)))|].
split.
- exists hp,(w2n top-w2n hp);split;[unfold external_regions;destruct(decide _)as[Y|N];[right;auto|exfalso;lia]|lia].
- split.
+ intros ad A;destruct(Rows ad A)as(b' & n & S & L & U);specialize(Bounds b' n S);left;lia.
+ intros ad k p n A Z;pose proof(Limit ad k p n A Z);left;lia.
Qed.
End Qz1938.

Module Qz1939.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15d4 Qzd7a Qza12 Qza0c Qz819 Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qzb Qz1a0 Qz9b Qz2ef Qz1e3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_set).

Import Qz15d6 Qz15d9 Qzd81.
Import Qz15d7 Qz80b Qz143c.
Import Qz1938 Qz18b4 Qze32.
Theorem linked_insert_preserves_directory {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
(forall x,query_words key(table_bytes dst)x ->exists b n,other_segments owns rows b n /\contained_word b n x) ->
w2n key+table_bytes dst<=dimword 64 ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
truncate_row s hp dst ->reusable_instance_group s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
truncate_row t top (replace_arrays dst arrays) /\reusable_instance_group t top owns(replace_arrays dst arrays::rows) /\
(forall r,List.In r(replace_arrays dst arrays::rows) ->catalog_separates_table more records zones r) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,other_segments owns rows b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=directory_read_piece s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:reusable_instance_group s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|Piece] Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(catalog_pieces_apart s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Main|Piece];[exact(Bounds b len Main)|exact(directory_piece_bounds s hp directory segments records zones Dir b len Piece)]. }
assert(Q:forall x,query_words key(table_bytes dst)x ->exists b n,other_segments protected rows b n /\contained_word b n x).
{ intros x X;destruct(Query x X)as(b & n & [O|Peer] & W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(insert_linked_row_with_reusable_peers s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width (proj1 Dir) Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,external_regions;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(catalog_directory_piece_frame s t hp top directory segments more records zones Dir Ms D Byte Ptr (proj1 Span)
Shape).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(body,s)(proj1 Ms) eq_refl _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr (or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
+ intros r [<-|In].
* exact(catalog_relocated_reusable s t hp top directory segments records zones dst (replace_arrays dst arrays) Dir
(Sep dst (or_introl eq_refl))(proj1 NewStrong) eq_refl Origin).
* intros b len Seg;destruct(Sep r (or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a (or_introl(or_intror Piece))Cell)|].
intros b len a [O|PeerRow] Cell.
* exact(Keep b len a (or_introl(or_introl O))Cell).
* exact(Keep b len a (or_intror PeerRow)Cell).
Qed.
End Qz1939.

Module Qz193a.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qza12 Qzd81 Qzd8d Qza0c Qz1502 Qza11 Qz145a Qzdff Qz80b Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Open Scope N_scope.
Import Qz1615 Qze32 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b Qz817.
Import Qz18b4.
Import finite_map.
Import panLang.
Import Qz15d4 Qzd7a Qza12 Qza0c Qz819 Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qzb Qz1a0 Qz9b Qz2ef Qz1e3.
Import Qz15d6 Qz15d9 Qzd81.
Import Qz15d7 Qz80b Qz143c.
Import Qz1938 Qz18b4 Qze32.
Import Qz1939.

(* insert_linked_row_with_reusable_peers taking the resident query directly (no owned-query/fit premises). *)
Theorem insert_linked_row_resident {F}(s t:state 64 F)hp owns r rows key value ret:
truncate_row s hp r ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r) ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\truncate_row t stop(replace_arrays r new) /\reusable_instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros Row(Items & Pairs) Different Bounds Q H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_ & Sep).
assert(Full:apart_from(other_segments owns rows)r).
{ intros b n c k [O|(q & In & S)] C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In) _ _ _ _ S C)]. }
assert(Safe:forall b n,other_segments owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(reusable_table_contents_segments _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base & Width & Wide & Rep) & Shape).
pose proof Rep as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
set(a0:=table_arrays_at r).
assert(Frame:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L & Sz & End).
exact(reusable_set_segment s t hp r key value ret(proj1 Row) H Hi M T K V Run b n x L Sz End
(proj1(apart_as_segments _ _)Full b n O) C). }
destruct(setter_layout_globals s t hp ret M H Ah Hi Run)as(_ & stop & P & Al & Span).
assert(Result:exists a, (replace_arrays r a=r \/w2n hp<=w2n(array_keys a)) /\
truncate_row t stop(replace_arrays r a) /\apart_from(other_segments owns rows)(replace_arrays r a)).
{ destruct(resident_query_truncate_result s t hp r key value ret Row H Ah Hi Q M T K V Run)
as[Same|(ns & ord & top & Ptr & _ & Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(raise_row_bound _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold heap_ptr_at in Ptr,P;rewrite P in Ptr;injection Ptr as <-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(apart_relocated t _ r hp stop ns ord Full (fun b n O=>proj2(proj2(Safe b n O))) Grown). }
destruct Result as(a & Origin & Strong & Apart).
set(fresh:=replace_arrays r a)in *.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q [<-|In].
+ split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O) C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(reusable_contents_frame s t hp stop _ _ _ (table_lanes q) _ Rq (proj1 Span) Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q [<-|Ip][<-|Iq] Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply apart_instances;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq) Ne).
Qed.

Local Abbreviation body:=(function_body guestFn_htab_set).
(* linked_insert_preserves_directory with the resident query premise; also exports the relocation origin. *)
Theorem linked_insert_preserves_directory_resident {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
resident_table_query(table_address dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst))
(array_capacity(table_arrays_at dst))(table_stride dst)key(table_bytes dst) ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
truncate_row s hp dst ->reusable_instance_group s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
truncate_row t top (replace_arrays dst arrays) /\reusable_instance_group t top owns(replace_arrays dst arrays::rows) /\
(forall r,List.In r(replace_arrays dst arrays::rows) ->catalog_separates_table more records zones r) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,other_segments owns rows b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Rq ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=directory_read_piece s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:reusable_instance_group s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|Piece] Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(catalog_pieces_apart s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Main|Piece];[exact(Bounds b len Main)|exact(directory_piece_bounds s hp directory segments records zones Dir b len Piece)]. }
destruct(insert_linked_row_resident s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,external_regions;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split;[exact Origin|split]]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(catalog_directory_piece_frame s t hp top directory segments more records zones Dir Ms D Byte Ptr (proj1 Span)
Shape).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(body,s)(proj1 Ms) eq_refl _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr (or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
+ intros r [<-|In].
* exact(catalog_relocated_reusable s t hp top directory segments records zones dst (replace_arrays dst arrays) Dir
(Sep dst (or_introl eq_refl))(proj1 NewStrong) eq_refl Origin).
* intros b len Seg;destruct(Sep r (or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a (or_introl(or_intror Piece))Cell)|].
intros b len a [O|PeerRow] Cell.
* exact(Keep b len a (or_introl(or_introl O))Cell).
* exact(Keep b len a (or_intror PeerRow)Cell).
Qed.
End Qz193a.

Module Qz193b.
Import Qz258 Qz9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd7a Qza12 Qz819 Qz1a0 Qz12c Qz1e Qzb Qzd.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15da Qzd81 Qzf0f.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qze32.
Import Qz162e Qz193a.
Import Qz281 Qzd6c Qzdec Qze01 Qze2a Qze00 Qze03 Qza0 Qzd8d.
(* Carry additional rows by address. Their arrays may move during replay. *)
Definition tracked_group {F}(x:state 64 F)log b len (extra:word 64->Prop):=
exists hp items count,heap_ptr_at x hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals x)journal_key=Some(ValWord count) /\
reusable_instance_group x hp (fun c k=>(c=b /\k=len) \/ (c=log /\k=journal_bytes)) items /\
List.NoDup(map table_address items) /\
(forall i tab,w2n i<w2n count ->gas_cell x(journal_slot log i)0=Word tab ->List.In tab(map table_address items)) /\
(forall t,extra t ->List.In t(map table_address items)).
Definition journal_group {F}(x:state 64 F)log b len:=tracked_group x log b len (fun _=>False).

Lemma group_data {F}(x y:state 64 F) hp owns items:
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->
reusable_instance_group x hp owns items ->reusable_instance_group y hp owns items.
Proof.
intros Mem Dom Byte (Rows & Pairs);split;[|exact Pairs].
intros r I;destruct(Rows r I)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame x y hp hp _ _ _ (table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.

Lemma group_frame {F}(x y:state 64 F) log b len extra:
state_frame y=state_frame x ->tracked_group x log b len extra ->tracked_group y log b len extra.
Proof.
intros Same(h & items & count & P & A & L & N & Gr & ND & C & Covered).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Same).
exists h,items,count;unfold heap_ptr_at;rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
refine(conj P(conj A(conj L(conj N(conj _ (conj ND _)))))).
- exact(group_data x y h _ items Mem(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)Gr).
- split;[unfold gas_cell;rewrite Mem;exact C|exact Covered].
Qed.

Lemma group_write {F}(s t:state 64 F) hp owns items tab key rv r:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
reusable_instance_group s hp owns items ->List.NoDup(map table_address items) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
List.In tab(map table_address items) ->table_address r=tab ->truncate_row s hp r ->journal_key_region hp r key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/
(exists value,has_word s(strlit "value")value /\evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->
exists stop items',heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit /\
reusable_instance_group t stop owns items' /\map table_address items'=map table_address items /\
(forall b n a,owns b n ->contained_word b n a ->memory t a=memory s a) /\
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M H Al Lim Gr ND Bounds I Addr Row J T K Run.
apply in_map_iff in I as(q & Eq & I).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Gr q I))(proj1 Row));congruence).
subst q;apply in_split in I as(pre & post & ->);rewrite <-Addr in T.
destruct Run as[Del|(v & V & SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D & _ & B & _).
pose proof(runtime_delete_writes s t r hp rv(proj1 Row)(proj1 M)T Del)as Writes.
destruct(runtime_mutated_member s t hp owns pre r post Gr ND D B Writes
(proj1(linked_member_delete s t hp r rv(proj1 Row)(proj2 Row)(proj1 M)T Del)))as(G & W).
exists hp,(pre++r::post).
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 M)Del);exact H).
refine(conj Ptr(conj Al(conj Lim(conj G(conj eq_refl(conj W _)))))).
exact(full_globals_sound journal_key _ (preserves_key_sound journal_key 10)(function_body guestFn_htab_del)
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Del).
- assert(Ne:forall q,List.In q(pre++post) ->table_address r<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address r) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (r::pre++post)
(fun a=>proj2(middle_members pre post r a)) Gr)as Group.
destruct(insert_linked_row_resident s t hp owns r (pre++post) key v rv Row Group Ne Bounds (journal_region_query hp r key J) H Al Lim M T K V SetRun)
as(top & arrays & P & At & Span & Origin & Ready & Members & Keep).
exists top,(pre++replace_arrays r arrays::post).
refine(conj P(conj At(conj (proj2 Span)(conj _ (conj _ (conj _ _)))))).
+ exact(reusable_rows_by_membership t top owns _ _ (fun a=>proj1(middle_members pre post (replace_arrays r arrays)a)) Members).
+ rewrite !map_app;reflexivity.
+ intros b n a O A;exact(Keep b n a(or_introl O)A).
+ exact(full_globals_sound journal_key _ (preserves_key_sound journal_key 10)(function_body guestFn_htab_set)
ltac:(vm_compute;reflexivity) s t _ (proj1 M) SetRun).
Qed.

Import Qz96.
Lemma journal_group_step {F}(w en fin:state 64 F)log b len extra tab count hp r key rv:
tracked_group w log b len extra ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
88<=w2n log ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n count<=journal_capacity ->
w2n(count-n2w 1)%w<w2n count ->gas_cell w(journal_slot log(count-n2w 1)%w)0=Word tab ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
mapped en ->heap_ptr_at en hp ->table_address r=tab ->truncate_row en hp r ->journal_key_region hp r key ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,has_word en(strlit "value")value /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
tracked_group fin log b len extra /\forall a,contained_word b len a ->memory fin a=memory w a.
Proof.
intros(h & items & c & P & Al & Lim & N & Gr & ND & C & Covered) Lo Size Fit Lg End Count Cap Lt Tab Frame M H Addr Row J T K Run.
rewrite Count in N;injection N as <-.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(E:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact P).
unfold heap_ptr_at in E,H;rewrite H in E;injection E as <-.
assert(Ge:=group_data w en hp _ items Mem(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)Gr).
destruct(group_write en fin hp _ items tab key rv r M H Al Lim Ge ND
ltac:(intros base bytes [[-> ->]|[-> ->]];[auto|split;[exact Lg|split;[vm_compute;discriminate|exact End]]])
(C _ _ Lt Tab)Addr Row J T K Run)as(top & items' & Ptr & A & Max & G & Eq & W & Name).
split.
- exists top,items',(count-n2w 1)%w.
refine(conj Ptr(conj A(conj Max(conj _ (conj G(conj _ _)))))).
+ rewrite Name,Gl,FLOOKUP_UPDATE;reflexivity.
+ now rewrite Eq.
+ split;[|now rewrite Eq].
intros i dst I Slot;rewrite Eq;apply(C i dst ltac:(lia)).
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(B & U).
unfold gas_cell in *;rewrite(W log journal_bytes _ (or_intror(conj eq_refl eq_refl)))in Slot.
* now rewrite Mem in Slot.
* unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros a Q;rewrite(W b len a(or_introl(conj eq_refl eq_refl))Q);now rewrite Mem.
Qed.

Definition group_pass {F}(x y:state 64 F)log:=
forall b len extra,88<=w2n b ->24<=len ->(forall hp,heap_ptr_at x hp ->w2n b+len<=w2n hp) ->
tracked_group x log b len extra ->tracked_group y log b len extra /\forall a,contained_word b len a ->memory y a=memory x a.

Lemma pass_frame {F}(x y:state 64 F)log:state_frame y=state_frame x ->group_pass x y log.
Proof.
intros E b len extra _ _ _ G;split;[exact(group_frame x y log b len extra E G)|].
intros a _;exact(f_equal(fun z:state 64 F=>memory z a)E).
Qed.

Lemma pass_end {F}(x y z:state 64 F)log:state_frame z=state_frame y ->group_pass x y log ->group_pass x z log.
Proof.
intros E P b len extra L N Fit G;destruct(P b len extra L N Fit G)as(Gr & W).
split;[exact(group_frame y z log b len extra E Gr)|].
intros a A;rewrite(f_equal(@memory 64 F)E:memory z=memory y);exact(W a A).
Qed.
End Qz193b.

Module Qz193c.
Import Qz483.
Import Qzfa Qz165 Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1928 Qz18bb Qz1929 Qz200 Qz206 Qz136 Qz1e Qzf0e Qz13fd Qz1910 Qz1911 Qz1412 Qz1414 Qz1914 Qz9b Qz1a0 Qzdfe Qz1e3 Qz30f Qzd80 Qz12c Qza0.
Import Qz192d Qz1931 Qz15 Qz1d0 Qz2ef Qzf20 Qz18c0 Qzd81 Qz13fc.
Open Scope N_scope.
Import Qz1932 Qz13fe Qzeeb Qze14 Qzeec Qz96 Qz487 Qza1.
Import RegisteredStackPhrase Qz6f Qzeb Qzf0d Qz2e8 Qzf3a Qz4c7 Qz200 Qz202 Qz49f.
Import Qz257.
Import Ast.
Import Qzf Qzd.
Import Qz361.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz174a Qz173e Qz17cd Qzd6c Qz281 Qze14 Qzeed Qzd77 Qze74.
Import Qz1936 Qzef2 Qz258 Qz489 Qz202 Qz275 Qz12c Qzb Qz1dd.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].

Import Qz1417.
Definition counter_route (op:word 64):bool:=
match dispatch_route op dispatcher with
|Some(_,Some p)=>forallb(fun key=>call_global_check key(preserves_key key 8)p)rollback_counter_keys
|_=>false
end.
Lemma dispatch_counter_frame {F}(s t:state 64 F) op:
mapped s ->eval s frame_opcode_fetch=Some(ValWord op) ->counter_route op=true ->
evaluate(frame_dispatch_call,s)=(None,t) ->
forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fetch Check Call key In.
unfold counter_route in Check;destruct(dispatch_route op dispatcher)as[[d[p|]]|]eqn:R in Check;try discriminate Check.
assert(Keep:forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Exec.
destruct(dispatch_route_sound _ _ _ R (dispatch_entry s op) eq_refl)as(_ & Same & _);rewrite Same in Exec.
exact(full_globals_sound key _ (preserves_key_sound key 8) p (proj1(forallb_forall _ _)Check key In) (dispatch_entry s op) z r (proj1 M) Exec). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Keep z _ Run).
- pose proof(mapped_preserved _ (dispatch_entry s op) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
change(FLOOKUP(globals(state_frame t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _ (Keep z _ Run)).
exact(full_globals_sound key _ (preserves_key_sound key 6) exception_fn
ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) entry u _ (proj1 Mz) Body).
Qed.

Lemma counter_route_tail b:144<=b<=159 \/b=53 \/b=86 \/b=87 \/b=231 \/b=232 ->counter_route(n2w b)=true.
Proof.
intros [Range|[->|[->|[->|[->| ->]]]]];[|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
assert(In:List.In b [144;145;146;147;148;149;150;151;152;153;154;155;156;157;158;159])by(cbn;lia).
refine(proj1(forallb_forall (fun n=>counter_route(n2w n)) _) _ b In);vm_compute;reflexivity.
Qed.
End Qz193c.

Module Qz193d.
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
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a.
Import Qzd5 Qzb1 Qz13ef Qz171 Qzbf Qz22 Qz13f0 Qz12c Qzc4 Qz2c0 Qz2bf Qz3b0.
Import Qz257 Qz1a0 Qz9b Qz3c6 Qz819 Qz13f3 Qz10c4 Qz1430 Qz10c5 Qz14e4 Qz15fe Qz1601.
Import Qz1602 Qz1603 Qz1604 Qza12 Qze32 Qz834 Qzf26 Qz15fc Qz1605 Qz1606 Qze00 Qze03.
Import Qze6a Qz82b Qza0f Qz81e Qza0c Qz197 Qz195 Qz82c Qze24 Qz198 Qz537 Qz1bd.
Import Qz1c0 Qz1b6 Qz1e Qz142f Qz1000 Qz1002 Qz15ff Qz13f6 Qz14df Qz14c3 Qz847 Qz81f.
Import Qz818 Qz81b Qz5bd Qz838 Qz83c Qz5be Qz5b4 Qz19f Qz1600 Qz1434 Qz80b Qz1d0.
Import Qz1dd Qz7b0 Qz15 Qza0 Qz7d6 Qz7e9 Qz7e7 Qz1539 Qz1607.
Import Qzb0 Qz112 Qzfc9 Qz825 Qz827 Qz829 Qz160c Qz160d Qz160e Qzf12.
Import Qz7f5 Qz382 Qz432 Qze35 Qz1610 Qz6f Qzeb Qz19e Qz1b5 Qz1ae.
Import Qzfc Qz175 Qz191 Qz19b Qz8a Qz199 Qzb4 Qz136 Qz1b8 Qzfe Qz19c Qzd6.
Import Qz1b9 Qz1ba Qz1bb Qz1b7 Qz1bc Qz19a Qz1be Qz1bf Qz511 Qz512 Qz11 Qz1f.
Import Qz513 Qz53f Qz53d Qz531 Qz540 Qz546 Qz54c Qz545 Qz559 Qz55a Qz53e.
Import Qzfb Qz119 Qz13b Qz55b Qz5b1 Qz522 Qz515 Qz538 Qz53c Qz541 Qz52e Qz55c.
Import Qz55d Qz55e Qz55f Qz560 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz5a2 Qz595 Qz591 Qz598 Qz5a6 Qz57c Qz592 Qz587 Qz582 Qze37 Qze38.
Import Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af Qze44 Qze36 Qze45 Qze1c Qze47.
Import Qz5b2 Qze48 Qz523 Qz524 Qz562 Qze46 Qze49 Qze1b.
Import Qz510 Qz1ad Qz192 Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab Qz51e.
Import Qz525 Qz1aa Qz52c Qza10 Qza0d Qza0e Qza13 Qzd81 Qze19 Qze02 Qzd80.
Import Qzc45 Qzd90 Qze1a Qze1e Qz318 Qze3a Qzdbe Qze3b Qze42 Qze43 Qze4a.
Import Qz5b3 Qz5b6 Qze4b Qze34 Qze4c Qze4d.
Import Qz583 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a Qze4e Qze29 Qze4f Qz80c Qz817.
Import Qz160f Qz15fb Qz59a Qz1b0 Qz1c3 Qz5a0 Qz5a1 Qz534.
Import Qze51 Qz15fa Qze50 Qz15f7 Qze25 Qze2c Qze1f Qze2d Qze2e Qze2f Qze2a.
Import Qze33 Qze52 Qzdff Qz15f5 Qz15f6 Qz165f Qz848 Qza1 Qza2 Qz8e Qz2e9.
Import Qz3cf Qz7b2 Qzc0 Qz209 Qz7d2 Qz7d8 Qz7ca Qz7ad Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7f0 Qz7f2 Qz7f1 Qz7f3 Qz5da Qz5bf Qz7f4.
Import Qz5c9 Qz7f6 Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81c.
Import Qz81d Qz83a Qz83b Qz822 Qz5ca Qz823 Qz820 Qz846 Qz1660 Qz1661 Qz821.
Import Qz837 Qz804 Qz81a Qz1662 Qz1c6 Qz129 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431.
Import Qz7ce Qzc41 Qz1435 Qza14 Qz1d4 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3.
Import Qz978 Qz2cc Qz2c6 Qz163 Qz7f7 Qz7f8 Qz248 Qz7f9 Qz30f Qz310 Qz7fa Qz7fe.
Import Qz351 Qz34e Qz1663 Qz1664 Qz2ef Qz143a Qz143b Qz13fa Qz143c.
Import Qz255 Qz256 ProtectedGlobal Qz76 Qz13f4 Qz1e2 Qz34d Qz170 Qz7ff Qz824.
Import Qz800 Qz826 Qz7a8 Qz828 Qz93 Qz82a Qz1d6 Qz1665 Qz344 Qz1db Qz345.
Import Qz25e Qz137 Qz346 Qz347 Qz348 Qz349 Qz311 Qz1d1 Qz2c4 Qz34a Qz2d0 Qz34c.
Import Qz95 Qz98 Qz1666 Qz1667 Qz9f1 Qz1480 Qz1668 Qz4c7 Qz1669 Qz166a Qz9a4 Qz839.
Import Qz9a5 Qzcec Qz849 Qz89e.
Import Qz3d0 Qzaf Qz84d Qzd7 Qzced Qzcee Qzcef Qz5bc Qzd74 Qz144b.
Import Qz1455 Qzd7b Qzc42 Qz123c Qz13fc Qzd78 Qz1457 Qzd8d Qzd7a Qz1503 Qz152f Qz13f7.
Import Qzd9 Qzf08 Qz13f8 Qz481 Qz13f9 Qz498 Qz146d Qz13fb Qz459 Qz14b8 Qz1513.
Import Qz152d Qz152e Qz14b9 Qz1471 Qz146e Qz145b Qz146c Qz1469 Qzdea Qz1472 Qz145c Qzf95.
Import Qzd0c Qze6d Qze6c Qz381 Qzff Qz9a Qzed Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343.
Import Qz250 Qz128 Qz3de Qz3ab Qz3b2 Qzb2 Qzc Qz3df Qz3e0 Qz3e1.
Import Qz3e3 Qz3d6 Qz32d Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea.
Import Qz3eb Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz258 Qz3f1 Qz3f4 Qzcb Qz3f6.
Import Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458.
Import Qz41f Qz44f Qz45e Qz45d Qz428 Qz45c Qz45a Qz462 Qz26 Qz45f Qz306 Qz307.
Import Qz308 Qz463 Qz30c Qz309 Qz30a Qz464 Qz465 Qz5ec Qz30b Qz30d Qz30e Qz5ed.
Import Qz5d6 Qz5d4 Qz5d7 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz34b Qz7cf Qz7ae Qz7d0.
Import Qz7d1 Qz339 Qz5d5 Qz208 Qz8b Qzaa Qz1c Qzbc Qzc1 Qzc6 Qzae Qzc8.
Import Qzb7 Qzcc Qzc3 Qzac Qz88 Qz94 Qzcd Qzce Qzd1 Qzb6 Qzb5 Qzd2.
Import Qzd3 Qza8 Qzab Qz25 Qzd4 Qz665 Qz9a8 Qz987 Qz988 Qz5c2 Qz5c6 Qz5c0.
Import Qz9a9 Qz989 Qz353 Qz9cb Qz9cc Qz9cd Qz350 Qz9d8 Qz9d9.
Import Qza02 Qza04 Qza05 Qza03 Qza06 Qza07 Qza08 Qza0a Qza0b Qz795 Qzf0f.
Import Qz145a Qz166b Qze12 Qza2a Qzb48 Qzb49 Qzb33 Qz84f Qz9af Qz9b0 Qz9b1 Qz9c8.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz9e1 Qz9ca Qz9fb.
Import Qz9fa Qz9f9 Qz9f7 Qz637 Qza15 Qz9bd Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8c Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9.
Import Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qzce8 Qzce7 Qz2be Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza01 Qzc44 Qzd73.
Import Qzd02 Qzd69 Qzd6c Qzd75 Qza11 Qzd79 Qzd7f Qzd8a Qz84b Qzd97 Qzdfb Qz1ee.
Import Qzd22 Qzd2e Qz9f8 Qzd2d Qzdfc Qzd8c Qz146b Qz146a Qz13ec Qzd0f Qz1470.
Import Qz1462 Qz1461 Qz1466 Qz1467 Qz13ed Qz1468 Qzffb Qza Qz377 Qz993.
Import Qze59 Qze5d Qz9a2 Qze5e Qze61 Qze65 Qze62 Qz9a7 Qz9aa.
Import Qz193 Qz13a Qz194 Qz1a7 Qz196 Qz70 Qz1a8 Qz1a9 Qz526 Qz530.
Import Qz757 Qz761 Qz760 Qz75e Qz762 Qz763 Qz764 Qz766.
Import Qz52d Qz765 Qz529 Qz76a Qz769 Qz76b Qz76c Qz772 Qzd8e Qz76f.
Import Qz768 Qzd8f Qzd91 Qzd92 Qzd93 Qz76d Qz770 Qzd95 Qzd94 Qzd96 Qze20 Qze22.
Import Qze23 Qzdba Qzdb4 Qzdad Qzdb0 Qze26 Qz758 Qze27 Qze28 Qze31 Qzff3 Qz7cd.
Import Qz33b Qzc96 Qz469 Qz10db Qzc93 Qzc92 Qz10dc Qzce6 Qz10f7 Qz10f8 Qz166c.
Import Qz166d Qz166e Qz1670 Qz1672 Qzc46 Qz166f Qz1673 Qz9be Qz845 Qz305 Qz313.
Import Qz314 Qz315 Qz316 Qz336 Qz337 Qz338 Qz82 Qz33c Qz33d Qz1313 Qz130e Qzcae.
Import Qze0d Qz9c3 Qzcaa Qzc77 Qzebb Qz1314 Qz1675 Qz1677 Qz1676 Qz1678 Qz1679 Qz167a.
Import Qz167c Qz167b Qz147f Qz167d Qz167e Qz167f Qz1680.
Import Qzd76 Qzd77 Qz1681.
Import Qz1682 Qz482 Qz1567 Qz206 Qz200 Qz203 Qz207.
Import Qz1683 Qz9ab.
Import Qz14bb Qz1532 Qz155a Qz155b Qz144a Qzd8b Qz957 Qz147d Qz14a6 Qz14b2 Qz633 Qzd04.
Import Qzb1b Qz1476 Qz14b3 Qz14b4 Qz14af Qz1456 Qz14b6 Qz14b7 Qz14ba Qz1530.
Import Qz1523 Qz14fe Qz14fd Qz14d4 Qz1445 Qz143e Qz14eb Qz1505 Qz1531 Qz1508 Qz1507 Qz152a.
Import Qz1506 Qz1504 Qz14f9 Qz1446.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* bal_idx_stor's twin of separated_builder_index: a ready instance at the global, apart from the
   protected block/transaction segments and the key buffer, and covered by the catalog segments. *)
Definition separated_storage_index {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\table_bytes r=60 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(builder_protected_segments bs tx(old++fresh))r /\apart_from(fun b len=>b=buf /\len=64)r /\
catalog_separates_table segments records zones r.

Lemma separated_storage_index_same_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
state_frame t=state_frame s ->
separated_storage_index s bs pl rows n bo arr tx log builder buf segments records zones ->
separated_storage_index t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros Frame Index.
change(separated_storage_index(state_frame t)bs pl rows n bo arr tx log builder buf segments records zones).
rewrite Frame;exact Index.
Qed.
End Qz193d.

Module Qz193e.
Import Qzd77.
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
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd8b.
Import Qz14bb Qz1504 Qz145a Qz14ba Qz13fc.

Import Qz1532 Qz1507 Qz1445.
Import Qz1535 Qz193d Qz166b.


(* Storage twins of CatalogIndexPeerSet (bal_idx_stor in place of bal_idx_accts). *)
Theorem catalog_index_owned_set_origin_storage {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
separated_storage_index s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_storage_index t bs pl rows n bo arr tx log builder buf next records zones /\
(exists hp top r,heap_ptr_at s hp /\heap_ptr_at t top /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
instance_ready s hp r /\instance_ready t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
destruct G as(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & B & Y & ND & Gr & Bounds).
destruct(Index hp old fresh H B Y Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(extra:=fun b len=>instance_segments r b len \/external b len).
assert(Extra:forall h,heap_ptr_at s h ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P b len [Segment|Other];[|exact(BoundsExternal h P b len Other)].
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct Ready as(L & _ & Wide & Content);exact(table_contents_segments s hp _ _ _ _ Content L Wide b len Segment). }
assert(Sep:forall h xs ys,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall item,List.In item(xs++ys) ->apart_from extra item).
{ intros h xs ys P B' Y' Gr' item In b len c k [Segment|Other] Field.
2:{ exact(ApartExternal h xs ys P B' Y' Gr' item In b len c k Other Field). }
destruct(record_groups_agree s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
pose proof(Apart c k b len (or_intror(or_intror(ex_intro _ item(conj In Field)))) Segment)as Separate'.
unfold segment_apart in *;tauto. }
assert(Orig:active_block_transaction_tables s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
assert(QueryWithIndex:forall h xs ys,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/
exists q,List.In q(xs++ys) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b & len & R & W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(framed_owned_record_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra
Orig Member Slot M T K V Fit QueryWithIndex Extra Sep Run)as(top & os & fs & P & Align & Hi & Bo & Tf & Full & Grow & Keep & _).
assert(SameName:FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true))
by(exact(run_keeps_key _ _ (proj1 storage_allocation_keeps_index) (function_body guestFn_htab_set,s)(proj1 M) eq_refl _ _ Run)).
assert(ReadyAtExit:instance_ready t top r).
{ pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content (Grow hp H) W eq_refl Dom Endian).
intros b len x Seg Cell;exact(Keep b len x (or_intror(or_introl Seg)) Cell). }
split;[|exists hp,top,r;exact(conj H(conj P(conj Name(conj SameName(conj Ready ReadyAtExit)))))].
intros h xs ys P' B' T' Gr';unfold heap_ptr_at in P';rewrite P in P';injection P' as <-.
destruct(record_groups_agree t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- now rewrite SameName.
- split;[exact Width|split;[exact Order|split]].
+ exact ReadyAtExit.
+ split;[|split;[exact Scratch|]].
* intros b len c k Own Seg;destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(Apart b len c k (or_introl Pfx) Seg).
-- exact(Apart b len c k (or_intror(or_introl Tx)) Seg).
-- destruct(proj2(proj1 Full q In)c k b len (or_intror(or_introl Seg)) Sq);unfold segment_apart;auto.
* intros b len Piece;destruct(SeparatedRanges b len Piece)as((p & size & Owned & L & U) & Away).
split;[exists p,size;auto|exact Away].
Qed.
End Qz193e.

Module Qz193f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Import Qz14b5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzdfc Qzd75.
Import Qz144b Qz13f7 ProtectedGlobal Qzc0 Qz14af Qz1455 Qz3c6.
Import Qz14bb Qz1523 Qz13fc.
Import Qze0e Qza01 Qza07 Qzd5 Qze84.
Import Qz1532 Qza0.
Import Qz1533 Qz193d Qz166b.


(* Storage twins of CatalogIndexStorageKey (bal_idx_stor in place of bal_idx_accts). *)
Theorem separated_storage_key_index_frame_storage {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_storage_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
separated_storage_index t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & Catalog).
pose proof(Qze0e.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Globals,H in Ph;injection Ph as <-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a [Bound|[Bound|(q & b & len & R & Seg & Cell)]];apply Around.
- unfold contained_word in Bound;lia.
- unfold contained_word in Bound;lia.
- pose proof(proj2(proj1 Gr q R) _ _ _ _ Region Seg);unfold segment_apart,buf in *;unfold contained_word in Cell;lia. }
destruct(sparse_frame_row_lists s t bs tx hp hp _ old fresh xs ys ltac:(lia) TL (N.le_refl _) B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _ (table_lanes r) _ Content (N.le_refl _) W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(instance_span s hp r b len Ready Seg);unfold contained_word in Cell;right;lia.
Qed.
End Qz193f.

Module Qz1940.
Import Qzd77.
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
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532.
Import Qz155b Qz193d Qz166b Qz155a.

Example witness_preserves_storage_index:forallb(Qz257.entry_ok (builder_index_name true) ws_member)(functions guestAst)=true /\keeps_key (builder_index_name true) ws_member after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.

(* Storage twins of CatalogIndexWitness (bal_idx_stor in place of bal_idx_accts). *)
Lemma separated_index_older_frame_storage {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(builder_index_name true)=FLOOKUP(globals en)(builder_index_name true) ->
separated_storage_index en bs pl rows n bo arr tx log builder buf segments records zones ->
separated_storage_index last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros (h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Hp H Align Span G T Dom Byte Old Name Index.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(represents_block_row last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:instance_group last next owns(old++fresh)).
{ apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(record_groups_agree last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r & Global & Width & Order & Ready & Apart & Scratch & Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame en last hp next _ _ _ (table_lanes r) _ Content (proj1 Span) W eq_refl Dom Byte _).
intros b len x Seg [Cell End];pose proof(instance_span en hp r b len Ready Seg).
pose proof(Apart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
End Qz1940.

Module Qz1941.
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
Import Parameters.

Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9.
Import Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0 Qz1d0 Qz1dd Qz209.
Import Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15 Qz7da Qz7d9 Qz7b1 Qz1e3.
Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz5bd Qz19f Qz1c0 Qz1b6 Qz7f0 Qz7f2.
Import Qz7f1 Qza0 Qz7f3 Qz51e Qz5da Qz432 Qz5bf Qz55b Qz7f4 Qz7f5 Qz382 Qz5c9.
Import Qz7f6 Qz525 Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b.
Import Qz819 Qz818 Qz80b Qz81c Qz12c Qz19a Qz1bd Qz81d Qz195 Qz531 Qz198 Qz537.
Import Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e Qz81e Qz9a4 Qz839 Qz817 Qz81a Qz9a5.
Import Qz83c Qz81f Qzcec Qz848.
Import Qz849 Qz89e Qz847 Qz3d0 Qzaf Qz5ca Qz84d Qz2c1 Qz99 Qzd7 Qzced.
Import Qzcee Qz257 Qz846 Qzcef Qz5bc Qzd74 Qz144b Qz1455 Qzd7b Qzc45 Qza12.
Import Qzc42 Qza0c Qz123c Qzd81 Qz13fc Qzd78 Qz1457 Qza0f Qzd8d Qzd7a Qz1503 Qz152f.
Import Qz1d5 Qz19d Qzc7 Qz89a Qzd5 Qzb1 Qz13ef Qz171 Qzbf Qz22 Qz13f0 Qz192.
Import Qz76 Qz13f3 Qz13f4 Qzc4 Qz1c6 Qz970 Qz10c4 Qz822 Qz13f6 Qzc41 Qz1e2 Qz13f7.
Import Qzd9 Qz256 Qzf08 Qz13f8 Qz481 Qz2ef Qz13f9 Qz13fa Qz498 Qz146d Qz13fb.
Import Qz248 Qz459 Qz14b8 Qz30f Qz310 Qz1513 Qz152d Qz7fa Qz152e Qz14b9 Qz1471 Qz146e.
Import Qz145b Qz146c Qze32 Qz1469 Qz82b Qzdea Qz1d1 Qz1472 Qz145c Qzf12 Qzf95 Qzd0c.
Import Qze6d Qze35 Qze6a Qze6c Qzdff ProtectedGlobal Qz381 Qzff Qz9a Qzed Qz383.
Import Qz100 Qz159 Qzf2 Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f.
Import Qz6f Qzf6 Qz343 Qz250 Qz128 Qz137 Qz3de Qz3ab Qz3b2 Qzb2.
Import Qzc Qz3df Qz136 Qz3e0 Qz3e1 Qz163 Qz11 Qz2c0 Qz3e3 Qz3d6 Qz32d.
Import Qzb4 Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3eb.
Import Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz258 Qz3f1 Qz3f4 Qzcb Qz3f6 Qz3f5.
Import Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458 Qz41f.
Import Qz44f Qz45e Qz45d Qz428 Qz45c Qz45a Qz462 Qz26 Qz45f Qz306 Qz307 Qz308.
Import Qz463 Qz30c Qz309 Qz30a Qz464 Qz465 Qz5ec Qz348 Qz255 Qz30b Qz30d Qz30e.
Import Qz1db Qz5ed Qz5d6 Qz5d4 Qz5d7 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz34b Qz7ce.
Import Qz7cf Qz7ae Qz7d0 Qz7d1 Qz339 Qz5d5 Qz208 Qz8b Qzaa Qz1c Qzeb Qz129.
Import Qza2d Qz13b Qz10c1 Qz13f1 Qz13f2 Qz1002 Qz142f Qz10c5 Qz1430 Qz1000 Qz1431 Qz1432.
Import Qz1433 Qz1436 Qz1437 Qz143a Qzbc Qzc1 Qzc6 Qzae Qzc8 Qzb7.
Import Qz93 Qzcc Qzc3 Qzac Qz88 Qz94 Qzcd Qzce Qzd1 Qzb6 Qzb5 Qzd2.
Import Qzd3 Qza8 Qzab Qz25 Qzd4 Qz665 Qz7f7 Qz7f8 Qz7f9 Qz7fe Qz351 Qz34e.
Import Qz823 Qz7ff Qz824 Qz800 Qz825 Qz826 Qz191 Qz827 Qz7a8 Qz57f Qz828 Qz199.
Import Qz5a1 Qz829 Qz82a Qz1d6 Qz9a8 Qz7e7 Qz987 Qz988 Qz5c2 Qz5c6 Qz5c0.
Import Qz1a1 Qz9a9 Qz989 Qz353 Qz9cb Qz9cc Qz9cd Qz350 Qz9d8.
Import Qz9d9 Qza02 Qza04 Qza05 Qza03 Qz80c Qza06 Qza07 Qza08 Qza0a Qza0b Qz795.
Import Qzf0f Qz145a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation setter:=(function_body guestFn_htab_set).

(* The live bal_idx_stor table: a ready instance at the global's address with 60-byte keys, apart
   from the protected regions and from the 64-byte key buffer. *)
Import Qz166b.
Definition placed_index_live {F}(ref:table_instance)(h0 buf:word 64)(owns:word 64->N->Prop)(s:state 64 F):=
exists hp ix,heap_ptr_at s hp /\aligned 3 hp /\w2n h0<=w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\table_bytes ix=60 /\instance_ready s hp ix /\apart_from(with_builder_buffer owns buf)ix /\table_address ix=table_address ref /\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))).
Lemma placed_index_frame {F} ref h0 buf owns (s t:state 64 F):
state_frame t=state_frame s ->placed_index_live ref h0 buf owns s ->placed_index_live ref h0 buf owns t.
Proof.
intros E (hp & ix & H & A & Rg & G & W & R & Sep & Addr & Orig).
exists hp,ix;split;[change(heap_ptr_at(state_frame t)hp);now rewrite E|split;[exact A|split;[exact Rg|]]].
split;[change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)));now rewrite E|split;[exact W|split;[change(instance_ready(state_frame t)hp ix);now rewrite E|auto]]].
Qed.
Section Alloc.
Context {F:Type}(initial:state 64 F)(root:prog 64)(start:state 64 F)(h0 buf:word 64)(owns:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached Qz15.entry_call initial root start.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->segment_apart b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Context(ref:table_instance).
Lemma placed_index_allocation:forall s t rv,reached root start (index_record_alloc true)s ->has_word s(strlit "kb")buf ->
placed_index_live ref h0 buf owns s ->evaluate(index_record_alloc true,s)=(Some(panSem.Return rv),t) ->
placed_index_live ref h0 buf owns t /\owns_kept owns s t.
Proof.
intros s t rv At K Live Run.
pose proof(reached_trans _ _ _ _ _ _ Root At)as RootA.
pose proof(path_mapped _ _ _ _ M RootA)as Ms;pose proof(proj1 Ms)as C.
destruct Live as(hp & r & H & A & (Lo & Max) & Name & Width & Ready & Apart & Addr & Prior).
destruct(builder_index_allocation_returned_setter true s t rv C Run)as(en & z & ret & Site & SetRun & End).
destruct(builder_fill_setter_source true s en C Site)as(tab & key & val & Table & T & Kk & V).
rewrite(proj2(reached_keeps_key _ _(proj1 storage_allocation_keeps_index)_ _ _ _ C(proj2 storage_allocation_keeps_index)Site)),Name in Table;injection Table as <-.
pose proof(builder_allocation_setter_key true s en buf C K Site)as Arg.
destruct(observed_output_floor table_set_entry_observer(index_record_alloc true)s en setter(w2n hp)
setter_floor_checked C ltac:(vm_compute;reflexivity)(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h & Ptr & Grow & Limit).
assert(SB:sourceBase<=w2n hp)by lia.
destruct(storage_setter_heap_range initial s en M Base RootA(ex_intro _ hp(conj H(conj SB(conj Max A))))Site)
as(h' & P & _ & _ & Al).
rewrite Ptr in P;injection P as <-.
assert(Live:instance_ready en h r).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(reached_domain _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(_ & _ & B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Ap2.
apply(builder_allocation_setter_older_words true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia) Site a);unfold contained_word in Cell;unfold segment_apart in Ap2;lia. }
assert(Bounds:forall b len,with_builder_buffer owns buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len[O|(-> & ->)];[specialize(Owned b len O)|];lia. }
destruct(returning_builder_index_set_bounded_width en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit ltac:(lia)Live Apart
Bounds BufAl ltac:(pose proof(w2n_lt h0);lia) T Arg V SetRun)
as(top & arrays & Hp & Ag & Span & New & Away2 & Rel & Words).
assert(Glob:FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true)).
{ exact(run_keeps_key _ _(proj1 storage_allocation_keeps_index)(index_record_alloc true,s)C(proj2 storage_allocation_keeps_index)_ _ Run). }
split.
- exists top,(replace_arrays r arrays);split;[change(heap_ptr_at(state_frame t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|]]].
split;[rewrite Glob;exact Name|split;[exact Width|split;[|split;[exact Away2|split;[exact Addr|destruct Rel as[Eq|GrowA];[now rewrite Eq|right;cbn;lia]]]]]].
change(instance_ready(state_frame t)top(replace_arrays r arrays));rewrite End;exact New.
- intros b len x O Cell;change(memory(state_frame t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
pose proof(Away b len O)as Ap2;specialize(Owned b len O).
apply(builder_allocation_setter_older_words true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia) Site x);unfold contained_word in Cell;unfold segment_apart in Ap2;lia.
Qed.

End Alloc.
End Qz1941.

Module Qz1942.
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
Import Parameters.

Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9.
Import Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0 Qz1d0 Qz1dd Qz209.
Import Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15 Qz7da Qz7d9 Qz7b1 Qz1e3.
Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz5bd Qz19f Qz1c0 Qz1b6 Qz7f0 Qz7f2.
Import Qz7f1 Qza0 Qz7f3 Qz51e Qz5da Qz432 Qz5bf Qz55b Qz7f4 Qz7f5 Qz382 Qz5c9.
Import Qz7f6 Qz525 Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b.
Import Qz819 Qz818 Qz80b Qz81c Qz12c Qz19a Qz1bd Qz81d Qz195 Qz531 Qz198 Qz537.
Import Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e Qz81e Qz9a4 Qz839 Qz817 Qz81a Qz9a5.
Import Qz83c Qz81f Qzcec Qz848.
Import Qz849 Qz89e Qz847 Qz3d0 Qzaf Qz5ca Qz84d Qz2c1 Qz99 Qzd7 Qzced.
Import Qzcee Qz257 Qz846 Qzcef Qz5bc Qzd74 Qz144b Qz1455 Qzd7b Qzc45 Qza12.
Import Qzc42 Qza0c Qz123c Qzd81 Qz13fc Qzd78 Qz1457 Qza0f Qzd8d Qzd7a Qz1503 Qz152f.
Import Qz1d5 Qz19d Qzc7 Qz89a Qzd5 Qzb1 Qz13ef Qz171 Qzbf Qz22 Qz13f0 Qz192.
Import Qz76 Qz13f3 Qz13f4 Qzc4 Qz1c6 Qz970 Qz10c4 Qz822 Qz13f6 Qzc41 Qz1e2 Qz13f7.
Import Qzd9 Qz256 Qzf08 Qz13f8 Qz481 Qz2ef Qz13f9 Qz13fa Qz498 Qz146d Qz13fb.
Import Qz248 Qz459 Qz14b8 Qz30f Qz310 Qz1513 Qz152d Qz7fa Qz152e Qz14b9 Qz1471 Qz146e.
Import Qz145b Qz146c Qze32 Qz1469 Qz82b Qzdea Qz1d1 Qz1472 Qz145c Qzf12 Qzf95 Qzd0c.
Import Qze6d Qze35 Qze6a Qze6c Qzdff ProtectedGlobal Qz381 Qzff Qz9a Qzed Qz383.
Import Qz100 Qz159 Qzf2 Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f.
Import Qz6f Qzf6 Qz343 Qz250 Qz128 Qz137 Qz3de Qz3ab Qz3b2 Qzb2.
Import Qzc Qz3df Qz136 Qz3e0 Qz3e1 Qz163 Qz11 Qz2c0 Qz3e3 Qz3d6 Qz32d.
Import Qzb4 Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3eb.
Import Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz258 Qz3f1 Qz3f4 Qzcb Qz3f6 Qz3f5.
Import Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458 Qz41f.
Import Qz44f Qz45e Qz45d Qz428 Qz45c Qz45a Qz462 Qz26 Qz45f Qz306 Qz307 Qz308.
Import Qz463 Qz30c Qz309 Qz30a Qz464 Qz465 Qz5ec Qz348 Qz255 Qz30b Qz30d Qz30e.
Import Qz1db Qz5ed Qz5d6 Qz5d4 Qz5d7 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz34b Qz7ce.
Import Qz7cf Qz7ae Qz7d0 Qz7d1 Qz339 Qz5d5 Qz208 Qz8b Qzaa Qz1c Qzeb Qz129.
Import Qza2d Qz13b Qz10c1 Qz13f1 Qz13f2 Qz1002 Qz142f Qz10c5 Qz1430 Qz1000 Qz1431 Qz1432.
Import Qz1433 Qz1436 Qz1437 Qz143a Qzbc Qzc1 Qzc6 Qzae Qzc8 Qzb7.
Import Qz93 Qzcc Qzc3 Qzac Qz88 Qz94 Qzcd Qzce Qzd1 Qzb6 Qzb5 Qzd2.
Import Qzd3 Qza8 Qzab Qz25 Qzd4 Qz665 Qz7f7 Qz7f8 Qz7f9 Qz7fe Qz351 Qz34e.
Import Qz823 Qz7ff Qz824 Qz800 Qz825 Qz826 Qz191 Qz827 Qz7a8 Qz57f Qz828 Qz199.
Import Qz5a1 Qz829 Qz82a Qz1d6 Qz9a8 Qz7e7 Qz987 Qz988 Qz5c2 Qz5c6 Qz5c0.
Import Qz1a1 Qz9a9 Qz989 Qz353 Qz9cb Qz9cc Qz9cd Qz350 Qz9d8.
Import Qz9d9 Qza02 Qza04 Qza05 Qza03 Qz80c Qza06 Qza07 Qza08 Qza0a Qza0b Qz795.
Import Qzf0f Qz145a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz166b.
Import Qz1941.
Import Qzdff Qza0c Qz1c0 Qz1a0.

(* companion predicate on the two concrete builder indices: mutually apart *)
Definition index_pair_apart(ai si:table_instance):=apart_from(instance_segments ai)si /\apart_from(instance_segments si)ai.




Lemma ready_below {F}(s:state 64 F)hp r:instance_ready s hp r ->forall c k,instance_segments r c k ->w2n c+k<=w2n hp.
Proof. intros(B & _ & Wide & C)c k S;destruct(table_contents_segments s hp _ _ _ _ C B Wide c k S)as(_ & _ & Hi);exact Hi. Qed.

(* each segment of a ready table is its header or starts at or above its keys array *)
Lemma ready_arrays_above {F}(s:state 64 F)hp r:
instance_ready s hp r ->forall c k,instance_segments r c k ->
(c=table_address r /\k=88) \/w2n(array_keys(table_arrays_at r))<=w2n c.
Proof.
intros(_ & _ & _ & C);destruct C as(_ & _ & _ & _ & _ & Shape).
assert(Lay:exists pos cap',insertion_table_layout s(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(table_bytes r)(table_stride r)cap' /\cap'=array_capacity(table_arrays_at r)).
{ destruct Shape as[(Lay & _ & _)|(pos & next & ((Lay & _) & _) & _)];[exists(n2w 0)|exists pos];eexists;split;[exact Lay|reflexivity|exact Lay|reflexivity]. }
destruct Lay as(pos & cap' & ((Hd & NE & OE) & K88 & KN & _) & ->).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia].
Qed.

(* relocation of one index above an entry heap h0, the other ready below h0, keeps the pair apart *)



Import Qz81f Qz1b6 Qz5b4 Qz5be Qz1bd.

Lemma slot_value_eq {F}(s:state 64 F)tab off v v':leaf_table_slot s tab off v ->leaf_table_slot s tab off v' ->v=v'.
Proof. intros(_ & A)(_ & B);rewrite A in B;injection B as ->;reflexivity. Qed.

Lemma small_n2w_inj(x y:N):x<dimword 64 ->y<dimword 64 ->(n2w x:word 64)=n2w y ->x=y.
Proof. intros Hx Hy E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by assumption;exact E. Qed.

(* a ready instance at an empty owned table's address lies inside [tab, stop) *)
Lemma owned_table_span {F}(s:state 64 F)stop tab size stride segs hp r:
empty_owned_table s stop tab size stride segs ->instance_ready s hp r ->table_address r=tab ->
forall c k,instance_segments r c k ->w2n tab<=w2n c /\w2n c+k<=w2n stop.
Proof.
intros(ks & ns & ord & half & L & Hd & _ & _ & _ & _ & _ & End & _)(B & W & Wide & C)Addr.
destruct C as(_ & _ & _ & _ & EndR & Shape).
assert(LH:exists pos next,insertion_table_layout s(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(table_bytes r)(table_stride r)(array_capacity(table_arrays_at r)) /\
node_header s(table_address r)(n2w 0)next(array_capacity(table_arrays_at r))(table_stride r)).
{ destruct Shape as[(Lay & Hr & _)|(pos & next & ((Lay & Hr) & _) & _)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Hr). }
destruct LH as(pos & next & Lr & Hr).
rewrite Addr in Lr,Hr.
pose proof L as((H88 & NO & OL) & K88 & KN & _ & _ & _ & S8 & S32 & S40 & _ & S48).
pose proof Lr as((H88' & NO' & OL') & K88' & KN' & _ & _ & _ & S8' & S32' & S40' & _ & S48').
pose proof(slot_value_eq s tab 32 _ _ S32 S32')as Ek.
pose proof(slot_value_eq s tab 40 _ _ S40 S40')as En.
pose proof(slot_value_eq s tab 48 _ _ S48 S48')as Eo.
destruct(Hd 80(n2w(2*half))(or_intror(or_intror(or_introl eq_refl))))as(_ & C80).
destruct(Hr 80(n2w(array_capacity(table_arrays_at r)))(or_intror(or_intror(or_introl eq_refl))))as(_ & C80').
rewrite C80 in C80';injection C80' as Ec0.
pose proof(w2n_lt heap_limit);pose proof(w2n_lt stop).
assert(Ec:2*half=array_capacity(table_arrays_at r)).
{ change((2*half)mod dimword 64=array_capacity(table_arrays_at r)mod dimword 64)in Ec0.
rewrite !N.mod_small in Ec0 by lia;exact Ec0. }
pose proof(slot_value_eq s tab 8 _ _ S8 S8')as Es0.
pose proof(w2n_lt ns);pose proof(w2n_lt(array_nodes(table_arrays_at r))).
assert(Sb1:stride<=w2n ns)by nia.
assert(Sb2:table_stride r<=w2n(array_nodes(table_arrays_at r)))by nia.
assert(Es:stride=table_stride r)by(apply small_n2w_inj;[lia|lia|exact Es0]).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];rewrite ?Addr,<-?Ek,<-?En,<-?Eo,<-?Ec,<-?Es;lia.
Qed.

Import Qzcef Qz13fc.
Example index_names:builder_index_name false=strlit "bal_idx_accts" /\builder_index_name true=strlit "bal_idx_stor".
Proof. vm_compute;split;reflexivity. Qed.

(* base: at bal_init the account index and the storage index are allocated in consecutive intervals *)
Theorem init_pair_apart {F}(s:state 64 F)lo buf ai si ha hs:
initialized_builder_tables s lo buf builder_rows ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ai)) ->instance_ready s ha ai ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address si)) ->instance_ready s hs si ->
index_pair_apart ai si.
Proof.
intros Init Ga Ra Gs Rs.
destruct index_names as(Na & Ns);rewrite Na in Ga;rewrite Ns in Gs.
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(stop1 & _ & _ & _ & stop2 & G2 & _ & E2 & stop3 & G3 & _ & E3 & _).
rewrite G2 in Ga;injection Ga as Aa.
rewrite G3 in Gs;injection Gs as As.
pose proof(owned_table_span s stop2 _ _ _ _ ha ai E2 Ra(eq_sym Aa))as SpA.
pose proof(owned_table_span s stop3 _ _ _ _ hs si E3 Rs(eq_sym As))as SpS.
split.
- intros b n c k Sb Sc;destruct(SpA b n Sb)as(_ & HiA);destruct(SpS c k Sc)as(LoS & _);unfold segment_apart;lia.
- intros b n c k Sb Sc;destruct(SpS b n Sb)as(LoS & _);destruct(SpA c k Sc)as(_ & HiA);unfold segment_apart;lia.
Qed.
End Qz1942.

Module Qz1943.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd77.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzdfc Qzd75.
Import Parameters.
Import Qz144b Qz1455 Qz147d Qz7b2 Qz14a6 Qz14b2 Qz3c6 Qz306 Qz5d8 Qz257 Qz1ee Qz465 Qz30f Qz309 Qzc8c Qz30a Qzaf Qz15 Qz30c Qz45e Qz633 Qz7b1 Qzd04 Qzb1b Qz248 Qz9af Qz7b4 Qz1476 Qz14b3 Qza1.
Import Qz14b4 Qz13fb Qz13fc Qz146e Qz14af Qz1456 Qz123c Qzd81 Qz146d Qz13f8.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1457 Qz14b6 Qz7db Qz7d2.
Import Qz14b7 Qz14b9 Qzdff Qzd8d Qze0d Qz209 Qz819 Qz257.
Import Qz14ba Qz152d Qz152e Qz152f Qzd74 Qz463 Qz5ed Qz7f2.
Import Qz1530 Qz14bb Qz1523.
Import Qz14fe Qz14fd Qz14d4 Qz1445 Qz143e Qz14eb Qz1505 Qz1531 Qz1508 Qz1507 Qz152a.
Import Qz1506.
Import Qz1532 Qz193d Qz166b.
Import Qz1942 Qz166d Qzf0f Qz145a Qzcef Qz13fc.

(* Mutual apartness of the two builder indices, stated on the live globals. Ready instances are
   determined by their address, so this pins the pair at every heap pointer. *)
Definition builder_indices_apart {F}(s:state 64 F):=
forall ai si ha hs,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ai)) ->instance_ready s ha ai ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address si)) ->instance_ready s hs si ->index_pair_apart ai si.

Lemma init_indices_apart {F}(s:state 64 F)lo buf:
initialized_builder_tables s lo buf builder_rows ->builder_indices_apart s.
Proof. intros Init ai si ha hs;exact(init_pair_apart s lo buf ai si ha hs Init). Qed.






(* An index allocation keeps a ready peer table that is apart from the allocated index and from
   the key buffer. *)



(* The account index allocation keeps the storage index separated and the pair apart. *)



(* The storage index allocation keeps the account index separated and the pair apart. *)
End Qz1943.

Module Qz1944.
Import Qzd77.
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
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd8b.
Import Qz14bb Qz1504 Qz145a Qz14ba Qz13fc.

Import Qz1532 Qz1507 Qz1445.


Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd77.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Import Qz14b5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzdfc Qzd75.
Import Qz144b Qz13f7 ProtectedGlobal Qzc0 Qz14af Qz1455 Qz3c6.
Import Qz14bb Qz1523 Qz13fc.
Import Qz1532 Qza0.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Import Qz14b5.
Open Scope N_scope.
Import alignment.
Import Qzdfc Qzd75.
Import Qz144b Qz13f7 ProtectedGlobal Qzc0 Qz14af Qz1455 Qz3c6.
Import Qz14bb Qz1523 Qz13fc.
Import Qze0e Qza01 Qza07 Qzd5 Qze84.
Import Qz1532 Qza0.

Import Qzd77.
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
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qze0e Qza01.
Import alignment.
Import Qz14f9 Qz14d4 Qz14eb Qz1507 Qz1508 Qz145a Qz152b.
Import Qz1532 Qz1534 Qz1535.


Import Qzd77.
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
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz13fc Qz1457.



Import Qz193d Qz166b Qz1532 Qz1533 Qz1535 Qz1536 Qz155b Qz193e Qz193f Qz1940 Qz155a.

Import Qz1943 Qz1942 Qz166d Qzf0f Qz145a Qzc42 Qz1534 Qz13f7 Qzd5.

(* Both builder indices separated against the same catalog witnesses, and mutually apart. *)
Definition separated_index_pair {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:=
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones /\
separated_storage_index s bs pl rows n bo arr tx log builder buf segments records zones /\
builder_indices_apart s.

(* The live instances at s behind a pair invariant. *)
Lemma pair_live {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
exists hp ai si,heap_ptr_at s hp /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ai)) /\instance_ready s hp ai /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address si)) /\instance_ready s hp si /\
(forall b len,instance_segments ai b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp) /\
(forall b len,instance_segments si b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp) /\
apart_from(fun b len=>b=buf /\len=64)ai /\apart_from(fun b len=>b=buf /\len=64)si /\
w2n arr+128<=w2n(table_address ai) /\w2n arr+128<=w2n(table_address si).
Proof.
intros(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds)(Ia & Is & _).
destruct(Ia hp old fresh H B T Gr)as(ai & Na & Wa & Oa & Ra & Pa & Ka & _).
destruct(Is hp old fresh H B T Gr)as(si & Ns & Ws & Os & Rs & Ps & Ks & _).
assert(Span:forall r,instance_ready s hp r ->apart_from(builder_protected_segments bs tx(old++fresh))r ->
forall b len,instance_segments r b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp).
{ intros r R P b len Seg;pose proof(instance_span s hp r b len R Seg)as(L & E).
pose proof R as(Lo & _).
pose proof(P(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as X;unfold segment_apart in X.
change(w2n(n2w 88:word 64))with 88 in X;unfold sourceBase in Lo;lia. }
exists hp,ai,si;split;[exact H|split;[exact Na|split;[exact Ra|split;[exact Ns|split;[exact Rs|]]]]].
split;[exact(Span ai Ra Pa)|split;[exact(Span si Rs Ps)|exact(conj Ka(conj Ks(conj Oa Os)))]].
Qed.

(* The pair apartness survives any step that keeps both live instances ready (at any heap) and both globals. *)
Lemma apart_kept {F}(s t:state 64 F)ai si ha hs ha' hs':
builder_indices_apart s ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ai)) ->instance_ready s ha ai ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address si)) ->instance_ready s hs si ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
instance_ready t ha' ai ->instance_ready t hs' si ->builder_indices_apart t.
Proof.
intros Ap Ga Ra Gs Rs Ka Ks Ra' Rs' ai' si' ha2 hs2 Ga' Ra2 Gs' Rs2.
rewrite Ka,Ga in Ga';rewrite Ks,Gs in Gs';unfold ValWord in Ga',Gs'.
assert(Ea:table_address ai'=table_address ai)by congruence.
assert(Es:table_address si'=table_address si)by congruence.
rewrite(reusable_address_unique t ha2 ha' ai' ai(fresh_instance_is_reusable _ _ _ Ra2)(fresh_instance_is_reusable _ _ _ Ra')Ea).
rewrite(reusable_address_unique t hs2 hs' si' si(fresh_instance_is_reusable _ _ _ Rs2)(fresh_instance_is_reusable _ _ _ Rs')Es).
exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.

Lemma apart_same_frame {F}(s t:state 64 F):state_frame t=state_frame s ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros E Ap ai si ha hs Ga Ra Gs Rs.
change(FLOOKUP(globals(state_frame t))(builder_index_name false)=Some(ValWord(table_address ai)))in Ga.
change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address si)))in Gs.
change(instance_ready(state_frame t)ha ai)in Ra;change(instance_ready(state_frame t)hs si)in Rs.
rewrite E in Ga,Gs,Ra,Rs;exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.

(* A memory frame on both live instances' segments keeps them ready. *)
Lemma live_kept {F}(s t:state 64 F)hp r:
instance_ready s hp r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->instance_ready t hp r.
Proof. intros R D B K;exact(joint_ready_frame s t hp hp r R(N.le_refl _)D B K). Qed.
Lemma separated_builder_index_same_frame_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
state_frame t=state_frame s ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
separated_index_pair t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros E(Ia & Is & Ap);split;[exact(separated_builder_index_same_frame s t bs pl rows n bo arr tx log builder buf segments records zones E Ia)|].
split;[exact(separated_storage_index_same_frame s t bs pl rows n bo arr tx log builder buf segments records zones E Is)|exact(apart_same_frame s t E Ap)].
Qed.
Theorem separated_storage_key_index_frame_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_index_pair s bs pl rows n bo arr tx log builder keybuf segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
separated_index_pair t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf0 Low Hi Early Group(Ia & Is & Ap)Globals D Byte Around.
split;[exact(separated_storage_key_index_frame s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Ia Globals D Byte Around)|].
split;[exact(separated_storage_key_index_frame_storage s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Is Globals D Byte Around)|].
destruct(pair_live s bs pl rows n bo arr tx log builder keybuf segments records zones Group(conj Ia(conj Is Ap)))
as(hp & ai & si & H & Ga & Ra & Gs & Rs & Sa & Ss & _ & _ & Oa & Os).
assert(K:forall r,w2n arr+128<=w2n(table_address r) ->instance_ready s hp r ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r O R b len a Seg Cell;apply Around;pose proof(instance_span s hp r b len R Seg);unfold contained_word in Cell;right;unfold buf0 in *;lia. }
exact(apart_kept s t ai si hp hp hp hp Ap Ga Ra Gs Rs ltac:(now rewrite Globals) ltac:(now rewrite Globals)
(live_kept s t hp ai Ra D Byte(K ai Oa Ra))(live_kept s t hp si Rs D Byte(K si Os Rs))).
Qed.
Lemma separated_index_older_frame_pair {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(builder_index_name false)=FLOOKUP(globals en)(builder_index_name false) ->
FLOOKUP(globals last)(builder_index_name true)=FLOOKUP(globals en)(builder_index_name true) ->
separated_index_pair en bs pl rows n bo arr tx log builder buf segments records zones ->
separated_index_pair last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros G H0 H1 A R Bs Ts D B Mem Ka Ks(Ia & Is & Ap).
split;[exact(separated_index_older_frame en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ka Ia)|].
split;[exact(separated_index_older_frame_storage en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ks Is)|].
destruct(pair_live en bs pl rows n bo arr tx log builder buf segments records zones G(conj Ia(conj Is Ap)))
as(h & ai & si & H & Ga & Ra & Gs & Rs & Sa & Ss & _).
unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
assert(K:forall r,(forall b len,instance_segments r b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory last a=memory en a).
{ intros r S b len a Seg Cell;apply Mem;destruct(S b len Seg);unfold contained_word in Cell;lia. }
exact(apart_kept en last ai si hp hp hp hp Ap Ga Ra Gs Rs Ka Ks
(live_kept en last hp ai Ra D B(K ai Sa))(live_kept en last hp si Rs D B(K si Ss))).
Qed.


Theorem catalog_index_owned_set_origin_pair {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_index_pair t bs pl rows n bo arr tx log builder buf next records zones /\
(exists hp top r,heap_ptr_at s hp /\heap_ptr_at t top /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) /\
instance_ready s hp r /\instance_ready t top r) /\
(exists hp top r,heap_ptr_at s hp /\heap_ptr_at t top /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
instance_ready s hp r /\instance_ready t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal(Ia & Is & Ap) Ext Run.
destruct(catalog_index_owned_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Ia Ext Run)
as(A & (h1 & t1 & ai & H1 & T1 & Ga & Ka & Ra & Ra')).
destruct(catalog_index_owned_set_origin_storage s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Is Ext Run)
as(S & (h2 & t2 & si & H2 & T2 & Gs & Ks & Rs & Rs')).
split;[split;[exact A|split;[exact S|exact(apart_kept s t ai si h1 h2 t1 t2 Ap Ga Ra Gs Rs Ka Ks Ra' Rs')]]|].
split;[exists h1,t1,ai;tauto|exists h2,t2,si;tauto].
Qed.
Theorem catalog_index_owned_set_pair {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_index_pair t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros;eapply proj1;eapply(@catalog_index_owned_set_origin_pair F);try eassumption.
Qed.
Theorem catalog_index_peer_set_pair {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_index_pair t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query Index Ext Run.
eapply(catalog_index_owned_set_pair s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones
(fun _ _=>False) G Member Slot M T K V Fit);[|intros;contradiction|intros ? ? ? ? ? ? ? ? ? ? ? ? Bad;contradiction|exact Index|exact Ext|exact Run].
intros hp old fresh B Y Gr a Q;destruct(Query hp old fresh B Y Gr a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W].
Qed.
End Qz1944.

Module Qz1945.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qz1565 Qz14fd Qz14d4 Qza12 Qz819 Qza0c Qz13fc Qzf0f Qz145a.

Open Scope N_scope.

Import Qz1566.

(* catalog_reads_before with the same bound for the live storage index. *)
Definition catalog_reads_before_pair {F}(s:state 64 F)hp directory segments records zones ceiling:=
catalog_reads_before s hp directory segments records zones ceiling /\
(forall item,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address item)) ->
instance_ready s hp item ->forall b len,instance_segments item b len ->w2n b+len<=ceiling).

Lemma catalog_reads_before_frontier_pair {F}(s:state 64 F)hp directory segments records zones ceiling:
catalog_directory s hp directory segments records zones ->w2n hp<=ceiling ->
catalog_reads_before_pair s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split;[exact(catalog_reads_before_frontier s hp directory segments records zones ceiling Dir Bound)|].
intros item _ (Floor & Width & Stride & Contents) b len Piece.
pose proof(table_contents_segments _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_ & _ & End);lia.
Qed.

Lemma catalog_reads_before_frame_pair {F}(s t:state 64 F)hp top directory segments more records zones ceiling index sindex:
catalog_directory s hp directory segments records zones ->
catalog_reads_before_pair s hp directory segments records zones ceiling ->
(forall b len,directory_read_piece s hp directory segments records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
instance_ready s hp index ->instance_ready t top index ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address sindex)) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
instance_ready s hp sindex ->instance_ready t top sindex ->
catalog_reads_before_pair t top directory more records zones ceiling.
Proof.
intros Dir (Reads & SReads) Keep Global Same Old New SGlobal SSame SOld SNew;split.
- exact(catalog_reads_before_frame s t hp top directory segments more records zones ceiling index Dir Reads Keep Global Same Old New).
- intros item Name Ready b len Piece.
assert(At:table_address item=table_address sindex).
{ rewrite SSame,SGlobal in Name;now injection Name. }
pose proof(reusable_address_unique t top top item sindex
(fresh_instance_is_reusable t top item Ready)(fresh_instance_is_reusable t top sindex SNew)At)as ->.
exact(SReads sindex SGlobal SOld b len Piece).
Qed.
End Qz1945.

Module Qz1946.
Import Qzd77.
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
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qze0e Qza01.
Import alignment.
Import Qz14f9 Qz14d4 Qz14eb Qz1507 Qz1508 Qz145a Qz152b.
Import Qz1532 Qz1534 Qz1535.
Import Qz1536 Qz193d Qz1944 Qz1945.

(* Pair (account + storage index) version of CatalogIndexCodeMark. *)

Theorem catalog_index_code_mark_pair {F}(s t:state 64 F) bs pl rows n bo arr tx log builder keybuf segments next records zones:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_index_pair s bs pl rows n bo arr tx log builder keybuf segments records zones ->
(forall b len,segments b len ->next b len) ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
separated_index_pair t bs pl rows n bo arr tx log builder keybuf next records zones.
Proof.
intros M G Index Ext addr FitKey Addr Run.
pose proof G as(hp & old & fresh & _ & _ & _ & BsFit & TxFit & Bs & Ts & Block & Tx & _ & Gr & Bounds).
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
assert(Ie:separated_index_pair en bs pl rows n bo arr tx log builder keybuf segments records zones)
by(exact(separated_builder_index_same_frame_pair s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index)).
refine(separated_builder_index_same_frame_pair fin t bs pl rows n bo arr tx log builder keybuf next records zones Exit _).
refine(catalog_index_peer_set_pair en fin bs pl rows n bo arr tx log builder false row (table_address item) addr (n2w 1) rv keybuf segments next records zones
Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia) _ Ie Ext Body).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b & len & R & C);exists b,len;auto.
Qed.
End Qz1946.

Module Qz1947.
Import Qzd77.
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
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532 Qz155a.
Import Qz1940 Qz155b Qz193d Qz1944 Qz1945 Qz1946.

(* Pair (account + storage index) version of CatalogIndexWitness. *)

Theorem catalog_index_witness_return_pair input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->separated_index_pair en bs pl rows n bo arr tx log builder buf segments records zones ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
separated_index_pair last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz15.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
apply(separated_index_older_frame_pair en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) C (proj2 witness_preserves_index) _ _ Run).
- exact(run_keeps_key _ _ (proj1 witness_preserves_storage_index)(after_block_read,en) C (proj2 witness_preserves_storage_index) _ _ Run).
Qed.
End Qz1947.

Module Qz1948.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Import Qz14b5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz80b Qzd8a Qzd97 Qz9a8 Qzd89.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1501 Qze0f Qz9a9 Qz1455.
Import SourceSemantics.
Import Qz150e Qze78 Qz1456 Qz1510 Qzd0f Qz9cc Qzd22 Qzd2e Qz7ca Qz45e Qz9f8 Qz26 Qza14.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz45f Qz1511 Qz1512 Qz13fb Qz146e Qz9cc.
Import Qz14b6 Qz14a4 Qz1519 Qz1517 Qz151a Qz8a5 Qzaff Qz13fa Qz7b2 Qz7b0 Qz7b1 Qz9f1 Qzd89 Qz7ca Qz257 Qzb1b Qza1 Qz9af.
Import Qz1521 Qz14a5 Qz1480.
Import Qz1481 Qz1528 Qz14bb Qzd77 Qz151f Qz7f8 Qz1515 Qz1514 Qz1513 Qz1483 Qz144c Qz1516.
Import alignment.

Import Qz1537 Qz1553 Qz155e Qz1506 Qz1563 Qz1562 Qzf0f Qz145a Qz1534 Qza01 Qz14f9 Qz14d4 Qz1508 Qz14eb Qz1509 Qz14ff Qz1532 Qza0.

Import Qz1564 Qz193d Qz1944 Qz1945 Qz1946 Qz1947.

(* Pair (account + storage index) version of CatalogAccountScan. *)

Definition withdrawal_scan_catalog_pair {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell.

Lemma withdrawal_scan_catalog_frame_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
state_frame t=state_frame s ->withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
exists hp,segments,records,zones;split.
- exact(catalog_directory_same_frame s t hp directory segments records zones Frame Dir).
- split.
+ change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+ split;[|exact(conj Floor(conj Bound Regions))].
exact(separated_builder_index_same_frame_pair s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End Qz1948.

Module Qz1949.
Import Base Classical.
Import words.
Import panSem.
Import Qz1566 Qz1564 Qz1508 Qz14ff Qz14d4 Qz1532 Qzd77 Qz1a0 Qza0 Qz14f9 Qz1534.

Open Scope N_scope.

Import Qz1567 Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948.

(* Pair (account + storage index) version of WithdrawalCatalogReadBound. *)

Definition withdrawal_catalog_before_pair {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\
catalog_reads_before_pair s hp directory segments records zones ceiling.

Lemma withdrawal_catalog_before_forget_pair {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & _).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.
Lemma withdrawal_catalog_before_seed_pair {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
heap_ptr_at s hp ->w2n hp<=ceiling ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(h & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions) Hp End.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists hp,segments,records,zones.
exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound(conj Regions
(catalog_reads_before_frontier_pair s hp directory segments records zones ceiling Dir End))))))).
Qed.
Lemma withdrawal_catalog_before_same_frame_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
state_frame t=state_frame s ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Same (hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
exists hp,segments,records,zones;split.
- exact(catalog_directory_same_frame s t hp directory segments records zones Same Dir).
- split.
+ change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+ split.
* exact(separated_builder_index_same_frame_pair s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)buf segments records zones Same Ix).
* split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(catalog_reads_before_pair(state_frame t)hp directory segments records zones ceiling).
now rewrite Same.
Qed.
End Qz1949.

Module Qz194a.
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
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd77.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd8b.
Import Qz1504 Qz14fe Qz14fd Qz14f9 Qz14d4 Qz14eb Qz1505 Qz1446 Qz143c Qz13fa Qz257 Qz143e Qz1445.
Import Qz1507 Qz152a Qz1508.
Import Qz152b Qz1564 Qz1535 Qz1532 Qz1566 Qz1567 Qz1509 Qz14ff Qz145a Qza01.

Import Qz1576 Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949.

(* Pair (account + storage index) version of WithdrawalCatalogRecordSet. *)

Theorem withdrawal_catalog_owned_record_set_before_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret (external:word 64->N->Prop) ceiling:
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder owns Group (hp & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions & Reads)
Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsFit & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
destruct Snap as(os & fs & B & Y & Gr & Sep).
destruct(catalog_owned_record_set_snapshot s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot
M T K V Fit Query (ExtBounds hp (proj1 Dir)) ExtApart
ltac:(intros xs ys B' Y' Gr';destruct(record_groups_agree s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep) Run)
as(top & more & Grow & Progress & Final & Tables & Retains & Keep & DirKeep).
destruct(catalog_index_owned_set_origin_pair s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index (proj1 Progress) Run)
as(Index' & (h & dest & index & OldHp & NewHp & Name & Same & Old & New) & (h2 & dest2 & sindex & OldHp2 & NewHp2 & SName & SSame & SOld & SNew)).
unfold heap_ptr_at in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as <-.
rewrite(proj1 Final)in NewHp;injection NewHp as <-.
unfold heap_ptr_at in OldHp2,NewHp2;rewrite(proj1 Dir)in OldHp2;injection OldHp2 as <-.
rewrite(proj1 Final)in NewHp2;injection NewHp2 as <-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(catalog_address_floor_after_growth hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(withdrawal_scan_regions_grow hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia) TxFit ltac:(lia) ltac:(lia) ltac:(lia) Regions).
- apply(catalog_reads_before_frame_pair s t hp top directory parts more records zones ceiling index sindex
Dir Reads (fun b len D a C=>DirKeep b len a D C) Name Same Old New SName SSame SOld SNew).
Qed.
Theorem withdrawal_catalog_owned_record_set_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret (external:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _).
pose proof(withdrawal_catalog_before_seed_pair s h bs pl rows n bo arr tx log buf cell directory floor
(w2n h) Catalog Ptr (N.le_refl _))as Before.
destruct(withdrawal_catalog_owned_record_set_before_pair s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret external (w2n h) Group Before Cell Buf Code Member Slot M T K V Fit
Query ExtBounds ExtApart Run)as(Updated & Keep).
exact(conj(withdrawal_catalog_before_forget_pair t bs pl rows n bo arr tx log buf cell directory floor _ Updated)Keep).
Qed.
Theorem withdrawal_catalog_record_set_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret:
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query Run.
assert(ExtQuery:forall h os fs,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h owns(os++fs) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/False \/
exists q,List.In q(os++fs) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W]. }
exact(proj1(withdrawal_catalog_owned_record_set_pair s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret (fun _ _=>False) Group Catalog Cell Buf Code Member Slot M T K V Fit ExtQuery
ltac:(intros;contradiction) ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction) Run)).
Qed.
End Qz194a.

Module Qz194b.
Import Qzd77.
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
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd8a Qz84b.
Import Qzd8b.
Import Qzd97.
Import Qz1781 Qzd7f Qzc45 Qz89e.
Open Scope N_scope.
(* P5 head seed: the mark tables (ts+8, ts+40) differ from the six other transaction tables. *)
Lemma tx_slot_tables_apart {F}(s:state 64 F)bs pl rows n bo arr tx log builder w j a b:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In w[8;40] ->List.In j[16;32;48;64;24;56] ->gas_cell s tx w=Word a ->gas_cell s tx j=Word b ->a<>b.
Proof.
intros(hp & old & fresh & _ & _ & _ & _ & _ & _ & _ & _ & Tx & Unique & _)Iw Ij Ga Gb Eq;subst b.
rewrite map_app in Unique;apply List.NoDup_app_remove_l in Unique.
unfold tx_rows in Tx.
inversion Tx as[|? y1 ? ys1 R1 T1];subst;clear Tx.
inversion T1 as[|? y2 ? ys2 R2 T2];subst;clear T1.
inversion T2 as[|? y3 ? ys3 R3 T3];subst;clear T2.
inversion T3 as[|? y4 ? ys4 R4 T4];subst;clear T3.
inversion T4 as[|? y5 ? ys5 R5 T5];subst;clear T4.
inversion T5 as[|? y6 ? ys6 R6 T6];subst;clear T5.
inversion T6 as[|? y7 ? ys7 R7 T7];subst;clear T6.
inversion T7 as[|? y8 ? ys8 R8 T8];subst;clear T7.
inversion T8;subst;clear T8.
destruct R1 as((_ & G1) & _);destruct R2 as((_ & G2) & _);destruct R3 as((_ & G3) & _);destruct R4 as((_ & G4) & _);
destruct R5 as((_ & G5) & _);destruct R6 as((_ & G6) & _);destruct R7 as((_ & G7) & _);destruct R8 as((_ & G8) & _).
cbn[record_offset]in G1,G2,G3,G4,G5,G6,G7,G8.
cbn[map]in Unique.
repeat match goal with H:List.NoDup(_::_)|-_ =>apply List.NoDup_cons_iff in H as[? H] end.
cbn[List.In]in Iw,Ij.
destruct Iw as[<-|[<-|[]]];destruct Ij as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
match goal with Ha:gas_cell s tx ?w=Word a,Hb:gas_cell s tx ?j=Word a |- _ =>
repeat match goal with G:gas_cell s tx w=Word(table_address ?y) |- _ =>rewrite G in Ha;injection Ha as Ha;clear G end;
repeat match goal with G:gas_cell s tx j=Word(table_address ?y) |- _ =>rewrite G in Hb;injection Hb as Hb;clear G end end;
subst a;cbn[List.In]in *;intuition congruence.
Qed.
End Qz194b.

Module Qz194c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1564 Qz1576 Qzdf8 Qz9a8 Qzd7f Qzd97 Qz89e Qz84d Qz848 Qzd78 Qzd77 Qza01 Qzc45 Qza0 Qzc7 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qz12c Qza12 Qzd7b Qzd79 Qz1bd Qzb Qz80b Qz819.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz157c Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a.

(* Pair (account + storage index) version of CatalogReadMark. *)

Import Qz1781 Qz194b Qz819 Qzd7f Qzc45.
(* P5 head seed: the 88-byte headers of the journal targets and the destruction and creation tables. *)
Definition journal_header {F}(s:state 64 F)(tx a:word 64):=
exists j tab,List.In j[16;32;48;64;24;56] /\gas_cell s tx j=Word tab /\contained_word tab 88 a.
Definition txh_or_older {F}(bs tx:word 64)(x y:state 64 F):=
forall a,(88<=w2n a /\w2n a+8<=w2n bs) \/contained_word tx 72 a \/journal_header x tx a ->memory y a=memory x a.
Lemma nodup_app_disjoint {A}(l1 l2:list A)x:List.NoDup(l1++l2) ->List.In x l1 ->List.In x l2 ->False.
Proof.
induction l1 as[|y ys IH];intros Nd I1 I2;[destruct I1|].
cbn in Nd;apply List.NoDup_cons_iff in Nd as(Ny & Nd).
destruct I1 as[<-|I1];[apply Ny;apply List.in_or_app;right;exact I2|exact(IH Nd I1 I2)].
Qed.
Lemma journal_row j:List.In j[16;32;48;64;24;56] ->exists r,List.In r tx_rows /\record_offset r=j.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 32 20 24 8)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)|
exists(Build_record_table 24 52 56 32)|exists(Build_record_table 56 20 24 8)];
(split;[unfold tx_rows;cbn[List.In];tauto|reflexivity]).
Qed.
Lemma block_tx_tables_apart {F}(s:state 64 F)bs pl rows n bo arr tx log builder j a b:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In j[16;32;48;64;24;56] ->gas_cell s bs 72=Word a ->gas_cell s tx j=Word b ->a<>b.
Proof.
intros(hp & old & fresh & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & Unique & _)Ij Ga Gb Eq;subst b.
destruct(row_binding_member s bs _ old account_index_table Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(xs & q & ys & Eq1 & ((_ & Gq) & _)).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fresh r Tx Ir)as(xs' & q' & ys' & Eq2 & ((_ & Gq') & _)).
change(gas_cell s bs 72=Word(table_address q))in Gq.
change(gas_cell s tx(record_offset r)=Word(table_address q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(nodup_app_disjoint _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem catalog_read_mark_headers {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool) addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then account_index_table else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[account_index_table] else tx_rows).
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,leaf_table_slot s base(record_offset row)(table_address r)).
{ destruct block;cbn[base specs]in *.
- destruct(row_binding_member s bs _ _ row Bl Member)as(xs & r & ys & _ & S & _);exists r;exact S.
- destruct(row_binding_member s tx _ _ row Tr Member)as(xs & r & ys & _ & S & _);exists r;exact S. }
destruct Selected as(r & Slot).
assert(Dest:eval s(writer_field kind)=Some(ValWord(table_address r))).
{ destruct block;cbn[kind base row]in *.
- exact(withdrawal_field_value s "bs" bs 72 (table_address r) Bs Slot).
- exact(withdrawal_field_value s "ts" tx 8 (table_address r) Ts Slot). }
change(evaluate(withdrawal_write_call kind (Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=function_body guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Same:state_frame en=state_frame s)by(reflexivity).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(withdrawal_scan_catalog_frame_pair s en bs pl rows n bo arr tx log buf cell directory floor Same Catalog)as Ce.
assert(De:gas_cell en base(record_offset row)=Word(table_address r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a In;rewrite Width in In.
refine(preblock_query_covered bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)
Near ltac:(pose proof(w2n_lt hp);lia) a In). }
assert(Tab:has_word en(strlit "t")(table_address r))by(destruct block;reflexivity).
assert(K:has_word en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:has_word en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(active_record_set_with_peer_headers en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Peer & Keep).
split;[exact Tables|split].
- apply(withdrawal_scan_catalog_frame_pair last (set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
refine(withdrawal_catalog_record_set_pair en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v
Ge Ce Cell Buf Key Member De M Tab K V Fit _ Eval).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W).
- split;[exact Keep|].
intros a(j & tab & Ij & Gj & Cj).
destruct(journal_row j Ij)as(r' & Ir & Or).
apply(Peer r' tab a Ir);[rewrite Or;exact Gj| |exact Cj].
intro SameTab;subst tab.
destruct block;cbn[row base]in De.
+ exact(block_tx_tables_apart s bs pl rows n bo arr tx log builder j _ _ Group Ij De Gj eq_refl).
+ exact(tx_slot_tables_apart s bs pl rows n bo arr tx log builder 8 j _ _ Group ltac:(left;reflexivity) Ij De Gj eq_refl).
Qed.
Theorem catalog_address_read_mark_txh {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool) addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor /\
txh_or_older bs tx s t.
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
destruct(catalog_read_mark_headers s t bs pl rows n bo arr tx log buf cell directory floor block addr
M Group Catalog Cell Buf Key Lo Near Addr Run)as(Tables & Final & Keep & Hd).
split;[exact Tables|split;[exact Final|]].
intros a[(Low & Early)|[In|H]];[| |exact(Hd a H)].
- apply(Keep(n2w 88)(w2n bs+80-88)a).
+ left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Keep tx 72 a(or_intror(conj eq_refl eq_refl))In).
Qed.
End Qz194c.

Module Qz194d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1564 Qz1576 Qzdf8 Qz9a8 Qzd7f Qzd97 Qz89e Qz84d Qz848 Qzd78 Qzd77 Qza01 Qzc45 Qza0 Qzc7 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qz12c Qza12 Qzd7b Qzd79 Qz1bd Qzb Qz80b Qz819.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz157c Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a.

(* Pair (account + storage index) version of CatalogReadMark. *)

Import Qz194c Qza0c Qza12 Qz1a0 Qz81e.
(* P5 head seed: layout of the journal-target headers under the active tables. *)
Lemma journal_header_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder j tab:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In j[16;32;48;64;24;56] ->gas_cell s tx j=Word tab ->
exists hp,heap_ptr_at s hp /\88<=w2n tab /\w2n tab+88<=w2n hp /\
forall b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->segment_apart b len tab 88.
Proof.
intros G Ij Gj.
pose proof G as(hp & old & fresh & H & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fresh r Tx Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset r)=Word(table_address q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q(old++fresh))by(apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q Iq)as((Base & Width & Str & Rep) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;split;reflexivity).
destruct(table_contents_segments s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo & _ & Hi).
exists hp;rewrite Tq;refine(conj H(conj Lo(conj Hi _))).
intros b len O;exact(Apart b len _ _ O Seg).
Qed.
End Qz194d.

Module Qz194e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1564 Qz1576 Qzdf8 Qz9a8 Qzd7f Qzd97 Qz89e Qz84d Qz848 Qzd78 Qzd77 Qza01 Qzc45 Qza0 Qzc7 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qz12c Qza12 Qzd7b Qzd79 Qz1bd Qzb Qz80b Qz819.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz157c Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a.

(* Pair (account + storage index) version of CatalogReadMark. *)

Import Qz194c Qz194d Qza0c Qza12 Qz1a0 Qz81e Qzd8c Qzd80 Qz136 Qz96 Qz16f6 Qz9b Qzc45 Qz89e.
Import Parameters.
(* P5 head seed: journal-target headers against the message tables and the child frame. *)
Lemma header_msg_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a:
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->journal_header s tx a ->
w2n a+8<=scratchStart /\(forall off,off+8<=176 ->a<>(msg+n2w off)%w).
Proof.
intros Cover(hp & old & fresh & warm & H & _ & Lim & _ & TF & FM & MF & FH & _ & Ts & _ & Tx & _ & Group & _ & Bounds)(j & tb & Ij & Gj & Ca).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fresh r Tx Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset r)=Word(table_address q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Group q Iq)as((Base & Width & Str & Rep) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;split;reflexivity).
destruct(table_contents_segments s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo & _ & Hi).
assert(Mreg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
pose proof(Apart _ _ _ _ Mreg Seg)as Sep;unfold segment_apart in Sep.
pose proof limit_scratch;rewrite<-Tq in *;destruct Ca as[C1 C2].
split;[lia|].
intros off Off Eq';apply(f_equal w2n)in Eq';rewrite frame_slot_offset in Eq' by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma header_child_apart {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a child:
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->journal_header s tx a ->frame_record child ->
forall off,off<=280 ->a<>(child+n2w off)%w.
Proof.
intros Cover O Ha(Lo & Hi & _)off Off Eq.
destruct(header_msg_layout s bs pl rows n bo arr tx log builder msg fence first owns a Cover O Ha)as(Sc & _).
apply(f_equal w2n)in Eq;change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz194e.

Module Qz194f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1564 Qzd7f Qzd77 Qz155b Qz14fe Qz14fd Qz1531 Qz14eb Qzdfc Qzd7b Qzd79 Qzd78 Qzc42 Qza12 Qz819 Qza0c Qz14ff Qz14d4 Qz13fc Qz1532 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qz2ef Qz1e3 Qz1a0 Qz9b Qz9d9 Qzb Qz1566 Qz1567.
Open Scope N_scope.

Import Qz156d Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a.

(* Pair (account + storage index) version of ActiveCatalogAllocation. *)

Theorem active_catalog_older_frame_before_pair {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group (h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,OldHp;rewrite OldHp in H;injection H as <-.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsEnd & TxEnd & _ & _ & _ & _ & _ & Gr & Range).
unfold heap_ptr_at in Ptr;rewrite OldHp in Ptr;injection Ptr as <-.
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx bs 80)
by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Part a (Lo & End).
destruct(directory_piece_bounds s hp directory parts records zones Dir b len Part)as(Begin & _ & Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Names;right;right;right;left;reflexivity).
assert(IndexNameS:FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true))
by(apply Names;right;right;right;right;left;reflexivity).
split.
- exact(active_table_frame s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+ refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M Dom Byte NewHp
(proj1 Span)(or_introl eq_refl) _ _).
* apply Names;right;right;left;reflexivity.
* exact DirectoryKeep.
+ split.
* refine(proj1(catalog_snapshot_after_growth s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones
Snap (directory_growth_refl _ _ _ _) (proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _)).
-- split;[exact Dom|intros a (L & R);apply Words;lia].
-- split;[exact Dom|intros a (L & R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg (Lo & End).
destruct(proj1(proj1 All r Mem))as(Base & Width & Wide & Live).
destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
* split.
-- exact(separated_index_older_frame_pair s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName IndexNameS Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(proj1 Ix hp os fs OldHp Block Tx Full)as(index & Global & _ & _ & Ready & _).
destruct(proj1(proj2 Ix) hp os fs OldHp Block Tx Full)as(sindex & SGlobal & _ & _ & SReady & _).
refine(catalog_reads_before_frame_pair s t hp top directory parts parts records zones ceiling index sindex
Dir Reads DirectoryKeep Global IndexName Ready _ SGlobal IndexNameS SReady _).
{ pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Content
(proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg (Lo & End).
destruct(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia. }
{ pose proof SReady as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes sindex) _ Content
(proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg (Lo & End).
destruct(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia. }
Qed.
Theorem active_catalog_older_frame_pair {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group Catalog OldHp NewHp Align Span Dom Byte Words Names.
pose proof(withdrawal_catalog_before_seed_pair s hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Catalog OldHp (N.le_refl _))as Before.
destruct(active_catalog_older_frame_before_pair s t hp top bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) M Group Before OldHp NewHp Align Span Dom Byte Words Names)as(Updated & Bound).
exact(conj Updated(withdrawal_catalog_before_forget_pair t bs pl rows n bo arr tx log buf cell directory floor _ Bound)).
Qed.
Import Qz508 Qz822 Qz465 Qz309 Qz30f Qz1ee Qzafe Qz156c Qz1487 Qza0 Qz45e Qz257 Qzdfe.
Example empty_storage_global:
forallb(fun k=>forallb(Qz257.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family empty_sender_call)[builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_empty_account_catalog_pair {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start empty_sender_call s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n sponge_frontier<=w2n bs ->evaluate(empty_sender_call,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M B At Group Catalog Front Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & _).
destruct(returning_empty_account_heap_frame start s t hp M B At Ptr A Limit ltac:(lia) Run)
as(top & [Old New Align Span _ _ Domain Byte Keep] & Names).
assert(NamesS:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;assert(In2:List.In k([strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]++[builder_index_name true]))by exact In.
destruct(List.in_app_or _ _ k In2)as[I|[<-|[]]];[exact(Names k I)|].
pose proof empty_storage_global as Keys;cbn[forallb]in Keys;rewrite Bool.andb_true_r in Keys;apply andb_true_iff in Keys as(OK & Key).
exact(run_keeps_key _ _ OK (empty_sender_call,s)(proj1(path_mapped _ _ _ _ M At))Key _ _ Run). }
exact(active_catalog_older_frame_pair s t hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M At) Group Catalog Old New Align Span Domain Byte (fun a _ H=>Keep a H) NamesS).
Qed.
End Qz194f.

Module Qz1950.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz9cc Qza14 Qza0 Qz822 Qza27 Qz11 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz157d Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f.

(* Pair (account + storage index) version of CatalogOptionalActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):state_frame t=state_frame s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame (Group & Catalog);split.
- change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame_pair s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame_pair.




End ActiveAccountLookup.
End Qz1950.

Module Qz1951.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157d Qz156d Qzafe Qzc41 Qz1487 Qz45f Qzb1 Qz157c Qz1564 Qz1559 Qz155b Qzdfe Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qz9cc Qza14 Qza0 Qz822 Qza27 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz157e Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f Qz1950.

(* Pair (account + storage index) version of CatalogAccountActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).


End ActiveAccountLookup.
End Qz1951.

Module Qz1952.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157e Qz1150 Qz1537 Qz1509 Qz14eb Qzd02 Qz9af Qz9b0 Qz84f Qz257 Qzd04 Qz1493 Qzd6b Qz157f Qz342 Qz157d Qz156d Qzafe Qzc41 Qz1487 Qz45f Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qz9cc Qza14 Qza0 Qz822 Qza27 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1580 Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f Qz1950 Qz1951.

(* Pair (account + storage index) version of CatalogExternalCode. *)

Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).




End ExternalCode.
End Qz1952.

Module Qz1953.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144b Qz1455 Qzd7b Qz847 Qz89e Qzc45 Qza12 Qzc42 Qza0c Qz96 Qz819 Qz123c Qz848.
Open Scope N_scope.
Import Parameters.
Import Qzd77.
Import Qzd74 Qzcef Qzd81 Qz13fc Qzd78 Qz1457 Qza0f Qzd8d Qz5bd.
Import Qz1458.
Theorem initialized_builder_index_pair {F}(s:state 64 F)lo buf hp:
sourceBase<=w2n lo ->w2n buf+64<=w2n hp ->initialized_builder_tables s lo buf builder_rows ->
exists account storage (cut:word 64),
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address account)) /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address storage)) /\
table_bytes account=28 /\table_bytes storage=60 /\instance_ready s hp account /\instance_ready s hp storage /\
(forall b n,instance_segments account b n ->w2n lo<=w2n b /\w2n b+n<=w2n cut) /\
(forall b n,instance_segments storage b n ->w2n cut<=w2n b /\w2n b+n<=w2n buf).
Proof.
intros Low Fit (acct & _ & A & _ & stor & NameA & B & Ea & stop & NameS & C & Es & End).
change(w2n stop<=w2n buf)in End.
destruct(empty_row_instance s acct stor (Build_record_table 0 28 32 32) ltac:(lia)
ltac:(split;[change(table_key_width 28);unfold table_key_width;tauto|split;[vm_compute;discriminate|reflexivity]]) Ea)
as(ra & AddrA & SizeA & _ & ReadyA).
destruct(empty_row_instance s stor stop (Build_record_table 0 60 64 32) ltac:(lia)
ltac:(split;[change(table_key_width 60);unfold table_key_width;tauto|split;[vm_compute;discriminate|reflexivity]]) Es)
as(rs & AddrS & SizeS & _ & ReadyS).
assert(Lift:forall r h,instance_ready s h r ->w2n h<=w2n hp ->instance_ready s hp r).
{ intros r h (Base & Width & Wide & Content) Below;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s s h hp _ _ _ (table_lanes r) _ Content Below Width eq_refl eq_refl eq_refl _);reflexivity. }
exists ra,rs,stor;split;[rewrite AddrA;exact NameA|split;[rewrite AddrS;exact NameS|]].
split;[exact SizeA|split;[exact SizeS|split;[apply(Lift _ _ ReadyA);lia|split;[apply(Lift _ _ ReadyS);lia|]]]].
split;intros b n Seg.
- destruct(instance_span s stor ra b n ReadyA Seg)as(L & H);rewrite AddrA in L;lia.
- destruct(instance_span s stop rs b n ReadyS Seg)as(L & H);rewrite AddrS in L;lia.
Qed.
End Qz1953.

Module Qz1954.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd77.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzdfc Qzd75.
Import Parameters.
Import Qz144b Qz1455 Qz147d Qz7b2 Qz14a6 Qz14b2 Qz3c6 Qz306 Qz5d8 Qz257 Qz1ee Qz465 Qz30f Qz309 Qzc8c Qz30a Qzaf Qz15 Qz30c Qz45e Qz633 Qz7b1 Qzd04 Qzb1b Qz248 Qz9af Qz7b4 Qz1476 Qz14b3 Qza1.
Import Qz14b4 Qz13fb Qz13fc Qz146e Qz14af Qz1456 Qz123c Qzd81 Qz146d Qz13f8.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1457 Qz14b6 Qz7db Qz7d2.
Import Qz14b7 Qz14b9 Qzdff Qzd8d Qze0d Qz209 Qz819 Qz257.
Import Qz14ba Qz152d Qz152e Qz152f Qzd74 Qz463 Qz5ed Qz7f2.
Import Qz1530 Qz14bb Qz1523.
Import Qz14fe Qz14fd Qz14d4 Qz1445 Qz143e Qz14eb Qz1505 Qz1531 Qz1508 Qz1507 Qz152a.
Import Qz1506.
Import Qz1532 Qz193d Qz166b.
Import Qz1942 Qz166d Qzf0f Qz145a Qz13fc.


Import Qz1943 Qzd78 Qzcef Qz1953 Qzd77 Qz1459.

(* Storage twin of initialized_builder_index_row: right after bal_init, while the block group still
   protects the whole builder arena [builder, hp), the bal_idx_stor instance is apart from the block
   prefix, the would-be transaction record at hp, every group member and the key buffer. *)
Theorem initialized_storage_index_row {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
sourceBase<=w2n bs ->w2n bs+80<=w2n builder ->w2n buf+64<=w2n hp ->
initialized_builder_tables s builder buf builder_rows ->
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr (BuilderArena builder) hp)members ->
exists r,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\
table_bytes r=60 /\w2n builder<=w2n(table_address r) /\instance_ready s hp r /\apart_from(builder_protected_segments bs hp members)r /\
apart_from(fun b len=>b=buf /\len=64)r.
Proof.
intros Low Before Fit Tables Group.
destruct(initialized_builder_index_pair s builder buf hp ltac:(unfold sourceBase in *;lia) Fit Tables)
as(ac & st & cut & Na & Ns & Wa & Ws & Ra & Rs & Sa & Ss).
assert(Order:w2n cut<=w2n buf).
{ pose proof Rs as(_ & _ & _ & C).
destruct(table_contents_segments s hp _ _ _ _ C(proj1 Rs)(proj1(proj2(proj2 Rs)))(table_address st)88)as(_ & _ & _).
- left;split;reflexivity.
- destruct(Ss(table_address st)88 ltac:(left;split;reflexivity));lia. }
assert(Floor:forall b len,instance_segments st b len ->w2n builder<=w2n b /\w2n b+len<=w2n buf).
{ intros b len Seg;destruct(Ss b len Seg);destruct(Sa(table_address ac)88 ltac:(left;split;reflexivity));lia. }
assert(Slab:withdrawal_block_regions bs pl rows n log bo arr (BuilderArena builder)hp builder(w2n hp-w2n builder))
by(unfold withdrawal_block_regions;cbn[builder_end builder_base];tauto).
exists st;split;[exact Ns|split;[exact Ws|split;[destruct(Floor(table_address st)88 ltac:(left;split;reflexivity));lia|split;[exact Rs|split]]]].
- intros b len c k Own Seg;destruct(Floor c k Seg)as(L & H).
destruct Own as[(-> & ->)|[(-> & ->)|(peer & In & PeerSeg)]].
+ left;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
+ right;lia.
+ destruct(proj1 Group peer In)as(_ & Away).
pose proof(Away _ _ _ _ Slab PeerSeg);unfold segment_apart in *;lia.
- intros b len c k (-> & ->) Seg;right;specialize(Floor c k Seg);lia.
Qed.

(* Storage-index companion of indexed_block_tables (same block-level shape: the transaction
   record slot is the current heap). *)
Definition indexed_storage_block {F}(s:state 64 F)bs(arr:word 64):=
exists hp buf r,heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\table_bytes r=60 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(fun b len=>b=buf /\len=64)r /\
forall items,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->(forall q,List.In q items ->instance_ready s hp q) ->
apart_from(builder_protected_segments bs hp items)r.

Theorem prepared_indexed_storage {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n arr ->
prepared_block_tables s bs pl rows n bo arr ->indexed_storage_block s bs arr /\builder_indices_apart s.
Proof.
intros Low Before(hp & log & builder & buf & items & H & J & Buf & Tables & Start & Fit & Bl & Gr & ND & Bounds).
destruct(initialized_storage_index_row s bs pl rows n log bo arr builder hp buf items Low ltac:(lia) Fit Tables Gr)
as(r & Index & Width & Order & Ready & Apart & Scratch).
split;[|exact(init_indices_apart s builder buf Tables)].
exists hp,buf,r;split;[exact H|split;[exact Buf|split;[exact Index|split;[exact Width|split;[lia|split;[exact Ready|split;[exact Scratch|]]]]]]].
intros xs Bx Rx;rewrite <-(bound_instance_list_unique s hp hp bs _ items xs Bl Bx(fun q In=>proj1(proj1 Gr q In))Rx);exact Apart.
Qed.

(* Storage twin of active_builder_index. *)



(* separated_storage_index is active_storage_index plus the catalog conjunct for the live index. *)
End Qz1954.

Module Qz1955.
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
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qzd77.
Import Qzd78 Qzd79 Qzd14 Qz9ca Qza0c Qz84b.
Import alignment.
Import Qzd76.
Import Qzd7e Qzd7f.
Import Qzd74 Qzcef.
Import Qz819 Qz957 Qz1459 Qz145a Qz14ba Qz1457 Qz1448 Qze0d Qz13fc.
Import Qz14bb Qz1954 Qz1943.

Example fresh_keeps_storage_global:
forallb(Qz257.entry_ok (builder_index_name true) fresh_index_routines)(functions guestAst)=true /\
keeps_key (builder_index_name true) fresh_index_routines Qz9ab.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.

(* Storage twin of fresh_call_indexed_tables: the block-level storage-index separation at the
   fresh_tx call becomes active_storage_index for the new transaction. *)
End Qz1955.

Module Qz1956.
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
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qzd77.
Import Qzd78 Qzd79 Qzd14 Qz9ca Qza0c Qz84b.
Import alignment.
Import Qzd76.
Import Qzd7e Qzd7f.
Import Qzd74 Qzcef.
Import Qz819 Qz957 Qz1459 Qz145a Qz14ba Qz1457 Qz1448 Qze0d Qz13fc.
Import Qz14bb Qz14d4 Qz1508 Qz1532 Qz1507 Qz1531 Qz1509 Qz14ff Qz14eb Qz1505 Qz1445 Qz143e Qz14fb.
Import Qz14c0 Qzc42 Qza0c Qz193d Qz157a Qz150a Qz1954 Qz1955 Qz1943 Qz1942 Qz1953 Qz1564.

(* Storage-index twin of block_catalog_views' second component. *)
Definition block_storage_view {F}(s:state 64 F)hp segments records zones:=
forall r,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) ->
instance_ready s hp r ->catalog_separates_table segments records zones r.

(* withdrawal_scan_catalog with the storage index separated against the same catalog witnesses. *)
Definition withdrawal_scan_catalog_storage {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
(catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell) /\
separated_storage_index s bs pl rows n bo arr tx log builder buf segments records zones.



Theorem prepared_block_catalog_storage {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n arr ->
prepared_block_tables s bs pl rows n bo arr ->
exists hp directory last buf,
let parts:=directory_segments directory last hp in
block_storage_view s hp parts(fun _=>False)(fun _ _ _ _=>False) /\
catalog_directory s hp directory parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_address_floor directory (fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\
w2n arr+128<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
block_catalog_views s hp bs parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)bs 80 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)buf 64 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)(block_key_address bs)52 /\
forall cell,w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros Low Before KeyEnd (hp & log & directory & buf & items & H & Journal & Buf & Built & Place & Fit & Rows & Group & Unique & Bounds).
destruct(initialized_empty_account_directory s directory buf hp Built ltac:(lia))as(last & Name & Index & Gap & After & Empty).
set(parts:=directory_segments directory last hp).
assert(Located:88<=w2n directory /\w2n arr+128<=w2n hp)by(unfold sourceBase in Low;lia).
assert(Protected:forall b len,parts b len ->catalog_protected_region parts(fun _=>False)(fun _ _ _ _=>False)b len).
{ intros b len Seg;split;[exists b,len;split;[exact Seg|lia]|split;intros;contradiction]. }
exists hp,directory,last,buf;fold parts.
split.
{ destruct(initialized_builder_index_pair s directory buf hp ltac:(unfold sourceBase in *;lia) Fit Built)
as(ac & st & cut & Na & Ns & Wa & Ws & Ra & Rs & Sa & Ss).
assert(LastAc:last=table_address ac).
{ destruct index_names as(Nf & _);rewrite Nf,Index in Na;unfold ValWord in Na;congruence. }
assert(Cut:w2n last+88<=w2n cut)by(destruct(Sa(table_address ac)88 ltac:(left;split;reflexivity));rewrite LastAc;lia).
assert(StAddr:w2n cut<=w2n(table_address st))by(destruct(Ss(table_address st)88 ltac:(left;split;reflexivity));lia).
intros r Global Ready b len Segment;apply Protected.
assert(E0:table_address r=table_address st)by(rewrite Ns in Global;unfold ValWord in Global;congruence).
pose proof(instance_segment_after_header s hp r Ready b len Segment)as Earlier.
pose proof(table_contents_segments _ _ _ _ _ _ (proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready))) b len Segment)as(Front & Width & End).
rewrite E0 in Earlier;unfold parts,directory_segments;repeat split;try lia;right;lia. }
split.
- split;[exact H|split;[exact Name|split;[exact(proj1 Located)|split]]].
+ intros b len (L & S & E & _);auto.
+ split;[left;exact Empty|constructor;intros;contradiction].
- split;[split;[exact Place|split;intros;contradiction]|].
split;[exact(proj2 Located)|split;[exact Buf|split]].
+ split.
* intros old B R;destruct(bound_instance_list_unique s hp hp bs _ items old Rows B
(fun r In=>proj1(proj1 Group r In)) R).
intros r Member b len Segment;apply Protected.
pose proof(proj1 Group r Member)as(Ready & Apart).
pose proof(table_contents_segments _ _ _ _ _ _ (proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready))) b len Segment)as(Front & Width & End).
assert(S:withdrawal_block_regions bs pl rows n log bo arr directory hp directory(w2n hp-w2n directory)).
{ unfold withdrawal_block_regions;right;right;right;right;left;split;reflexivity. }
pose proof(Apart directory(w2n hp-w2n directory)b len S Segment)as A.
unfold parts,directory_segments,segment_apart in *;destruct A;repeat split;try lia.
* intros r Global Ready b len Segment;apply Protected.
assert(Addr:table_address r=last).
{ change(FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord(table_address r)))in Global.
rewrite Index in Global;injection Global;auto. }
pose proof(instance_segment_after_header s hp r Ready b len Segment)as Earlier.
pose proof(table_contents_segments _ _ _ _ _ _ (proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready))) b len Segment)as(Front & Width & End).
rewrite Addr in Earlier.
exact(conj Front(conj Width(conj End(or_intror Earlier)))).
+ split.
* apply Protected;unfold parts,directory_segments,sourceBase in *;repeat split;lia.
* split.
-- apply Protected;unfold parts,directory_segments;repeat split;lia.
-- split.
++ apply Protected;unfold parts,directory_segments;unfold sourceBase in Low;repeat split;lia.
++ intros cell Floor Earlier;split;[|split;intros;contradiction].
exists(n2w 88:word 64),(w2n bs+80-88);change(w2n(n2w 88:word 64))with 88.
change(w2n sponge_frontier)with 2701132496 in Floor.
unfold parts,directory_segments,sourceBase in *;change(w2n(n2w 88:word 64))with 88;repeat split;lia.
Qed.

(* Storage twin of fresh_call_catalog_indexed_tables: the first call. *)
Theorem fresh_call_catalog_indexed_storage {F}(start s t:state 64 F)lower bs pl rows n bo arr hp0 directory parts records zones keybuf cell floor:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start Qz9ab.fresh_tx_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock s ->
evaluate(Qz9ab.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->indexed_block_tables s bs pl rows n bo arr ->
catalog_directory s hp0 directory parts records zones ->
block_catalog_views s hp0 bs parts records zones ->
indexed_storage_block s bs arr ->block_storage_view s hp0 parts records zones ->
catalog_address_floor directory records zones floor ->floor<=w2n hp0 ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->
w2n cell+8<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
catalog_protected_region parts records zones bs 80 ->
catalog_protected_region parts records zones cell 8 ->
catalog_protected_region parts records zones keybuf 64 ->
catalog_protected_region parts records zones (block_key_address bs)52 ->
exists tx log,heap_ptr_at s tx /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\aligned 3 keybuf /\w2n arr+128<=w2n keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog_storage t bs pl rows n bo arr tx log keybuf cell directory floor.
Proof.
intros M Base At Prior Saved Cut Run B0 GlobalBs (hp & log & buf & old & r & H & J & Buf & Align & Arr & Fit & Bl & Gr & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch)
Dir LayoutFloor Storage SView HeapFloor FloorBound BufName Near SkEnd BRegion CellRegion BufRegion CodeRegion.
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as SameHeap;subst hp0;pose proof(proj1 Dir)as H.
rewrite Buf in BufName;injection BufName as <-.
destruct(fresh_call_block_frame start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & Bg & Dom & Byte & Cells).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(record_instances t hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)as(fresh & Slots & Layout).
pose proof(block_bindings_older s t bs hp old ltac:(unfold sourceBase in B0;lia) BsFit Dom Cells Bl)as B.
pose proof(extend_by_transaction s t hp stop _ old fresh Gr (fun b len O=>proj2(proj2(Bounds b len O))) ltac:(lia) ltac:(lia) Dom Byte Cells Layout)as Group.

destruct(fresh_catalog_directory start s t lower hp directory parts records zones M Base At Prior Saved Cut Run Dir)
as(last & _ & _ & _ & FinalDir).
pose proof(proj1 FinalDir)as Last;unfold heap_ptr_at in Last,Q;rewrite Q in Last;injection Last as <-.
set(more:=with_builder_region parts hp stop).
assert(Progress:directory_growth hp parts records zones more records zones).
{ split;[intros b len R;left;exact R|split;[auto|intros b len R;left;exact R]]. }
assert(After:forall b len,w2n hp<=w2n b ->w2n b+len<=w2n stop ->catalog_protected_region more records zones b len).
{ intros b len Min Max;pose proof Dir as(_ & _ & _ & Bound & _ & Cat).
split;[exists hp,(w2n stop-w2n hp);split;[right;auto|lia]|split].
- intros ad A;destruct(catalog_records _ _ _ _ _ Cat ad A)as(p & cap & P & L & R);specialize(Bound p cap P);left;lia.
- intros ad k p cap A R;pose proof(catalog_limit _ _ _ _ _ Cat ad k p cap A R);left;lia. }
assert(Active:active_block_transaction_tables t bs pl rows n bo arr hp log (BuilderKeyBuffer buf)).
{exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[now rewrite Bg|split;[exact T|split;[exact B|split;[exact Slots|]]]]]]]]].
split;[exact(transaction_addresses_distinct s t hp stop _ old fresh Gr ND ltac:(lia) Layout)|split;[exact Group|]].
intros b len [O|(-> & ->)];[specialize(Bounds b len O)|];lia. }
exists hp,log;split;[exact H|split;[exact J|split;[exact Align|split;[exact Arr|split;[exact Fit|split;[exact Active|]]]]]].
destruct Storage as(hs & bufs & st & Hs & Bufs & SIndex & SWidth & SOrder & SReady & SScratch & SApartAll).
unfold heap_ptr_at in Hs;rewrite H in Hs;injection Hs as <-.
rewrite Buf in Bufs;injection Bufs as <-.
pose proof(SApartAll old Bl(fun q In=>proj1(proj1 Gr q In)))as SApart.
exists stop,more,records,zones;split.
2:{ intros h xs ys Heap Bx Ty G;unfold heap_ptr_at in Heap;rewrite Q in Heap;injection Heap as <-.
assert(X:old=xs)by(refine(bound_instance_list_unique t stop stop bs _ old xs B Bx _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_introl In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_introl In))))]).
assert(Y:fresh=ys)by(refine(bound_instance_list_unique t stop stop hp _ fresh ys Slots Ty _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_intror In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_intror In))))]).
subst xs ys;exists st;split.
+ rewrite(run_keeps_key _ _ (proj1 fresh_keeps_storage_global) (_,s)(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_keeps_storage_global) _ _ Run);exact SIndex.
+ split;[exact SWidth|split;[exact SOrder|split]].
* destruct SReady as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes st) _ Content ltac:(lia) W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(Lb & _ & End).
unfold contained_word in Cell;apply Cells;lia.
* split.
2:{ exact(conj SScratch(catalog_table_after_growth s hp st parts records zones more records zones SReady (SView st SIndex SReady) Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(SApart b len c k (or_introl Pfx) Seg).
-- exact(SApart b len c k (or_intror(or_introl Tx)) Seg).
-- apply in_app_or in In as[O|N];[exact(SApart b len c k (or_intror(or_intror(ex_intro _ q(conj O Sq)))) Seg)|].
destruct(ordered_instance_range t stop fresh _ q Layout N)as(hq & Start & _ & Rq).
pose proof(instance_span t hq q b len Rq Sq);pose proof(instance_span s hp st c k SReady Seg);right;lia. }
split;[exact FinalDir|split].
- exists old,fresh;split;[exact B|split;[exact Slots|split;[exact Group|]]].
intros q In;apply in_app_or in In as[Earlier|New].
+ exact(catalog_table_after_growth s hp q parts records zones more records zones (proj1(proj1 Gr q Earlier))
(proj1 LayoutFloor old Bl (fun r In=>proj1(proj1 Gr r In)) q Earlier) Progress).
+ intros b len Seg.
destruct(ordered_instance_range t stop fresh _ q Layout New)as(hq & Start & _ & Rq).
pose proof(instance_segment_after_header t hq q Rq b len Seg)as Low.
pose proof(instance_span t stop q b len (proj1(proj1 Group q (in_or_app _ _ _ (or_intror New))))Seg)as(_ & End).
apply After;lia.
- split.
2:{ split;[exact HeapFloor|split;[lia|]].
split;[exact(catalog_protected_region_after_growth hp parts records zones more records zones bs 80 BRegion BsFit Progress)|].
split;[apply After;lia|].
split;[exact(catalog_protected_region_after_growth hp parts records zones more records zones cell 8 CellRegion ltac:(lia) Progress)|].
split;[exact(catalog_protected_region_after_growth hp parts records zones more records zones buf 64 BufRegion Fit Progress)|].
exact(catalog_protected_region_after_growth hp parts records zones more records zones (block_key_address bs)52 CodeRegion ltac:(lia) Progress). }
intros h xs ys Heap Bx Ty G;unfold heap_ptr_at in Heap;rewrite Q in Heap;injection Heap as <-.
assert(X:old=xs)by(refine(bound_instance_list_unique t stop stop bs _ old xs B Bx _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_introl In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_introl In))))]).
assert(Y:fresh=ys)by(refine(bound_instance_list_unique t stop stop hp _ fresh ys Slots Ty _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_intror In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_intror In))))]).
subst xs ys;exists r;split.
+ rewrite(run_keeps_key _ _ (proj1 fresh_keeps_index_global) (_,s)(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_keeps_index_global) _ _ Run);exact Index.
+ split;[exact Width|split;[exact Order|split]].
* destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes r) _ Content ltac:(lia) W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(Lb & _ & End).
unfold contained_word in Cell;apply Cells;lia.
* split.
2:{ exact(conj Scratch(catalog_table_after_growth s hp r parts records zones more records zones Ready (proj2 LayoutFloor r Index Ready) Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(Apart b len c k (or_introl Pfx) Seg).
-- exact(Apart b len c k (or_intror(or_introl Tx)) Seg).
-- apply in_app_or in In as[O|N];[exact(Apart b len c k (or_intror(or_intror(ex_intro _ q(conj O Sq)))) Seg)|].
destruct(ordered_instance_range t stop fresh _ q Layout N)as(hq & Start & _ & Rq).
pose proof(instance_span t hq q b len Rq Sq);pose proof(instance_span s hp r c k Ready Seg);right;lia.
Qed.
End Qz1956.

Module Qz1957.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz819.
Import Qza01.
Import Qz150d Qz157a Qz1564 Qz9ab Qzd7f Qzd77 Qz1e2 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qza14 Qzb1 Qz1a0 Qz2c1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14d4 Qz13fc Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzd71 Qzc9d Qzca8 Qz3ce Qz1d0 Qz1a0 Qz96 Qz45f Qz30c Qz7ca Qza0 Qz9d9 Qz9d Qz45e Qz1e Qz15 Qzf Qzd Qz1dd Qz2ef Qz7cd Qz9b Qzaf Qz957 Qz257 Qz84f Qzd39 Qz432 Qzd16 Qza07 Qzd0b.
Open Scope N_scope.

Import Qz150d Qz14d4.
Import Qz1509 Qzd71 Qz1459 Qz14ff Qz150a Qza12 Qz14bb Qzd14 Qz1955 Qz1943 Qzc42 Qz157b Qz193d Qz1944 Qz1948 Qz1956 Qz1954.

(* prior_withdrawal_catalog with the storage-index seed and its catalog view on the same witnesses
   (appended last, so the original projections are unchanged). *)
Definition prior_withdrawal_catalog_pair {F}(s:state 64 F)bo arr pl rows n bs cell:=
block_payload_words s pl rows n bs /\(exists idx,journal_output_state s bo arr idx) /\indexed_block_tables s bs pl rows n bo arr /\
exists hp directory parts records zones keybuf floor,
catalog_directory s hp directory parts records zones /\
block_catalog_views s hp bs parts records zones /\
catalog_address_floor directory records zones floor /\w2n arr+128<=floor<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\
w2n(block_key_address bs)+64<=w2n arr+128 /\
catalog_protected_region parts records zones bs 80 /\
catalog_protected_region parts records zones cell 8 /\
catalog_protected_region parts records zones keybuf 64 /\
catalog_protected_region parts records zones (block_key_address bs)52 /\
indexed_storage_block s bs arr /\block_storage_view s hp parts records zones /\builder_indices_apart s.

Lemma prior_withdrawal_catalog_pair_base {F}(s:state 64 F)bo arr pl rows n bs cell:
prior_withdrawal_catalog_pair s bo arr pl rows n bs cell ->prior_withdrawal_catalog s bo arr pl rows n bs cell.
Proof.
intros(A & B & C & hp & directory & parts & records & zones & keybuf & floor & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & _).
split;[exact A|split;[exact B|split;[exact C|]]].
exists hp,directory,parts,records,zones,keybuf,floor;tauto.
Qed.

Lemma scan_storage_pair {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
withdrawal_scan_catalog_storage s bs pl rows n bo arr tx log buf cell directory floor ->builder_indices_apart s ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segments & records & zones & (Dir & Snap & Ix & Floor & Bound & Regions) & St) Ap.
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj(conj Ix(conj St Ap))(conj Floor(conj Bound Regions))))).
Qed.

(* fresh_tx keeps both live builder indices (its writes are above the old heap), hence their apartness. *)
Lemma fresh_keeps_apart {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start Qz9ab.fresh_tx_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock s ->
evaluate(Qz9ab.fresh_tx_call,s)=(None,t) ->
indexed_block_tables s bs pl rows n bo arr ->indexed_storage_block s bs arr ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros M B At U P Cut Run (hp & log & buf & old & ai & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ga & _ & _ & Ra & _)
(hs & bufs & si & Hs & _ & Gs & _ & _ & Rs & _) Ap.
unfold heap_ptr_at in H,Hs;rewrite H in Hs;injection Hs as <-.
destruct(fresh_call_block_frame start s t lower M B At U P Cut Run)as(base & Hb & _ & (_ & Dom & Byte & Older)).
unfold heap_ptr_at in Hb;rewrite H in Hb;injection Hb as <-.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
assert(Kept:forall r,instance_ready s hp r ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r R b len a Seg Cell;pose proof(instance_span s hp r b len R Seg)as(L & E);pose proof R as(Lo & _).
apply Older;unfold contained_word in Cell;unfold sourceBase in Lo;lia. }
exact(apart_kept s t ai si hp hp hp hp Ap Ga Ra Gs Rs
(run_keeps_key _ _ (proj1 fresh_keeps_index_global)(_,s) Code(proj2 fresh_keeps_index_global) _ _ Run)(run_keeps_key _ _ (proj1 fresh_keeps_storage_global)(_,s) Code(proj2 fresh_keeps_storage_global) _ _ Run)
(live_kept s t hp ai Ra Dom Byte(Kept ai Ra))(live_kept s t hp si Rs Dom Byte(Kept si Rs))).
Qed.

Theorem returning_transaction_catalog_after_fresh_with_journal_pair {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock t ->
reached Qz15.entry_call start(transaction_with_catalog system)s ->
evaluate(transaction_with_catalog system,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog_pair s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists mid tx log keybuf directory floor,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reached(transaction_with_catalog system)s(transaction_after_fresh system)mid /\
evaluate(Qz9ab.fresh_tx_call,s)=(None,mid) /\
evaluate(transaction_after_fresh system,mid)=(Some(panSem.Return rv),t) /\
lower<=clock mid /\
prior_withdrawal_catalog mid bo arr pl rows n bs cell /\
w2n arr+128<=floor /\
w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog_pair mid bs pl rows n bo arr tx log keybuf cell directory floor /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
rewrite checked_transaction_fresh_prefix in At,Run|-*.
destruct(returning_sequence Qz9ab.fresh_tx_call (transaction_after_fresh system)s t rv eq_refl Run)as(mid & Fresh & Rest).
assert(Site:reached Qz15.entry_call start Qz9ab.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Clock:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);lia).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(fresh_call_prior_withdrawal_catalog start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh(prior_withdrawal_catalog_pair_base s bo arr pl rows n bs cell C))as Kept.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key & SIx & SView & Apart).
destruct(fresh_call_catalog_indexed_storage start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M B Site U P Before Fresh ltac:(lia) Bs Ix Dir Views SIx SView Address (proj2 Bound) Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Active).
exists mid,tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Fresh(conj Rest(conj Clock(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj(scan_storage_pair _ _ _ _ _ _ _ _ _ _ _ _ _ Active(fresh_keeps_apart start s mid lower bs pl rows n bo arr M B Site U P Before Fresh Ix SIx Apart))Buf)))))))))).
Qed.
End Qz1957.

Module Qz1958.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz9cc Qza14 Qza0 Qz822 Qza27 Qz11 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz157d Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f.

(* Pair (account + storage index) version of CatalogOptionalActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):state_frame t=state_frame s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame (Group & Catalog);split.
- change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame_pair s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame_pair.
(* P5 (A): the optional account lookup with the observe hook widened to the tx record. *)




End ActiveAccountLookup.
End Qz1958.

Module Qz1959.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157d Qz156d Qzafe Qzc41 Qz1487 Qz45f Qzb1 Qz157c Qz1564 Qz1559 Qz155b Qzdfe Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qz9cc Qza14 Qza0 Qz822 Qza27 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Import Qz1958.
Local Opaque evaluate guest_table guestAst.

Import Qz157e Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f Qz1950.

(* Pair (account + storage index) version of CatalogAccountActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
(* P5 (A): get_account with the observe hook widened to the tx record. *)


End ActiveAccountLookup.
End Qz1959.

Module Qz195a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157e Qz1150 Qz1537 Qz1509 Qz14eb Qzd02 Qz9af Qz9b0 Qz84f Qz257 Qzd04 Qz1493 Qzd6b Qz157f Qz342 Qz157d Qz156d Qzafe Qzc41 Qz1487 Qz45f Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qz9cc Qza14 Qza0 Qz822 Qza27 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Import Qz1959.
Local Opaque evaluate guest_table guestAst.


Import Qz1580 Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f Qz1950 Qz1951.

(* Pair (account + storage index) version of CatalogExternalCode. *)

Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).
(* P5 (A): ext_code_of with the observe hook widened to the tx record. *)




End ExternalCode.
End Qz195a.

Module Qz195b.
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
Import Qz157b Qz1580 Qz157d Qz150d Qz1564 Qzd7f Qzd77 Qz112f Qzd1a Qz9cb Qz9ab Qze76 Qzc41 Qz1581 Qz1582 Qz11 Qz45e Qz2be Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz2c1 Qz7ca Qzb Qza01 Qza0 Qz26 Qz45f Qz1493 Qze13 Qz9af Qz9cc.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz1584 Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f Qz1950 Qz1951 Qz1952 Qz1957.

(* Pair (account + storage index) version of SystemCatalogAfterExternalCode. *)

Import Qz195a Qz1485 Qz819 Qz9ab Qzd01 Qzd22 Qzd2e.
(* P5 (A): reusable tx-record keeps for the witness read and for ext_code_of under an active catalog. *)
Theorem witness_keeps_tx input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out after_block_read u ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->
forall a,contained_word tx 72 a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 In.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & BsG & _).
destruct(output_nibble_order input ctxt s0 k out _ u D Out WOut)as(bs' & nib0 & Bs' & Nib0 & Nfit).
rewrite BsG in Bs';injection Bs' as <-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(witness_word_kept u fin a0 res(path_code _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High ltac:(lia) Nib0 ltac:(lia) ltac:(lia) U P Witness WTime).
Qed.
End Qz195b.

Module Qz195c.
Import Qzd77.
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
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qze0e Qza01.
Import alignment.
Import Qze84 Qz1781 Qz194b Qz194c Qz9a8 Qz80b Qze0e Qz819.
(* P5 head seed: the ts+40 code-key mark keeps the journal-target headers. *)
Theorem mark_active_code_key_headers {F}(s t:state 64 F) bs pl rows n bo arr tx log builder:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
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
destruct(active_record_set_with_peer_headers en fin bs pl rows n bo arr tx log builder false row (table_address item) addr (n2w 1) rv Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia) Covered Body)as(Done & Peer & Words).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
split;[intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O C)|].
intros x(j & tab & Ij & Gj & Cx);change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry.
destruct(journal_row j Ij)as(r' & Ir & Or).
apply(Peer r' tab x Ir);[change(gas_cell(state_frame en)tx(record_offset r')=Word tab);rewrite Entry,Or;exact Gj| |exact Cx].
intro SameTab;subst tab.
exact(tx_slot_tables_apart s bs pl rows n bo arr tx log builder 40 j _ _ G ltac:(right;left;reflexivity) Ij(proj2 Slot)Gj eq_refl).
Qed.
End Qz195c.

Module Qz195d.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819 Qz818.
Import Qz197 Qz1e2 Qzd12 Qzafd Qz505 Qza1 Qz1dd Qz2ef Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze84 Qzd7f Qza01.
Import Qz14bb Qz1522 Qz1524 Qz1526 Qze85.
Import Qz1505 Qz14f9 Qz14d4 Qz14eb Qz143a Qz1445 Qzc41.
Import Qz1529 Qz152c Qz1508.
Import Qz1533 Qz1532 Qz1536.
Import Qz1506 Qzd79 Qzd78.
Import Qz1537 Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a.

(* Pair (account + storage index) version of CatalogIndexedGetCode. *)

Import Qz194c Qz194d Qz195c Qze0e Qz96.
(* P5 head seed: get_code keeps the journal-target headers. *)
Theorem catalog_indexed_get_code_headers {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=block_key_address bs in mapped s ->catalog_directory s hp tab segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_index_pair s bs pl rows n bo arr tx log builder keybuf segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top tab more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_index_pair t bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\
(forall a,contained_word tx 72 a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
pose proof Dir as(P & _);pose proof G as(h & old & fresh & H & Al & High & BsFit & TxFit & Rest);unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
refine(catalog_get_code s t hp tab segments records zones buf rv
(fun x stop more=>catalog_table_snapshot x stop bs pl rows n bo arr tx log builder more records zones /\
active_block_transaction_tables x bs pl rows n bo arr tx log builder /\
separated_index_pair x bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s x bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a) /\
(forall a,contained_word tx 72 a ->memory x a=memory s a) /\
(forall a,journal_header s tx a ->memory x a=memory s a))
M Dir Sk ltac:(pose proof(w2n_lt tx);lia) Covered Away (conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(conj(fun _ _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))) _ _ Run).
- intros x y stop more Grow Data Dom Byte (Snap & Gr & Ix & Retained & Earlier & TxKept & HdKept).
assert(Keep:unchanged_around_bytes x y(w2n buf)52)
by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(catalog_snapshot_frame_with_write x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia) Dom Byte Keep)
as(Tables & Retains).
split;[exact Tables|].
split.
+ exact(active_storage_key_frame x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+ split.
* exact(separated_storage_key_index_frame_pair x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
* split.
-- intros r Present;exact(Retains r (Retained r Present)).
-- split;[intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E)|].
split;[intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(TxKept a In)|].
intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(HdKept a In).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(active_storage_key_frame s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(separated_storage_key_index_frame_pair s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(catalog_snapshot_frame_with_write s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)
as(TablesU & Retained).
destruct(catalog_code_mark u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+ exact(proj1(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+ split.
* exact(catalog_index_code_mark_pair u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu (proj1 Progress) Fit Key Mark).
* split.
-- intros r Present;exact(Retains r (Retained r Present)).
-- split.
++ intros a L E.
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx
(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
++ split.
** intros a In.
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
rewrite(Words tx 72 a(or_intror(conj eq_refl eq_refl))In).
apply W;right;destruct In;lia.
** intros a(j & tb & Ij & Gj & Ca).
destruct(journal_header_layout s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1 & _ & Lo1 & Hi1 & Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep.
destruct(mark_active_code_key_headers u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & _ & Hd).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(Gju:gas_cell u tx j=Word tb).
{ unfold gas_cell in *;rewrite W;[exact Gj|right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
rewrite(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
apply W;unfold buf in *;destruct Ca,Sep;[right|left];lia.
Qed.
End Qz195d.

Module Qz195e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz9cc Qza14 Qza0 Qz822 Qza27 Qz11 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.

Import Qz194c Qz1958.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz157d Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f.

(* Pair (account + storage index) version of CatalogOptionalActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):state_frame t=state_frame s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame (Group & Catalog);split.
- change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame_pair s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame_pair.
(* P5 head seed: the optional account lookup with the observe hook widened by the journal-target headers. *)
Theorem active_catalog_optional_account_observe_txh {F}(s t:state 64 F) addr rv (observe:state 64 F->Prop):
(forall x y,txh_or_older bs tx x y ->observe x ->observe y) ->
mapped s ->active_catalog_pair s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog_pair last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog_pair x ->observe x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->active_catalog_pair y /\observe y).
{ intros x y block Map (Tables & Catalog) SeenX Addr Mark.
destruct(catalog_address_read_mark_txh x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm (AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
destruct(returning_sequence(catalog_read_mark true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me (AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ Returned))as Before.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit (AtFrame u' before Before Ut)(Frames u' before Before SeenU') End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem output_active_catalog_optional_observe_txh input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out opt s ->
active_catalog_pair s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall x y,txh_or_older bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(active_catalog_optional_account_observe_txh s t addr rv observe Preserve
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Seen Lo Hi A);[|exact Run].
intros en last v Here (Group & Catalog) SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here (conj Group Catalog) Ct' End SeenEn)].
split.
- exact(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0 & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions).
assert(Geo:forall b len,directory_read_piece en h0 directory parts records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top & Grow & Final & Snapshot & _).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(catalog_index_witness_return_pair input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End Qz195e.

Module Qz195f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157d Qz156d Qzafe Qzc41 Qz1487 Qz45f Qzb1 Qz157c Qz1564 Qz1559 Qz155b Qzdfe Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qz9cc Qza14 Qza0 Qz822 Qza27 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Import Qz1958.
Import Qz194c Qz194d Qz195e Qz1959 Qz1a0.
Local Opaque evaluate guest_table guestAst.

Import Qz157e Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f Qz1950.

(* Pair (account + storage index) version of CatalogAccountActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
(* P5 head seed: get_account with the observe hook widened by the journal-target headers. *)
Theorem output_active_catalog_account_observe_txh input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
active_catalog_pair s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall x y,txh_or_older bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_get_account) s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site,Witness.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(output_active_catalog_optional_observe_txh bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere (AtFrame s en eq_refl W) CatalogFloor Front Lo Hi eq_refl U P
Preserve (Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At)) Get TimeZ)as(Z & SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(declaration_base _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(returning_empty_account_catalog_pair start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root
(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia) Call)as(top & Fr & _).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros a[(Low & Early)|[(Lo2 & Hi2)|(j & tb & Ij & Gj & Ca)]];[exact(Keep a ltac:(lia))|exact(Keep a ltac:(lia))|].
destruct(journal_header_layout b bs pl rows count bo arr tx log builder j tb(proj1 B)Ij Gj)as(hp' & Hp' & _ & Hi' & _).
unfold Qz1a0.heap_ptr_at in Ptr,Hp';rewrite Ptr in Hp';injection Hp' as <-.
apply Keep;destruct Ca;lia.
Qed.
End ActiveAccountLookup.
End Qz195f.

Module Qz1960.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157e Qz1150 Qz1537 Qz1509 Qz14eb Qzd02 Qz9af Qz9b0 Qz84f Qz257 Qzd04 Qz1493 Qzd6b Qz157f Qz342 Qz157d Qz156d Qzafe Qzc41 Qz1487 Qz45f Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qz9cc Qza14 Qza0 Qz822 Qza27 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Import Qz1959.
Import Qz194c Qz195d Qz195f Qz195a.
Local Opaque evaluate guest_table guestAst.


Import Qz1580 Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f Qz1950 Qz1951.

(* Pair (account + storage index) version of CatalogExternalCode. *)

Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).
(* P5 head seed: ext_code_of with the observe hook widened by the journal-target headers. *)
Theorem output_active_catalog_get_code_txh input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out code_body s ->
active_catalog_pair s ->evaluate(code_body,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t /\
txh_or_older bs tx s t.
Proof.
intros D start Out Site (Group & Catalog) Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
pose proof Regions as(_ & _ & _ & _ & Code).
destruct(catalog_indexed_get_code_headers s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia) ltac:(lia) KeyEarly (proj1 Code)(proj2 Code)Run)
as(top & more & Grow & Growth & Final & New & Group' & Index' & _ & _ & TxK & HdK).
split.
2:{ intros a[(Low & Early)|[In|H]];[|exact(TxK a In)|exact(HdK a H)];exact(active_code_operand s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia) ltac:(lia) Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,catalog_protected_region parts records zones b n ->catalog_protected_region more records zones b n).
{ intros b n ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.
Theorem output_active_catalog_ext_code_observe_txh input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog_pair s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall x y,txh_or_older bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_ext_code_of) s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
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
destruct(output_active_catalog_account_observe_txh bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out (reached_trans _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C) Bound Front Lo Near eq_refl U P Preserve (Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At)) Get TimeMid)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
destruct(output_active_catalog_get_code_txh input ctxt s0 k out code_entry post v D Out
(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid) CodeRun)as(Done & Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ExternalCode.
End Qz1960.

Module Qz1961.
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
Import Qz157b Qz1580 Qz157d Qz150d Qz1564 Qzd7f Qzd77 Qz112f Qzd1a Qz9cb Qz9ab Qze76 Qzc41 Qz1581 Qz1582 Qz11 Qz45e Qz2be Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz2c1 Qz7ca Qzb Qza01 Qza0 Qz26 Qz45f Qz1493 Qze13 Qz9af Qz9cc.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz1584 Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f Qz1950 Qz1951 Qz1952 Qz1957.

(* Pair (account + storage index) version of SystemCatalogAfterExternalCode. *)

Import Qz195a Qz1485 Qz819 Qz9ab Qzd01 Qzd22 Qzd2e.
Import Qz195b Qz1960 Qz194c Qz194d Qz96 Qz1a0 Qzd78 Qzd79 Qz12c.
(* P5 head seed: the witness read and ext_code_of keep the journal-target headers. *)
Lemma header_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder a:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->journal_header s tx a ->
exists hp,heap_ptr_at s hp /\w2n bs+80<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros G(j & tb & Ij & Gj & Ca).
destruct(journal_header_layout s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp & H & Lo & Hi & Ap).
assert(Pre:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity).
pose proof(Ap _ _ Pre)as Sep;unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep.
exists hp;destruct Ca;split;[exact H|lia].
Qed.
Theorem witness_keeps_headers input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out after_block_read u ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->
forall a,journal_header u tx a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 Ha.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(header_above_block u bs pl rows n bo arr tx log builder a0 Tables Ha)as(hp & Hp & Lo & Hi).
pose proof Tables as(hp' & os & fs & Hp' & _ & High & _ & _ & BsG & _).
unfold heap_ptr_at in Hp,Hp';rewrite Hp in Hp';injection Hp' as <-.
destruct(output_nibble_order input ctxt s0 k out _ u D Out WOut)as(bs' & nib0 & Bs' & Nib0 & Nfit).
rewrite BsG in Bs';injection Bs' as <-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
apply(witness_word_kept u fin a0 res(path_code _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High Hi Nib0 ltac:(lia) ltac:(lia) U P Witness WTime).
Qed.
Lemma header_slot_kept {F}(x s:state 64 F)tx a:
w2n tx+72<dimword 64 ->(forall b,contained_word tx 72 b ->memory x b=memory s b) ->journal_header s tx a ->journal_header x tx a.
Proof.
intros Fit K(j & tb & Ij & Gj & Ca);exists j,tb;split;[exact Ij|split;[|exact Ca]].
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
unfold gas_cell in *;rewrite K;[exact Gj|unfold contained_word;rewrite frame_slot_offset by lia;lia].
Qed.
Theorem ext_code_keeps_txh input ctxt s0 k out s t addr lower rv bs pl rows count bo arr tx log buf cell directory floor:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out ext_body s ->
active_block_transaction_tables s bs pl rows count bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(ext_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(active_block_transaction_tables t bs pl rows count bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog_pair t bs pl rows count bo arr tx log buf cell directory floor) /\
forall a,contained_word tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros CellFit BufFit KeyEarly ArrEnd D start Out Site Tables Catalog Floor Front Lo Hi Addr U P Run Time.
pose proof Tables as(hs & os & fs & Hs & _ & HighS & _ & TxS & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hs);lia).
refine(output_active_catalog_ext_code_observe_txh bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd
input ctxt s0 k out s t addr lower rv(fun x=>forall a,contained_word tx 72 a \/journal_header s tx a ->memory x a=memory s a)D Out Site(conj Tables Catalog)
Floor Front Lo Hi Addr U P _(fun _ _=>eq_refl)_ Run Time).
- intros x y Keep Seen a[In|Ha].
+ exact(eq_trans(Keep a(or_intror(or_introl In)))(Seen a(or_introl In))).
+ exact(eq_trans(Keep a(or_intror(or_intror(header_slot_kept x s tx a Fit(fun b B=>Seen b(or_introl B))Ha))))(Seen a(or_intror Ha))).
- intros en last v Here(TablesEn & _)WTime Witness Seen a[In|Ha].
+ rewrite <-(Seen a(or_introl In));exact(witness_keeps_tx input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(reached_trans _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a In).
+ rewrite <-(Seen a(or_intror Ha));exact(witness_keeps_headers input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(reached_trans _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a(header_slot_kept en s tx a Fit(fun b B=>Seen b(or_introl B))Ha)).
Qed.
End Qz1961.

Module Qz1962.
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
Import Qz157b Qz1580 Qz157d Qz150d Qz1564 Qzd7f Qzd77 Qz112f Qzd1a Qz9cb Qz9ab Qze76 Qzc41 Qz1581 Qz1582 Qz11 Qz45e Qz2be Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz2c1 Qz7ca Qzb Qza01 Qza0 Qz26 Qz45f Qz1493 Qze13 Qz9af Qz9cc.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz1584 Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a Qz194f Qz1950 Qz1951 Qz1952 Qz1957.

(* Pair (account + storage index) version of SystemCatalogAfterExternalCode. *)

Import Qz195a Qz1485 Qz9ab Qzd01 Qzd22 Qzd2e.
Import Qz1961 Qz194c Qz819 Qza0.
(* P5 head seed: composable keeps of the tx record plus the journal-target headers named at the start. *)
Definition txh_keep {F}(x y:state 64 F)(tx:word 64):=
forall a,contained_word tx 72 a \/ journal_header x tx a ->memory y a=memory x a.
Lemma txh_trans {F}(x y z:state 64 F)tx:
w2n tx+72<dimword 64 ->txh_keep x y tx ->txh_keep y z tx ->txh_keep x z tx.
Proof.
intros Fit K1 K2 a H;rewrite K2;[apply K1;exact H|].
destruct H as[In|Ha];[left;exact In|right;exact(header_slot_kept y x tx a Fit(fun b B=>K1 b(or_introl B))Ha)].
Qed.
Lemma txh_frame {F}(x y:state 64 F)tx:state_frame y=state_frame x ->txh_keep x y tx.
Proof. intros E a _;change(memory(state_frame y)a=memory x a);now rewrite E. Qed.
Lemma txh_mem {F}(x y:state 64 F)tx:memory y=memory x ->txh_keep x y tx.
Proof. intros E a _;now rewrite E. Qed.
Lemma txh_refl {F}(x:state 64 F)tx:txh_keep x x tx.
Proof. intros a _;reflexivity. Qed.
End Qz1962.

Module Qz1963.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.

Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1706 Qz1700.
Import Qzf Qz1e Qz1029 Qz1d0 Qz30f Qzb Qzd81 Qzdec Qzdee Qzdeb Qzd6c Qz9b Qzb0 Qz422 Qzd5 Qz11 Qzfe Qz1b8 Qz1d6 Qz505 Qza1 Qz1707 Qzdf4 Qz169b Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz1701 Qz96 Qz95.
Import alignment.

Import Qz1210 Qz428 Qz429 Qz424 Qz3c6 Qz422 Qz45e.
Import Qz170b Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc7 Qzc4 Qz1e4 Qzd5 Qz505.
Import Qz1706 Qz1705 Qz84d Qz170a.
Import Qz170f Qz171b Qz1716 Qz170c Qz170e Qzf1f Qz769 Qzd80 Qz136 Qz956 Qz248 Qz348 Qz1709 Qz1708 Qzf Qz170d Qze02 Qz89e Qz848 Qzd77 Qze13 Qz84f Qzd6c.
Open Scope N_scope.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz2ef Qz1636 Qz162b.
Import Qz1707 Qza0.
Import Qza12 Qzd80 Qzd7d Qzd79 Qzd78.
Import Qzf20 Qzf0f Qze32.
Import Qz172b.
Import Qz15ea Qz822 Qz846 Qzd81.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730.
Import Qz1732.
Import Qzc45 Qz1bd Qze6a Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qze35.


Import Qz1738 Qz1736 Qzd7b.
Import Qz1739.
Import Qz173a Qz1733 Qz1634.
Import Qz1629 Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172c Qz172d Qz172a.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz169b Qz1708 Qz1729 Qz281.
Import Qz1793 Qz1792 Qz1748 Qz174a Qz1741 Qz162c Qz1607 Qz162f Qz1608 Qz162e Qz819 Qzdec Qz96 Qzdfe Qz1210 Qzdff.
Import Qz1794 Qz1796 Qz17d6 Qz17d7 Qz17d9 Qzc46.
Local Opaque guest_table guestAst evaluate.
(* rollback_live with its witnesses explicit: the same rn, prior, L and runtime layout can be shared with further facts. *)
Definition rollback_live_w {F}(s:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm:=
FLOOKUP(globals s)journal_key=Some(ValWord rn) /\w2n rn<=journal_capacity /\
full_journal_directory s tx floor log kbuf address prior(w2n rn) /\
journal_targets s log(w2n rn)(known_journal_table s tx address prior) /\
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\owner_hist s tx log /\
inner_extended s bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p).




(* The witness regions: fixed records and the segments of the witness's runtime group. *)
Definition witness_regions(bs tx log fence first:word 64)(G:list table_instance)(b:word 64)(len:N):=
(b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/(b=log /\len=journal_bytes) \/exists q,List.In q G /\instance_segments q b len.
(* rollback_live together with the witness storage cache, separated from the regions of the SAME witness. *)




(* rt_group_keep with the rebuilt layout explicit. *)
Theorem rt_group_keep_w {F}(en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners stop:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
runtime_lookup_layout en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->table_address q<>table_address m) ->
heap_ptr_at fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,((b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q(inners++items) /\instance_segments q b len) ->contained_word b len x ->memory fin x=memory en x) ->
runtime_lookup_layout fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm /\
inner_extended fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Pst Alt Span Gbs Gts Dfin Bfin Keep.
pose proof Layen as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & Bl & Tl & Wl & _ & ND & Bnd).
assert(Gall:reusable_instance_group fin stop owns(inners++items)).
{ apply(runtime_group_data_frame en fin hp stop owns(inners++items)Gen(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I Seg)))))Cell). }
assert(Rec:forall x,contained_word bs 80 x \/contained_word tx 72 x \/contained_word msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold contained_word in *;lia. }
pose proof Layen as(H & _ & _ & BsTx & TxF & FM2 & MF2 & FH & _).
assert(Bo:List.Forall2(represents_block_row fin bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(represents_block_row fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wo:List.Forall2(represents_block_row fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
assert(Layf:runtime_lookup_layout fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(layout_rebuild2 en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts Bo To Wo).
- apply(group_sub fin stop owns(inners++items));[|exact Gall].
intros x I;apply in_or_app;right;exact I.
- exact ND. }
split;[exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo2 & To2 & Wo2 & Gr2 & _).
pose proof(heap_fold fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready fin stop x).
{ intros x I;exact(proj1(proj1 Gall x(in_or_app _ _ _(or_intror I)))). }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique fin bs _ stop stop o2 _ Bo2 Bo);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique fin tx _ stop stop f2 _ To2 To);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique fin msg _ stop stop w2 _ Wo2 Wo);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split;[exact Gall|exact Ne].
Qed.
Section AFootW.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd77.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s hp r ->
instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,registered_storage_table rws ptr <->registered_storage_table prior ptr) ->
table_address outer=address ->transaction_storage_directory s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->
instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Lemma jcell_afootW(i:word 64) off:w2n i<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->off+8<=32 ->
gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off.
Proof.
intros I Fit O;destruct(journal_slot_range log i I Fit)as(Ps & Es);unfold gas_cell;apply Keep;right;right;right.
unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma txcell_afootW off:w2n tx+72<dimword 64 ->off+8<=72 ->gas_cell t tx off=gas_cell s tx off.
Proof. intros Fit O;unfold gas_cell;apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia. Qed.
Lemma rjk_afootW c r:retained_journal_keys s log c hp r ->c<=journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
retained_journal_keys t log c stop r.
Proof.
intros K Cap Fit i I C0;rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia))in C0.
destruct(K i I C0)as(key & K8 & st & A1 & A2 & B1 & B2 & Sep).
exists key;split;[rewrite(jcell_afootW i 8 ltac:(lia)Fit ltac:(lia));exact K8|].
exists st;refine(conj A1(conj A2(conj B1(conj _ Sep))));lia.
Qed.
(* rollback_live survives any step that keeps its footprint, the journal and table globals, and only grows the heap. *)
Theorem rollback_live_assemble_w rn o2 f2 w2:
FLOOKUP(globals s)journal_key=Some(ValWord rn) ->w2n rn<=journal_capacity ->
full_journal_directory s tx floor log kbuf address prior(w2n rn) ->
journal_targets s log(w2n rn)(known_journal_table s tx address prior) ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p) ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop o2 f2 w2 ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rollback_live_w t bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L stop o2 f2 w2.
Proof.
intros N Cap D T R O Cv Ry Ey Kj Kl Kc Gbs Gts Before After.
pose proof R as(hq & old & fresh & warm & Hq & _ & _ & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxFit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Ny:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
assert(Oy:owner_hist t tx log).
{ apply(owner_hist_keep_c s t tx log hp rn stop rn H N(N.le_refl _)O Pt(proj1 Span)Ny Dom Byt).
- intros off r0 Io Gc T0 b len x Seg Cell;exact(KeepO off r0 b len x Io Gc T0 Seg Cell).
- intros o0 Oo;exact(txcell_afootW o0 TxFit Oo).
- intros i o0 I Oo;apply jcell_afootW;[lia|exact Fit|destruct Oo as[-> | ->];lia]. }
refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(heap_fold s hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro & _ & Rws & _).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+ apply(transaction_storage_directory_frame s t tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
* intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Gts|exact Kl|exact Kc].
* intros b n0 a Rg Cw;destruct Rg as[(-> & ->)|[Seg|(r & Ir & Seg)]].
-- apply Keep;right;left;exact Cw.
-- exact(KeepD outer rws outer b n0 a Reg Id Dir(or_introl eq_refl)Seg Cw).
-- exact(KeepD outer rws r b n0 a Reg Id Dir(or_intror Ir)Seg Cw).
+ intros i I C0 C16.
rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia))in C0;rewrite(jcell_afootW i 16 ltac:(lia)Fit ltac:(lia))in C16.
destruct(Ptr i I C0 C16)as(ptr & P24 & Rp);exists ptr;split;[|exact Rp].
rewrite(jcell_afootW i 24 ltac:(lia)Fit ltac:(lia));exact P24.
+ exact(rjk_afootW _ outer Keys Cap Fit).
+ intros r Ir;destruct(Inner r Ir)as(Lo & Rk);split;[exact Lo|exact(rjk_afootW _ r Rk Cap Fit)].
- intros i I;destruct(T i I)as(tab & key & o & W0 & W8 & W24 & Kn).
exists tab,key,o;rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia)),(jcell_afootW i 8 ltac:(lia)Fit ltac:(lia)),(jcell_afootW i 24 ltac:(lia)Fit ltac:(lia)).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
rewrite(txcell_afootW off TxFit ltac:(lia));exact Gc.
Qed.
End AFootW.
End Qz1963.

Module Qz1964.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz1963 Qz1747 Qz172c Qz1657 Qz1210 Qzd81 Qzd71 Qzd78 Qzd79 Qzd7d Qzd80 Qza12 Qz281 Qzd6c Qz1639 Qzed2 Qz19f Qz12c Qzc4.
Import ListNotations.
Open Scope N_scope.

Theorem rollback_empty_directory_entry {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first hp old fresh warm:
runtime_lookup_layout s bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->
full_journal_directory s tx floor log kbuf address [] 0 ->
(forall off,List.In off[16;48;64] ->exists tab,gas_cell s tx off=Word tab /\root_known_empty s tab) ->
rollback_live_w s bs pl rows count bo arr tx floor log kbuf address builder msg fence first (n2w 0) [] [] hp old fresh warm.
Proof.
intros Lay Count Directory Empty.
assert(Own:message_table_regions bs pl rows count bo arr tx log builder fence first log journal_bytes).
{ unfold message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity. }
assert(History:=owner_hist_init s bs pl rows count bo arr tx log builder msg fence first (ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))) Own Count Empty).
unfold rollback_live_w;change(w2n(n2w 0:word 64))with 0.
refine(conj Count(conj (N.le_0_l _)(conj Directory(conj (journal_targets_empty _ _ _)(conj Lay(conj History _)))))).
split.
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _);exact Group.
- intros p(q & Bad & _);contradiction.
Qed.
End Qz1964.

Module Qz1965.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz1963 Qz1747 Qz172c Qz1657 Qz1210 Qzd81 Qzd71 Qzd78 Qzd79 Qzd7d Qzd80 Qza12 Qz281 Qzd6c Qz1639 Qzed2 Qz19f Qz12c Qzc4.
Import ListNotations.
Open Scope N_scope.

Import string.
Import mlstring.
Import Parameters.
Import Qz1964 Qz1626 Qz848 Qzd7b Qz89e Qz84d Qz1bd Qza0c Qz3c6 Qze32 Qzc45 Qz162f Qz15fd Qz162b Qz1629 Qz9b.

Theorem rollback_empty_message_entry {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first:
active_message_tables s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n floor<=w2n first ->w2n log+journal_bytes<=w2n address ->
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
gas_cell s tx 32=Word address ->leaf_table_slot s address 24(n2w 0) ->
(forall off,List.In off[16;48;64] ->exists tab,gas_cell s tx off=Word tab /\root_known_empty s tab) ->
exists hp old fresh warm,rollback_live_w s bs pl rows count bo arr tx floor log kbuf address builder msg fence first (n2w 0) [] [] hp old fresh warm.
Proof.
intros Active Base Floor Address Count Journal Cap Addr Zero Owners.
destruct Active as(hp & old & fresh & warm & Ptr & Al & Lim & Bs & Tx & Fence & Msg & Bound & BsName & Ts & Bl & Tr & Wa & Group & ND & Bounds).
destruct(row_binding_member s tx _ _ (Build_record_table 32 20 24 8) Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & Slot & Width & Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(leaf_table_slot s tx 32(table_address outer))in Slot.
assert(address=table_address outer)by(rewrite (proj2 Slot)in Addr;now injection Addr);subst address.
destruct(empty_storage_registry s hp outer (proj1(proj1 Group outer I)) Zero)as(Row & Empty & Terminal).
assert(Dir:transaction_storage_directory s tx hp log kbuf outer []).
{ refine(conj Ts(conj Slot(conj _ (conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r []|intros r q []]. }
exists hp,old,fresh,warm;refine(rollback_empty_directory_entry s bs pl rows count bo arr tx floor log kbuf (table_address outer) builder msg fence first hp old fresh warm _ Count _ Owners).
- exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj(seed_runtime_group s hp _ _ Group)(conj ND Bounds))))))))))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _ (conj eq_refl(conj Dir(conj _ (conj _ _))))));[lia|intros i Lt;lia|apply retained_keys_empty|intros r []].
Qed.
End Qz1965.

Module Qz1966.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1564 Qz1576 Qzdf8 Qz9a8 Qzd7f Qzd97 Qz89e Qz84d Qz848 Qzd78 Qzd77 Qza01 Qzc45 Qza0 Qzc7 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qz12c Qza12 Qzd7b Qzd79 Qz1bd Qzb Qz80b Qz819.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz157c Qz193d Qz1944 Qz1945 Qz1946 Qz1947 Qz1948 Qz1949 Qz194a.

(* Pair (account + storage index) version of CatalogReadMark. *)

Import Qz194c Qz194d Qza0c Qza12 Qz1a0 Qz81e Qzd8c Qzd80 Qz136 Qz96 Qz16f6 Qz9b Qzc45 Qz89e.
Import Parameters.
(* P5 head seed: journal-target headers against the message tables and the child frame. *)
Import Qz194e Qz1962 Qz194c Qz1961 Qz194d Qz1777 Qz1965 Qz1963 Qz174a Qz19f Qz1bd Qzd6c Qzed2 Qz96 Qz819 Qzd80.
Definition launch_journal_fields {F}(x:state 64 F)(log:word 64):=
FLOOKUP(globals x)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals x)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
(* P5 head seed: the empty-journal facts needed by rollback_empty_message_entry, carried as one predicate. *)
Definition launch_rollback_seed {F}(x:state 64 F)(tx log address:word 64):=
launch_journal_fields x log /\w2n tx+72<=w2n address /\w2n log+journal_bytes<=w2n tx /\w2n address+88<=scratchStart /\
gas_cell x tx 32=Word address /\leaf_table_slot x address 24(n2w 0) /\
forall off,List.In off[16;48;64] ->exists tab,gas_cell x tx off=Word tab /\root_known_empty x tab /\w2n tab+88<=scratchStart.
Lemma seed_from_after {F}(m after x:state 64 F) bs pl rows n bo arr tx log builder msg fence first owns address:
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
message_tables_owning after bs tx msg fence first owns ->active_block_transaction_tables after bs pl rows n bo arr tx log builder ->
empty_rollback_fields after tx log address ->txh_keep m after tx ->txh_keep m x tx ->
memaddrs x=memaddrs after ->launch_journal_fields x log ->
launch_rollback_seed x tx log address.
Proof.
intros Cover Own G(AF & LF & _ & _ & _ & Slot & (Dm & Leaf) & Roots) Ka Kx Dom LJ.
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt address);lia).
assert(K:forall a,contained_word tx 72 a \/journal_header after tx a ->memory x a=memory after a).
{ intros a H.
assert(H':contained_word tx 72 a \/journal_header m tx a)
by(destruct H as[In|Ha];[left;exact In|right;exact(header_slot_kept m after tx a Fit(fun b B=>eq_sym(Ka b(or_introl B)))Ha)]).
rewrite(Kx a H'),(Ka a H');reflexivity. }
assert(Hdr:forall j tab off,List.In j[16;32;48;64;24;56] ->gas_cell after tx j=Word tab ->off+8<=88 ->
w2n tab+88<=scratchStart /\gas_cell x tab off=gas_cell after tab off).
{ intros j tab off Ij Gj Off.
destruct(journal_header_layout after bs pl rows n bo arr tx log builder j tab G Ij Gj)as(hp & _ & Lo & Hi & _).
assert(Lim:w2n tab+88<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(C:forall o,o+8<=88 ->contained_word tab 88(tab+n2w o)%w)by(intros o O;unfold contained_word;rewrite frame_slot_offset by lia;lia).
split.
- destruct(header_msg_layout after bs pl rows n bo arr tx log builder msg fence first owns(tab+n2w 80)%w Cover Own
(ex_intro _ j(ex_intro _ tab(conj Ij(conj Gj(C 80 ltac:(lia)))))))as(S & _).
rewrite frame_slot_offset in S by lia;lia.
- unfold gas_cell;apply K;right;exists j,tab;exact(conj Ij(conj Gj(C off Off))). }
assert(TxC:forall off,off<=64 ->gas_cell x tx off=gas_cell after tx off).
{ intros off O;unfold gas_cell;apply K;left;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
destruct(Hdr 32 address 24 ltac:(cbn;tauto) Slot ltac:(lia))as(AS & A24).
refine(conj LJ(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|rewrite A24;exact Leaf].
- intros off Io;destruct(Roots off ltac:(cbn in Io|-*;tauto))as(p & Gp & Rp).
assert(Ij:List.In off[16;32;48;64;24;56])by(cbn in Io|-*;tauto).
destruct(Hdr off p 56 Ij Gp ltac:(lia))as(PS & P56).
exists p;split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold root_known_empty in *;rewrite P56;exact Rp|exact PS]].
Qed.
Lemma seed_low {F}(x y:state 64 F) tx log address:
launch_rollback_seed x tx log address ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
memaddrs y=memaddrs x ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
launch_rollback_seed y tx log address.
Proof.
intros((Z & J & C) & AF & LF & AS & Slot & (Dm & Leaf) & Roots) Ks Dom Low.
assert(Lim:w2n address+88<dimword 64)by(change scratchStart with 2952790016 in AS;change(dimword 64)with 18446744073709551616;lia).
assert(TxC:forall off,off<=64 ->gas_cell y tx off=gas_cell x tx off).
{ intros off O;unfold gas_cell;apply Low;rewrite frame_slot_offset by lia;change scratchStart with 2952790016 in AS|-*;lia. }
refine(conj _(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- unfold launch_journal_fields;rewrite(Ks journal_key),(Ks(strlit "journal")),(Ks(strlit "journal_cap"))by(cbn;tauto);exact(conj Z(conj J C)).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|unfold gas_cell in *;rewrite Low;[exact Leaf|rewrite frame_slot_offset by lia;lia]].
- intros off Io;destruct(Roots off Io)as(p & Gp & Rp & PS);exists p.
assert(PL:w2n p+88<dimword 64)by(change scratchStart with 2952790016 in PS;change(dimword 64)with 18446744073709551616;lia).
split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold root_known_empty,gas_cell in *;rewrite Low;[exact Rp|rewrite frame_slot_offset by lia;lia]|exact PS]].
Qed.
End Qz1966.

Module Qz1967.
Import Qz483.
Import Qzfa Qz165 Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1928 Qz18bb Qz1929 Qz200 Qz206 Qz136 Qz1e Qzf0e Qz13fd Qz1910 Qz1911 Qz1412 Qz1414 Qz1914 Qz9b Qz1a0 Qzdfe Qz1e3 Qz30f Qzd80 Qz12c Qza0.
Import Qz192d Qz1931 Qz15 Qz1d0 Qz2ef Qzf20 Qz18c0 Qzd81 Qz13fc.
Open Scope N_scope.
Import Qz1932 Qz13fe Qzeeb Qze14 Qzeec Qz96 Qz487 Qza1.
Import RegisteredStackPhrase Qz6f Qzeb Qzf0d Qz2e8 Qzf3a Qz4c7 Qz200 Qz202 Qz49f.
Import Qz257.
Import Ast.
Import Qzf Qzd.
Import Qz361.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz174a Qz173e Qz17cd Qzd6c Qz281 Qze14 Qzeed Qzd77 Qze74.
Import Qz1936 Qzef2 Qz258 Qz489 Qz202 Qz275 Qz12c Qzb Qz1dd.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:
forallb(fun k=>forallb(preserves_key k 7)effect_helpers)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma opcode_rollback_keys {F}(s t:state 64 F)op fuel r:
mapped s ->has_word s(strlit "op")op ->opcode_effect_check stack_effect fuel op=true ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Arg Check Run Flow key In.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)key=FLOOKUP(globals s)key).
refine(checked_opcode_effects dispatcher s P _ stack_effect _ M fuel op s t r Check Arg (reached_root _ _) eq_refl Run Flow).
- intros x y Eq _ _ H;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Checked Here x p ls rt o z At P0 (vs & _ & L & _) Call End;pose proof(path_code _ _ (proj1 M) _ _ At)as C;rewrite C in L.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Keys.
pose proof((proj1(forallb_forall _ _))Keys f (effect_member f Checked))as K.
exact(eq_trans(preserves_key_sound key 7 f K vs p ls rt L (set_locals ls(dec_clock x)) z o C Call) P0).
Qed.
End Qz1967.

Module Qz1968.
Import Qz483.
Import Qzfa Qz165 Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1928 Qz18bb Qz1929 Qz200 Qz206 Qz136 Qz1e Qzf0e Qz13fd Qz1910 Qz1911 Qz1412 Qz1414 Qz1914 Qz9b Qz1a0 Qzdfe Qz1e3 Qz30f Qzd80 Qz12c Qza0.
Import Qz192d Qz1931 Qz15 Qz1d0 Qz2ef Qzf20 Qz18c0 Qzd81 Qz13fc.
Open Scope N_scope.
Import Qz1932 Qz13fe Qzeeb Qze14 Qzeec Qz96 Qz487 Qza1.
Import RegisteredStackPhrase Qz6f Qzeb Qzf0d Qz2e8 Qzf3a Qz4c7 Qz200 Qz202 Qz49f.
Import Qz257.
Import Ast.
Import Qzf Qzd.
Import Qz361.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz174a Qz173e Qz17cd Qzd6c Qz281 Qze14 Qzeed Qzd77 Qze74.
Import Qz1936 Qzef2 Qz258 Qz489 Qz202 Qz275 Qz12c Qzb Qz1dd.
Import Qz1967 Qz140e Qz6eb ProtectedGlobal.
Example push_rollback_keys_checked:
forallb(fun k=>preserves_key k 8(strlit "op_push"))rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1968.

Module Qz1969.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.

Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1706 Qz1700.
Import Qzf Qz1e Qz1029 Qz1d0 Qz30f Qzb Qzd81 Qzdec Qzdee Qzdeb Qzd6c Qz9b Qzb0 Qz422 Qzd5 Qz11 Qzfe Qz1b8 Qz1d6 Qz505 Qza1 Qz1707 Qzdf4 Qz169b Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz1701 Qz96 Qz95.
Import alignment.

Import Qz1210 Qz428 Qz429 Qz424 Qz3c6 Qz422 Qz45e.
Import Qz170b Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc7 Qzc4 Qz1e4 Qzd5 Qz505.
Import Qz1706 Qz1705 Qz84d Qz170a.
Import Qz170f Qz171b Qz1716 Qz170c Qz170e Qzf1f Qz769 Qzd80 Qz136 Qz956 Qz248 Qz348 Qz1709 Qz1708 Qzf Qz170d Qze02 Qz89e Qz848 Qzd77 Qze13 Qz84f Qzd6c.
Open Scope N_scope.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qz96 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz1607 Qz2ef Qz1636 Qz162b.
Import Qz1707 Qza0.
Import Qza12 Qzd80 Qzd7d Qzd79 Qzd78 Qzdff.
Import Qzf20 Qzf0f Qze32.
Import Qz172b.
Import Qz15ea Qz822 Qz846 Qzd81.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b Qz819.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qz1bd Qze6a Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736 Qzd7b.
Import Qz1739.
Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz1629 Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172c Qz172d Qz172a Qz1210.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1708 Qz1729 Qz281.
Import Qz174a Qz17d1 Qz17cf Qz47c Qz489 Qz483 Qz487.
Local Opaque guest_table guestAst evaluate.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd77.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.


(* The child arm keeps rollback_live, given the finish_child callee and placement premises in its activations. *)


End ChildArm.
End Qz1969.

Module Qz196a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import Qz1d0 Qz1dd Qza0 Qzd Qzf Qz137 Qzc7 Qz1e2 Qz3ba Qz86a Qz2c1 Qz171 Qzb Qz1e Qz9d Qz9c Qz96 Qz1e3 Qzd9f Qzd9e Qzde3 Qz9f6 Qz9f5 Qz9f4.
Open Scope N_scope.
Import Parameters.
Import Qz8a Qzbf Qz2c4 Qz207 Qz206 Qz203 Qz2df Qz70 Qz202 Qz200 Qz482 Qz480 Qzf58 Qz47f.
Local Opaque guest_table guestAst evaluate.
Section RollbackDriver.
Context {F:Type}(J:state 64 F->Prop).
Hypothesis Jf:forall x y:state 64 F,state_frame y=state_frame x ->J x ->J y.
(* A frame-invariant J holds along every run_frames prefix, given its finish-select and dispatch steps. *)


(* At each finish selection of a prefix iteration (the state where frame_epilogue is launched), J holds. *)


End RollbackDriver.

Lemma driver_shape:driver=Dec(strlit "go")One(Const(n2w 1))(Seq frame_loop(Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Lemma enters_of {F}(u:state 64 F) w:eval u frame_guard=Some(ValWord w) ->w<>n2w 0 ->clock u<>0 ->enters_loop frame_guard u=true.
Proof.
intros G N C;unfold enters_loop;rewrite G;cbn.
apply andb_true_iff;split;apply negb_true_iff;[destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]|apply N.eqb_neq;exact C].
Qed.
(* Every site reached in run_frames is the driver head, the loop at a prefix state, or inside a prefix iteration. *)
Theorem driver_site_split {F}(s:state 64 F) p a:reached driver s p a ->
(p=driver /\a=s) \/(p=Seq frame_loop(Return(Const(n2w 0))) /\a=initial_frames s) \/p=Return(Const(n2w 0)) \/
(p=frame_loop /\driver_prefix s a) \/
exists x,driver_prefix s x /\enters_loop frame_guard x=true /\reached frame_iteration(dec_clock x)p a.
Proof.
induction 1 as[|p0 a0 q u R IH C].
- left;split;reflexivity.
- destruct IH as[(-> & ->)|[(-> & ->)|[->|[(-> & Px)|(x & Px & On & Rx)]]]].
+ rewrite driver_shape in C;inversion C;subst.
match goal with H:eval _(Const _)=Some _ |-_=>cbn in H;injection H as <- end.
right;left;split;reflexivity.
+ inversion C;subst.
* right;right;right;left;split;[reflexivity|constructor].
* right;right;left;reflexivity.
+ inversion C.
+ change(child_run(While frame_guard frame_iteration)a0 q u)in C;inversion C;subst.
* right;right;right;right;exists a0;split;[exact Px|split;[eapply enters_of;eassumption|apply reached_root]].
* right;right;right;left;split;[reflexivity|].
match goal with O:_=None \/_=Some panSem.Continue |-_=>destruct O as[E0|E0];subst end;
[|exfalso;match goal with H:evaluate(_,_)=(Some panSem.Continue,_) |-_=>exact(frame_iteration_flow _ _ _ H) end].
eapply prefix_next;[exact Px|eapply enters_of;eassumption|eassumption].
+ right;right;right;right;exists x;split;[exact Px|split;[exact On|eapply reached_child;eassumption]].
Qed.
End Qz196a.

Module Qz196b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import Qz1d0 Qz1dd Qza0 Qzd Qzf Qz137 Qzc7 Qz1e2 Qz3ba Qz86a Qz2c1 Qz171 Qzb Qz1e Qz9d Qz9c Qz96 Qz1e3 Qzd9f Qzd9e Qzde3 Qz9f6 Qz9f5 Qz9f4.
Open Scope N_scope.
Import Parameters.
Import Qz22 Qz206 Qz47b Qz47c Qz47e Qz47d Qz474 Qz280 Qz196a.
Local Opaque guest_table guestAst evaluate.
(* A finish selection with done=1 runs frame_epilogue from mid, then either the root arm (which clears go) or the child arm. *)
Theorem finish_branches {F}(mid fin:state 64 F):has_word mid(strlit "done")(n2w 1) ->evaluate(frame_finish_select,mid)=(None,fin) ->
exists ep,reached frame_finish_select mid epilogue_call mid /\evaluate(epilogue_call,mid)=(None,ep) /\
(has_word fin(strlit "go")(n2w 0) \/
(eval ep kind_test=Some(ValWord(n2w 0)) /\reached frame_finish_select mid child_arm ep /\evaluate(child_arm,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(seq_done _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Branch).
assert(Phase:reached frame_finish_select mid finish_when_done mid).
{ change(reached(If finish_condition finish_when_done panLang.Skip)mid finish_when_done mid).
eapply reached_child;[apply reached_root|exact(branch_run finish_condition finish_when_done panLang.Skip mid (n2w 1) On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached frame_finish_select mid(Seq epilogue_call choose_child)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached frame_finish_select mid choose_child ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold choose_child in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep kind_test)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(root_finish_clears_go ep fin Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run kind_test root_finish child_arm ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End Qz196b.

Module Qz196c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.

Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1706 Qz1700.
Import Qzf Qz1e Qz1029 Qz1d0 Qz30f Qzb Qzd81 Qzdec Qzdee Qzdeb Qzd6c Qz9b Qzb0 Qz422 Qzd5 Qz11 Qzfe Qz1b8 Qz1d6 Qz505 Qza1 Qz1707 Qzdf4 Qz169b Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz1701 Qz96 Qz95.
Import alignment.

Import Qz1210 Qz428 Qz429 Qz424 Qz3c6 Qz422 Qz45e.
Import Qz170b Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc7 Qzc4 Qz1e4 Qzd5 Qz505.
Import Qz1706 Qz1705 Qz84d Qz170a.
Import Qz170f Qz171b Qz1716 Qz170c Qz170e Qzf1f Qz769 Qzd80 Qz136 Qz956 Qz248 Qz348 Qz1709 Qz1708 Qzf Qz170d Qze02 Qz89e Qz848 Qzd77 Qze13 Qz84f Qzd6c.
Open Scope N_scope.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qz96 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz1607 Qz2ef Qz1636 Qz162b.
Import Qz1707 Qza0.
Import Qza12 Qzd80 Qzd7d Qzd79 Qzd78 Qzdff.
Import Qzf20 Qzf0f Qze32.
Import Qz172b.
Import Qz15ea Qz822 Qz846 Qzd81.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b Qz819.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qz1bd Qze6a Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736 Qzd7b.
Import Qz1739.
Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz1629 Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172c Qz172d Qz172a Qz1210.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1708 Qz1729 Qz281.
Import Qz174a Qz17cd Qz1969 Qz196b Qz196a Qz1749 Qz206 Qz202 Qz200 Qz2c4 Qzf58 Qz207 Qz70 Qz47c Qz47d.
Local Opaque guest_table guestAst evaluate.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd77.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* The finish-selection step: the root arm stops the loop, the child arm keeps rollback_live. *)


(* Driver-level result: with rollback_live at the run_frames entry, the dispatch steps preserving it, and the child
   premises, rollback_live holds at every finish selection, so every frame_epilogue restore meets the caller obligation. *)


End DriverRollback.
End Qz196c.

Module Qz196d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef2 Qz178c.
Import Qz136 Qz121f Qz47c.
Definition exception_packet_frame {F}(s:state 64 F):=exists ev rec,empty_word s /\active_child s ev /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev.
End Qz196d.

Module Qz196e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz18ce Qz1773 Qz18cb Qzf20 Qz13fc Qz1a0 Qz96 Qz15a1 Qz159f Qzf51 Qzf52 Qzf50 Qzf53 Qze16 Qz3ba Qzd9f Qz7ca Qz136 Qz258 ProtectedGlobal Qz257 Qz7f7 Qzb Qz2c1 Qz15 Qz1e Qz2ef Qzf Qzd Qz1dd Qz1d0 Qza1 Qza0 Qz1e3.
Open Scope N_scope.
Local Opaque evaluate.

Definition registered_handler_keys:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Example registered_handler_keys_checked:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_handler_registered_scan {F}(start h t:state 64 F) lower child msg rv bs pl rows n bo arr tx log buf cell dir floor packet bytes fence first owns:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start(lower+1) ->
saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
owns fence (w2n first-w2n fence) ->
registered_scan_tables h bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
index_message_separation h msg ->
(registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\index_message_separation t msg) /\
forall a,w2n a+8<=w2n msg ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Region Heat Ix.
destruct(matched_handler_footprint start h t lower child msg rv registered_handler_keys registered_handler_keys_checked
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof(proj1 Heat)as(hp & old & fresh & warm & Ptr & Al & High & _ & _ & _ & MsgEnd & End & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- refine(registered_scan_handler_field h t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp
(path_mapped _ _ _ _ M At) Heat Ix Region Ptr Top Al (conj(N.le_refl _)High) (fun k I=>Keys k (or_intror I)) Dom Byte _).
intros a Older;apply Words;change(w2n hp<=scratchStart)in High;lia.
- intros a Older;apply Words;[change(w2n hp<=scratchStart)in High;lia|].
intros E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz196e.

Module Qz196f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qz178c.
Import Qzeec Qz178e.
Import Qz196e Qzeef Qzeee Qz4d4.
Definition scratch_frame {F}(s t:state 64 F) :=
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t) k=FLOOKUP(globals s) k) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).



Example push_registered_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(function_body guestFn_stack_push))registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.





Theorem push_scratch_frame {F}(s t:state 64 F)ev base sp cap fp top r:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
w2n sp<=w2n cap ->0<w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<dimword 64 ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->

evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->scratch_frame s t.
Proof.
intros M Fr Ev Base Sp Cap Size Limit Low Fit High Bottom Floor Ordered Width Run Flow.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ split.
* intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6) _ ((proj1(forallb_forall _ _))push_registered_keys k In) s t _ (proj1 M) Run).
* intros a Before;apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev Base Sp Cap Room (proj2 Limit) ltac:(lia) Width Run a).
-- left;lia.
-- exact(scratch_frame_slot_disjoint ev 16 a Fr ltac:(lia) ltac:(lia)).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* pose proof(returning_grown_push_heap s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run)as Keep.
split;[|exact Keep].
intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6) _ ((proj1(forallb_forall _ _))push_registered_keys k In) s t _ (proj1 M) Run).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq).
split;intros;[now rewrite(f_equal snd Eq:globals t=globals s)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End Qz196f.

Module Qz1970.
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
Import Qz2e9 Qzd9f Qz1d0 Qz1dd Qzf Qzd Qz196f Qz196e Qz136 Qz96 Qz2da Qz1e ProtectedGlobal Qz257 Qz959 Qz95a Qz12dc Qz505 Qza1 Qz12f2 Qz7f8 Qz7f7 Qz1257 Qz13c1 Qzef6 Qz16c9 Qz957 Qz37d Qz1029 Qz30f Qz1e3 Qz489 Qz255 Qz1252 Qz483 Qz12c Qz337.
Open Scope N_scope.
Definition finish_frame_helpers:=List.map strlit["pc_add";"credit_state_gas_refund";"frame_halt";"refill_frame_state_gas";"incorporate_child_on_error"].
Definition frame_write(p:prog 64):bool:=match p with
|panLang.Store e _=>match ev_offset e with Some _=>true|None=>false end
|_=>false end.
Local Example helpers_checked:forallb(fun f=>
evm_quiet_fn f && leaves_active f && ev_stores_fit(params f)(ep_bodyof f) &&
checked_frame_control frame_write (arithmetic_reader 5)(ep_bodyof f) &&
forallb(fun k=>globals_check k(routine_keeps_global k 3)(ep_bodyof f))registered_handler_keys)finish_frame_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem finish_helper_frame {F}(x z:state 64 F) f args body ls rt r ev:
member_name finish_frame_helpers f=true ->mapped x ->active_child x ev ->frame_record ev ->
Qz1d0.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->scratch_frame (set_locals ls(dec_clock x)) z.
Proof.
intros Pick M Ev Record Enter Run Flow.
apply existsb_exists in Pick as(g & In & Same);apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)helpers_checked f In)as Static.
repeat rewrite andb_true_iff in Static.
destruct Static as((((Quiet & Active) & Fits) & Checked) & Keys).
pose proof(ep_entry_body x f args body ls rt (proj1 M) Enter)as Name;rewrite <-Name in Fits,Checked,Keys.
destruct(quiet_call_finishes_as_return x z f args body ls rt r (proj1 M) Quiet Enter Run Flow)as(rv & ->).
set(en:=set_locals ls(dec_clock x))in *.
split.
- intros k InK;exact(globals_check_sound k _ (routine_keeps_global_sound k 3)body (proj1(forallb_forall _ _)Keys k InK)en z _ (proj1 M) Run).
- intros a Low;set(P:=fun u:state 64 F=>memory u a=memory en a).
refine(checked_lexical_frame_control body en P (proj1 M) frame_write (arithmetic_reader 5) _ _ body Checked en z _ (lr0 _ _) Run Logic.I eq_refl).
+ intros q u name actual p locals sh At Here Read (vs & Args & Look & Tick) t v Body Word.
pose proof(lreach_code body en q u (proj1 M) At)as Cu;rewrite Cu in Look.
pose proof(arithmetic_reader_sound 5 name Read vs p locals sh Look (set_locals locals(dec_clock u))t _ Cu Body)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Word).
+ intros q Good u t o At E End Word;destruct q;cbn[frame_write]in Good;try discriminate Good.
destruct(ev_offset e)as[k|]eqn:Off in Good;[|discriminate Good].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & mem & Dst & Val & Write & ->)];[exact Word|].
refine(eq_trans _ Word);refine(misses_words_sound _ _ _ _ _ _ _ Write).
pose proof(proj1 active_writer_table)as Closed.
pose proof(allowed_callee _ _ Closed _ _ _ _ _ _ (proj1 M) Enter Active)as Keep.
pose proof(proj2(reached_keeps_key _ _ Closed body en _ _ (proj1 M) Keep (lreach_reached _ _ _ _ At)))as G.
rewrite(ev_offset_eval u e k ev dst Off (eq_trans G Ev) Dst).
apply(frame_words_miss ev a (w2n k)(flatten val) Record).
* rewrite <-LENGTH_length;exact(lexical_ev_store_fits body en u(params f)e e0 k val Fits (Qz13c1.entry_sok x f args body ls rt (proj1 M) Enter) At Off Val).
* left;destruct Record;lia.
Qed.

Definition finish_release f:=bool_decide(f=strlit "scratch_release") ||bool_decide(f=strlit "frame_mem_release").
Theorem finish_release_frame {F}(x z:state 64 F) f args body ls rt r:
finish_release f=true ->mapped x ->Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->scratch_frame (set_locals ls(dec_clock x)) z.
Proof.
intros R M Enter Run Flow.
assert(Release:exists key,release_entry f key /\~List.In key registered_handler_keys /\evm_quiet_fn f=true).
{ apply orb_true_iff in R as[R|R];apply bool_decide_spec in R;subst f.
- exists(strlit "scratch_ptr");split;[exact scratch_release_decl|split;[cbn;intuition discriminate|reflexivity]].
- exists(strlit "frame_mem_ptr");split;[exact frame_release_decl|split;[cbn;intuition discriminate|reflexivity]]. }
destruct Release as(key & Decl & Away & Quiet).
destruct(quiet_call_finishes_as_return x z f args body ls rt r (proj1 M) Quiet Enter Run Flow)as(rv & ->).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl Look)as(mark & -> & Arg & ->).
destruct(release_body_effect key (set_locals ls(dec_clock x))z mark rv Arg Run)as(G & W).
split;[|intros;now rewrite W]. intros k Member;rewrite G,FLOOKUP_UPDATE.
destruct(decide(key=k))as[->|];[contradiction|reflexivity].
Qed.
End Qz1970.

Module Qz1971.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz136 Qz9c.
Local Opaque guestAst guest_table evaluate.
Import Qz964 Qzda3 Qzb05 ProtectedGlobal Qz257 Qzee1 Qzee4 Qzb Qz2ef Qz9b Qz1a0 Qzdfd Qzd80 Qzc4 Qz1e.
Import Parameters.

Import Qzee5 Qz178c Qzdfe Qz1474.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef2 Qz178c.
Import Qz196f Qz196e Qz1574 Qz1929 Qz18bb Qzf20.
Lemma exception_scratch_frame {F}(s t:state 64 F) child rec err ret:
mapped s ->empty_word s ->active_child s child ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return ret),t) ->scratch_frame s t.
Proof.
intros M Empty Ev Cur Fr Floor Gap Q Run.
destruct(exception_frame_keys s t child rec err ret startup_catalog_keys handler_catalog_keys M Empty Ev Cur Fr Gap Q Run)as(Keys & Keep).
split;[intros k In;apply Keys;cbn in *;tauto|].
intros a Bound;apply Keep;destruct Fr as(Bottom & Top & _);change(w2n child+280<=2965299200)in Top;split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.



Lemma scratch_registered_step {F}(p:prog 64)(s t:state 64 F)r
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes (owns:word 64->N->Prop) (watch:word 64->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->scratch_frame s t ->evaluate(p,s)=(r,t) ->
registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before (Keys & Words) Run Reg.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
- refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros a W;destruct(Fits _ _ Owned)as(_ & _ & Hi);pose proof(Before a W);apply Words;lia.
Qed.
End Qz1971.

Module Qz1972.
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
Import Qz2e9 Qzd9f Qz1d0 Qz1dd Qzf Qzd Qz196f Qz196e Qz136 Qz96 Qz2da Qz1e ProtectedGlobal Qz257 Qz959 Qz95a Qz12dc Qz505 Qza1 Qz12f2 Qz7f8 Qz7f7 Qz1257 Qz13c1 Qzef6 Qz16c9 Qz957 Qz37d Qz1029 Qz30f Qz1e3 Qz489 Qz255 Qz1252 Qz483 Qz12c Qz337.
Open Scope N_scope.
Import Qz2d0 Qz1970 Qzeec Qz361 Qz1971 Qz196d Qz1026 Qz256 Qz1dd.
Inductive finish_action:=finish_free |finish_local |finish_stack |finish_copy |finish_exception |finish_other.
Definition classify_finish f:=
if finish_release f then finish_free else if member_name finish_frame_helpers f then finish_local
else if bool_decide(f=strlit "stack_push") then finish_stack else if bool_decide(f=strlit "memcpy") then finish_copy
else if bool_decide(f=strlit "frame_exception") then finish_exception else finish_other.
Definition finish_copy_layout {F}(x:state 64 F) args:=forall d src n,
extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64 /\scratchStart<=w2n d.
Definition finish_exception_layout {F}(x:state 64 F):=exists ev rec,active_child x ev /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev.
Lemma finish_exception_packet {F}(x:state 64 F):empty_word x ->finish_exception_layout x ->exception_packet_frame x.
Proof. intros E(ev & rec & Fields);exists ev,rec;exact(conj E Fields). Qed.
Definition finish_layout {F}(x:state 64 F) f args:=match classify_finish f with
|finish_free=>True
|finish_local=>exists ev,active_child x ev /\frame_record ev
|finish_stack=>exists ev,active_child x ev /\frame_record ev /\writable_stack x ev
|finish_copy=>finish_copy_layout x args
|finish_exception=>finish_exception_layout x
|finish_other=>False end.
Local Example copy_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(function_body guestFn_memcpy))registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem laid_out_finish_frame {F}(x z:state 64 F) f args body ls rt r:
mapped x ->empty_word x ->Qz1d0.entry_call x f args body ls rt ->finish_layout x f args ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->scratch_frame (set_locals ls(dec_clock x)) z.
Proof.
intros M Empty Enter;unfold finish_layout,classify_finish;destruct(finish_release f)eqn:Rel.
{ intros _;exact(finish_release_frame x z f args body ls rt r Rel M Enter). }
destruct(member_name finish_frame_helpers f)eqn:Helper.
{ intros(ev & Ev & Fr);exact(finish_helper_frame x z f args body ls rt r ev Helper M Ev Fr Enter). }
destruct(bool_decide(f=strlit "stack_push"))eqn:Push.
{ apply bool_decide_spec in Push;subst f;intros(ev & Ev & Fr & base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hi & Lo & Floor & Order).
destruct(stack_push_entry_width x args body ls rt (proj1 M) Enter)as(-> & Width).
exact(push_scratch_frame (set_locals ls(dec_clock x)) z ev base sp cap fp top r M Fr Ev B S C Size Limit Low Fit Hi Lo Floor Order Width). }
destruct(bool_decide(f=strlit "memcpy"))eqn:Copy.
{ apply bool_decide_spec in Copy;subst f;intros L Run Good.
pose proof Enter as(vs & Args & Look & Tick);rewrite(proj1 M) in Look.
assert(Same:body=function_body guestFn_memcpy).
{ unfold lookup_code in Look;rewrite memcpy_table in Look;destruct(_ && _)%bool in Look;[now injection Look|discriminate Look]. }
subst body;split.
- intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6)_ (proj1(forallb_forall _ _)copy_keys k In) (set_locals ls(dec_clock x)) z r (proj1 M) Run).
- intros a Low;assert(Avoid:memcpy_avoids x args a).
{ intros d src n Actual;destruct(L d src n Actual)as(N & Bound & D);exact(conj N(conj Bound(or_introl(N.le_trans _ _ _ Low D)))). }
exact(run_memory_cell _ (set_locals ls(dec_clock x)) a (proj1 M)(memcpy_summary x args _ ls rt a (proj1 M) Enter Avoid)
(function_body guestFn_memcpy,set_locals ls(dec_clock x)) (reached_root _ _)(Qz256.checked_callee _ _ _ _ _ _ (proj1 M) Enter)r z Run). }
destruct(bool_decide(f=strlit "frame_exception"))eqn:Ex;[|contradiction].
apply bool_decide_spec in Ex;subst f;intros(ev & rec & Ev & Cur & Fr & Low & Gap) Run Flow.
assert(Quiet:evm_quiet_fn(strlit "frame_exception")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return x z _ args body ls rt r (proj1 M) Quiet Enter Run Flow)as(rv & ->).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
assert(D:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D Look)as(err & _ & Arg & ->).
exact(exception_scratch_frame (set_locals ls(dec_clock x)) z ev rec err rv M Empty Ev Cur Fr Low Gap Arg Run).
Qed.
End Qz1972.

Module Qz1973.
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
Import Qz2e9 Qzd9f Qz1d0 Qz1dd Qzf Qzd Qz196f Qz196e Qz136 Qz96 Qz2da Qz1e ProtectedGlobal Qz257 Qz959 Qz95a Qz12dc Qz505 Qza1 Qz12f2 Qz7f8 Qz7f7 Qz1257 Qz13c1 Qzef6 Qz16c9 Qz957 Qz37d Qz1029 Qz30f Qz1e3 Qz489 Qz255 Qz1252 Qz483 Qz12c Qz337.
Open Scope N_scope.
Import Qz2d0 Qz1970 Qzeec Qz361 Qz1971 Qz196d Qz256 Qz1dd.

Import Qzb Qz3fa Qz71e Qz1026 Qz1972 Qz483.
Local Opaque evaluate guest_table guestAst.
Definition finish_copy_above {F}(x:state 64 F) args:=forall d src n,
extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->scratchStart<=w2n d.

Lemma finish_copy_extent {F}(x z:state 64 F) args body ls rt r:
mapped x ->Qz1d0.entry_call x(strlit "memcpy")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
finish_copy_above x args ->finish_copy_layout x args.
Proof.
intros M En Run Good Above d src n Read.
destruct(quiet_call_finishes_as_return x z (strlit "memcpy") args body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Run Good)as(v & ->).
destruct En as(vs & Args & Look & _).
pose proof(Above d src n Read)as High;rewrite Read in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),memcpy_table in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(D:has_word en(strlit "dst")d)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word en(strlit "n")n)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(memcpy_unsigned_limit en z d n v M D Nn Run)as Len.
assert(Fit:copy_frontier d<dimword 64)by(unfold copy_frontier;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]).
pose proof(completed_memcpy_length en z d n v M D Nn Fit Run)as Range.
change(w2n n<=33806089704+31)in Len;split;[change(dimword 64)with 18446744073709551616;lia|split;lia].
Qed.

Lemma classified_copy_name f:classify_finish f=finish_copy ->f=strlit "memcpy".
Proof.
unfold classify_finish;destruct(finish_release f);[discriminate|];destruct(member_name finish_frame_helpers f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|];destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
- intros;now apply bool_decide_spec in Eq.
- destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
End Qz1973.

Module Qz1974.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz785 Qz489 Qz5cd Qz343 Qz1d0 Qz1dd Qz30f Qz487 Qza1 Qzf Qz1029 Qzbf Qz483 Qz488.


Open Scope N_scope.
Import Qz1248 Qz1e Qz2ef Qz1e3 Qze0d.
Local Opaque evaluate guest_table.


Section Lexical.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall x y,memory_globals y=memory_globals x ->P x ->P y.
Variables (leaf:prog 64->bool)(callee:funname->bool).
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P p.
Hypothesis calls:forall p f args,callee f=true ->calls_here p f args ->preserves_lexical_invocation root start P p f args.
Theorem lexical_phrase_check p:invariant_check leaf callee p=true ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P p.
Proof.
induction p;cbn[invariant_check];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit;[intro;exact(leaves q Hit)|] end;try discriminate.
- intros Safe st r t At Own Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[v|]eqn:Ev in Run;[|injection Run as <- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[o u]eqn:Body in Run;injection Run as <- <-.
apply(same u);[reflexivity|].
exact(IHp Safe en o u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))(same st en eq_refl Own)Body Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 s))as Left.
destruct(evaluate(p1,s))as[[x|]u]eqn:L in Run.
+ injection Run as <- <-;exact(IHp1 A s _ u Left Own L Flow).
+ exact(IHp2 B u r t(lrs _ _ _ _ _ _ At(l_seqr p1 p2 s u L))(IHp1 A s None u Left Own L Logic.I)Run Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as <- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 s w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 A s r t On Own Run Flow)|exact(IHp2 B s r t On Own Run Flow)].
- rewrite andb_true_iff;intros(K & B);apply ProofBatch0063.Qz1248.preserves_lexical_while;[exact same|exact K|auto].
- lazymatch goal with |- (match ?kind with _=>_ end)=true -> _ =>
destruct kind as[[dst[handler|]]|] end.
+ intro Check;discriminate Check.
+ rewrite andb_true_iff;intros(L & K).
apply ProofBatch0063.Qz1248.preserves_lexical_plain;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
+ intro Check;discriminate Check.
- rewrite andb_true_iff;intros(K & Q);apply ProofBatch0063.Qz1248.preserves_lexical_bound;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.

End Lexical.

Theorem mapped_lexical_check {F} root(start:state 64 F)(P:state 64 F->Prop) leaf allow:
mapped start ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P q) ->
(forall q f xs,allow f=true ->calls_here q f xs ->preserves_lexical_invocation root start P q f xs) ->
invariant_check leaf allow root=true ->forall r t,P start ->evaluate(root,start)=(r,t) ->launch_flow r ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u /\be u=be start /\P u /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y Eq(u & Mu & B & Pu & E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u & Mu & B & Pu & E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
assert(Plan:ProofBatch0063.Qz1248.preserves_lexical_phrase root start Lift root).
{ refine(lexical_phrase_check root start Lift Same leaf allow _ _ root Check).
- intros q Q x r t At Live E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t (mapped_preserved q x t r E Mx) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves q Q x r t At (Get x Mx B Live) E Flow).
- intros q f xs Ok Here x body ls rt r t At Live En E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t (mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x)))) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls q f xs Ok Here x body ls rt r t At (Get x Mx B Live) En E Flow). }
intros r t Init E Flow.
exact(Get t (mapped_preserved _ _ _ _ E M)(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))
(Plan start r t (lr0 _ _) (Pack start M eq_refl Init) E Flow)).
Qed.

Lemma join_lexical_paths {F} root(start:state 64 F) p u q v:
lreach root start p u ->lreach p u q v ->lreach root start q v.
Proof. intros Pre Post;induction Post;[exact Pre|eapply lrs;eassumption]. Qed.
End Qz1974.

Module Qz1975.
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
Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,state_frame y=state_frame x ->P x ->P y.
Local Lemma lexical_handled_call f args tag key h:tag=strlit "EvmErr" ->
preserves_lexical_invocation root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->
ProofBatch0063.Qz1248.preserves_lexical_phrase root start P h ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz1d0.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag' exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before;injection E as <- <-;match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+ apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as <- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as <- <-;contradiction].
apply andb_true_iff in V as(V1 & V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
* eapply lrs;[exact At|exact(l_handler None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
* match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
+ injection E as <- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
Qed.

Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P(Assign Global k e).
Hypothesis store:forall de dv,return_store(panLang.Store de dv)=true ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->calls_here site f args ->preserves_lexical_invocation root start P site f args.
Local Lemma checked_finish_phrase leaf q:
(forall p,leaf p=true ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P p) ->
invariant_check leaf(writes_or_reads finish_allow)q=true ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Route))as Ms.
refine(mapped_lexical_check q s P leaf (writes_or_reads finish_allow) Ms (fun x y _=>transfer x y) _ _ Check r z Live E Flow).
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
Theorem lexical_finish_effects:ProofBatch0063.Qz1248.preserves_lexical_phrase root start P(function_body guestFn_finish_child).
Proof.
refine(checked_finish_phrase (finish_test return_handler) _ _ return_finish_checked).
intros p Test;destruct(finish_test_cases return_handler p Test)as[B|[(k & e & -> & K)|[(e & ->)|(tag & key & h & f & args & -> & Tg & -> & H)]]].
- exact(lexical_read p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;
match goal with |-P ?z=>exact(framed x z eq_refl L) end.
- subst tag;apply lexical_handled_call;[reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase return_handler h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[return_store]in S;try discriminate S;now apply store.
Qed.
End Effects.
End Qz1975.

Module Qz1976.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz174a Qz17ce Qz17d1 Qz17d2 Qz17d0 Qz1972 Qz1970 Qz1936 Qz489 Qz487 Qz483 Qzd9f Qz2d0 Qzb Qzf Qzd Qz1d0 Qz1dd Qz2ef Qz1e Qz13fd Qze74 Qz257 Qzd6c Qz281 Qz12c Qz200 ProtectedGlobal Qz196f Qz196e Qz12dc Qz30f Qzd80 Qzd77 Qz2da Qzee9 Qzef6 Qz1252 Qz377 Qz505 Qz1a0 Qz9b Qz1bd Qza0 Qz136.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition journal_binding_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Local Definition binding_check f:=forallb(fun k=>globals_check k(routine_keeps_global k 6)(ep_bodyof f))journal_binding_keys.
Local Example nonjournal_finish:forallb(fun f=>match classify_finish f with
|finish_other=>true|_=>binding_check f end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1975 Qz1248 Qz1029 Qz459.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.





End Finish.
End Qz1976.

Module Qz1977.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1720 Qzb Qz1e Qz15 Qzd Qzf Qz257 Qz258 Qz196f Qz196e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma matched_access_frame {F}(call z:state 64 F) child rv:
mapped call ->has_word call(strlit "child")child ->
snapshot_covers(memory call)child 168 264 ->snapshot_covers(memory call)child 176 272 ->
evaluate(function_body guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->scratch_frame call z.
Proof.
intros M Child Ac St Run;destruct(unchanged_child_rollback call z child rv M Child Ac St Run)as(_ & Words).
split;[|intros;apply Words]. intros k Member.
refine(full_globals_sound k _ (preserves_key_sound k 12) (function_body guestFn_rollback_child_access) _ call z _ (proj1 M) Run).
destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.
End Qz1977.

Module Qz1978.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz99 Qzc4 Qz12c Qz12a Qz1c6 Qzc7 Qz12b Qz11 Qzd9 Qz9d Qz9c Qz1e Qz175.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Lemma empty_union_state {F}(s t:state 64 F) src rv:
has_word s(strlit "src")src ->gas_cell s src 24=panSem.Word(n2w 0) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->memory t=memory s /\ globals t=globals s.
Proof.
intros Src Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap & z & Read & Body & ->).
pose proof(list_field_value s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq (While ?g ?b) _,?en)=_=>set(entry:=en)in Run;
assert(G:eval entry g=Some(ValWord(n2w 0)))by(unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn iota in Run.
apply return_zero_state in Run;subst last;split;reflexivity.
Qed.
Lemma empty_return_table_state {F}(s t:state 64 F) ev child src rv:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "child")child ->
gas_cell s child 136=panSem.Word src ->gas_cell s src 24=panSem.Word(n2w 0) ->
(child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->
evaluate(log_loop_tail,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros C Ev Ch Src Count Apart Header Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Store & Tail).
pose proof(sum_store_frame _ _ _ _ _ _ (gas_address_eval s _ ev 96 Ev) Store)as Keep.
destruct(store_keeps_bindings _ _ _ _ Store)as(L & Gl).
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) C).
assert(K:has_word u(strlit "child")child)by(unfold has_word;rewrite L;exact Ch).
assert(S:gas_cell u child 136=panSem.Word src)by(unfold gas_cell;rewrite Keep by exact Apart;exact Src).
assert(N:gas_cell u src 24=panSem.Word(n2w 0))by(unfold gas_cell;rewrite Keep by exact Header;exact Count).
destruct(call_then_return _ _ _ _ _ _ Tail)as(args & b & ls & sh & out & z & Args & Look & Call & End).
change(extra.OPT_MMAP(eval u)[frame_slot 136;child_gas_load 136]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval u(frame_slot 136))as[dst|]eqn:D;[|discriminate].
destruct(eval u(child_gas_load 136))as[srcv|]eqn:R;[|discriminate].
injection Args as <-;pose proof(list_field_value u _ child 136 src srcv K S R)as ->.
assert(Fn:FLOOKUP guest_table(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>assert(B:has_word entry(strlit "src")src)by(unfold has_word;reflexivity);
pose proof(empty_union_state entry z src out B N Call)as[Same Keys] end.
apply return_zero_state in End;subst t;split;[change(globals z=globals s);rewrite Keys;exact Gl|];intros a Ne;change(memory z a=memory s a);rewrite Same;apply Keep,Ne.
Qed.
Theorem empty_collections_state {F}(s t:state 64 F) ev child logs src rv:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "child")child ->
gas_cell s child 88=panSem.Word logs ->gas_cell s logs 8=panSem.Word(n2w 0) ->
gas_cell s child 136=panSem.Word src ->gas_cell s src 24=panSem.Word(n2w 0) ->
(child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->
evaluate(after_repayment,s)=(Some(panSem.Return rv),t) ->globals t=globals s /\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Logs Empty Src Count Apart Header Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(cl & last & Read & Body & ->).
pose proof(list_field_value s _ child 88 _ _ Child Logs Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & z & N & B & ->).
set(one:=set_var(strlit "cl")(ValWord logs)s)in *.
assert(Cl:has_word one(strlit "cl")logs)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(list_field_value one _ logs 8 _ _ Cl Empty N)as ->.
destruct(returned_decl _ _ _ _ _ _ _ B)as(ptr & v & P & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i & w & [= <-] & Tail & ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in Tail end.
assert(G:eval entry log_loop_guard=Some(ValWord(n2w 0))).
{ change(eval entry(Cmp Less (Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 0))).
unfold entry,one;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(Seq log_while log_loop_tail,entry)=(Some(panSem.Return rv),w))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite evaluate_eqn in Tail;cbn[log_while evaluate_body]in Tail;rewrite G in Tail;cbn iota in Tail.
assert(Ch:has_word entry(strlit "child")child)by(unfold entry,one,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Child).
exact(empty_return_table_state entry w ev child src rv Code Ev Ch Src Count Apart Header Tail).
Qed.
End Qz1978.

Module Qz1979.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c.

Import Qz190 Qz352 Qz35c Qz9c.
Import Qz493 Qz495 Qz1d0 Qz1e3.
Import Qz2d0 Qz136 Qzd9 Qz8e Qza1 Qza2 ProtectedGlobal Qz3c6 Qzd6 Qz496 Qz171.
Definition refund_prefix_state {F}(p tail:prog 64):=forall(s t:state 64 F) parent child ret,
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->has_word s(strlit "child")child ->
w2n parent+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\code u=guest_table /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\has_word u(strlit "child")child /\
globals t=globals last /\ globals u=globals s /\ (forall a,outside_refund parent a ->memory u a=memory s a).
Lemma adjust_prefix_state {F} i op q tail:List.In i [64;72;184;192] ->@refund_prefix_state F q tail ->
@refund_prefix_state F (Seq(adjust_slot i op)q)tail.
Proof.
intros I Next s t parent child ret C Ev Ch Room Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & Rest).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & G).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite G;exact Ev).
assert(K:has_word u(strlit "child")child)by(unfold has_word;rewrite L;exact Ch).
destruct(Next u t parent child ret (eq_trans(evaluate_code_invariant _ _ _ _ Put) C) Eu K Room Rest)
as(z & last & T & Mem & Cz & Ez & Chz & Gz & Gs & Kept).
exists z,last;split;[exact T|split;[exact Mem|split;[exact Cz|split;[exact Ez|split;[exact Chz|]]]]].
split;[exact Gz|split;[now rewrite Gs,G|]].
intros a Sep;rewrite Kept by exact Sep.
destruct(stored_value _ _ _ _ Put)as(v & V);destruct(op_returns_word _ _ _ _ V)as(w & ->).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval s _ parent i Ev) V Put)as(_ & _ & Other).
apply Other,Sep,I.
Qed.
Lemma refund_stores_state {F} tail:@refund_prefix_state F (repay_stores tail)tail.
Proof.
do 3(apply adjust_prefix_state;[cbn;auto|]).
intros s t parent child ret C Ev Ch _ Run;exists s,t;auto 8.
Qed.
Lemma refund_region_state {F} tail:@refund_prefix_state F (repay_region tail)tail.
Proof.
intros s t parent child ret C Ev Ch Room Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & _ & Body & ->).
set(entry:=set_var repay_key v s)in *.
set(test:=If (Cmp Lower (frame_slot 192) repay_value)(Assign Local repay_key(frame_slot 192))panLang.Skip).
change(evaluate(Seq test (repay_stores tail),entry)=(Some(panSem.Return ret),last))in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(test,entry))as[[ex|]u]eqn:Test.
{ injection Body as -> ->;exfalso;exact(falls_through_sound test eq_refl entry _ _ Test). }
pose proof(read_only_sound _ (@no_reads_sound F) test eq_refl entry u _ C Test)as MG.
assert(Mu:memory u=memory s)by exact(f_equal fst MG).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite(f_equal snd MG : globals u=globals entry);exact Ev).
assert(ChU:has_word u(strlit "child")child).
{ unfold has_word;rewrite(framed_sound (strlit "child") test eq_refl _ _ _ Test Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ch. }
destruct(refund_stores_state tail u last parent child ret (eq_trans(evaluate_code_invariant _ _ _ _ Test) C) Eu ChU Room Body)
as(z & fin & End & Mlast & Cz & Ez & K & Gz & Gs & Keep).
exists z,fin;split;[exact End|split;[exact Mlast|split;[exact Cz|split;[exact Ez|split;[exact K|]]]]].
split;[exact Gz|split;[rewrite Gs;exact(f_equal snd MG)|]].
intros a Sep;rewrite Keep,Mu by exact Sep;reflexivity.
Qed.
End Qz1979.

Module Qz197a.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c.

Import Qz190 Qz352 Qz35c Qz9c.
Import Qz493 Qz495 Qz1d0 Qz1e3.
Import Qz136 Qz96 Qzd9 Qz3c6 Qz97e Qz496.
Import Qz1978 Qz1979.
Lemma below_refund parent a:w2n parent+280<=dimword 64 ->w2n a<w2n parent ->outside_refund parent a.
Proof. intros P Low i [<-|[<-|[<-|[<-|[]]]]] Eq;subst a;rewrite frame_slot_offset in Low by lia;lia. Qed.
Lemma collection_below_parent child field handle count parent:field<280 ->w2n handle+count<w2n child ->
w2n child+280<=w2n parent ->w2n parent+280<=dimword 64 ->
disjoint_cells(cells(empty_collection child field handle count))(fun a=>~outside_refund parent a).
Proof.
intros Fd H Kid P a [A|A] Alias;apply Alias,below_refund;[exact P| |exact P|].
- change(a=(child+n2w field)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
- change(a=(handle+n2w count)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem empty_child_success_state {F}(s t:state 64 F) parent child logs tab ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
has_word s(strlit "child")child ->w2n parent+280<=dimword 64 ->w2n child+280<=w2n parent ->
w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->
holds(empty_collection child 88 logs 8)(memory s) ->holds(empty_collection child 136 tab 24)(memory s) ->
evaluate(function_body guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ (forall a,outside_refund parent a ->a<>(parent+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Room Gap Lr Tr Logs Table Run.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite success_merge_site in Run;destruct(merge_call_cut _ _ _ _ _ Code Child Run)as(en & post & mid & value & Merge & Gen & Men & Kid & Gmid & Mmid & Lmid & Tail & First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(child_return_cells _ _ _ _ _ G Kid Sep Merge)as(Gl & _ & Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(Ch:has_word mid(strlit "child")child)by(unfold has_word;rewrite Lmid;exact Child).
destruct(return_after_store _ _ _ _ _ _ Tail)as(w & Add & Repay).
destruct(merge_slot_effect _ _ _ _ 192 Parent Ch Add)as(ps & cs & _ & _ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Add)as(Lw & Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Kw:has_word w(strlit "child")child)by(unfold has_word;rewrite Lw;exact Ch).
assert(Cmid:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ First) Code).
destruct(refund_region_state after_repayment w t parent child ret (eq_trans(evaluate_code_invariant _ _ _ _ Add) Cmid) Ew Kw Room Repay)
as(u & last & Finish & End & Cu & Eu & Ku & LastG & EntryG & Keep).
assert(Prefix:forall a,outside_refund parent a ->memory u a=memory s a).
{ intros a Out;rewrite Keep,Other,Mmid,Outside,Men;try reflexivity;try exact Out.
- intros i In;apply Out;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
- apply Out;cbn;auto. }
assert(W:writes_within(fun a=>~outside_refund parent a)(memory s)(memory u)).
{ intros a Clear;apply Prefix;destruct(classical_dec(outside_refund parent a));tauto. }
destruct(heap_frame _ _ _ _ W (collection_below_parent child 88 logs 8 parent ltac:(lia) ltac:(lia) Gap Room) Logs)as(_ & Ptr & Len).
destruct(heap_frame _ _ _ _ W (collection_below_parent child 136 tab 24 parent ltac:(lia) ltac:(lia) Gap Room) Table)as(_ & Src & Count).
destruct(empty_collections_state u last parent child logs tab ret Cu Eu Ku Ptr Len Src Count)as[Gs Last];try exact Finish;
try (intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia).
split;[now rewrite LastG,Gs,EntryG,Gw,Gmid,Gl,Gen|].
intros a Out Miss;rewrite End,Last,Prefix by assumption;reflexivity.
Qed.
End Qz197a.

Module Qz197b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1720 Qzb Qz1e Qz15 Qzd Qzf Qz257 Qz258 Qz196f Qz196e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197a Qz496 Qzee9 Qzd9f Qz136 Qz97e Qz3c6 Qz96 Qz12c.
Definition empty_merge_input {F}(call:state 64 F)(parent:word 64):=
exists child,has_word call(strlit "child")child /\w2n child+280<=w2n parent /\
exists logs tab,w2n logs+24<=w2n child /\w2n tab+88<=w2n child /\
holds(empty_collection child 88 logs 8)(memory call) /\holds(empty_collection child 136 tab 24)(memory call).
Lemma empty_registered_merge {F}(call z:state 64 F) parent rv:
mapped call ->active_child call parent ->frame_record parent ->empty_merge_input call parent ->
evaluate(function_body guestFn_incorporate_child_on_success,call)=(Some(panSem.Return rv),z) ->scratch_frame call z /\gas_cell z parent 216=gas_cell call parent 216.
Proof.
intros M Parent Fr (child & Ch & Gap & logs & tab & LogFit & TabFit & Logs & Table) Run.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
destruct(empty_child_success_state call z parent child logs tab rv (proj1 M) Parent Ch
ltac:(change(dimword 64)with 18446744073709551616;lia) Gap LogFit TabFit Logs Table Run)as(G & W).
split.
2:{ apply W;[intros i I|];intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;cbn in *;lia);cbn in *;lia. }
split;[intros;now rewrite G|intros a Low;apply W].
- intros i I;apply(scratch_frame_slot_disjoint parent i a Fr);[cbn in I;lia|lia].
- apply(scratch_frame_slot_disjoint parent 96 a Fr);lia.
Qed.
End Qz197b.

Module Qz197c.
Import Base.
Import words.
Import panSem.
Import Qz136 Qz96 Qz362.
Open Scope N_scope.
Import Qzb4.
Definition operand_stack_field(child a:word 64):=exists i,List.In i [8;16;232] /\a=(child+n2w i)%w.
Lemma operand_stack_field_offset child rec a:frame_record child ->w2n rec+104<=w2n child ->
operand_stack_field child a ->handler_outside child rec a /\w2n child<=w2n a.
Proof.
intros (_ & Fit & _) Gap (i & I & ->);change(w2n child+280<=2965299200)in Fit.
assert(L:i<=232)by(destruct I as[<-|[<-|[<-|[]]]];lia).
assert(Val:w2n(child+n2w i)%w=w2n child+i)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[split|lia].
- intros j Mask Eq.
assert(J:j<=192)by(destruct Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(proj1(offset_equal child i j ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(change(dimword 64)with 18446744073709551616;lia)))in Eq.
destruct I as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];discriminate Eq || reflexivity.
- intro E;apply(f_equal w2n)in E;rewrite Val,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz197c.

Module Qz197d.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz7b1 Qz1480 Qz147f Qz1676 Qz1678 Qz167b Qza0c Qza12 Qz800 Qz801 Qz1bd Qz195 Qz19a Qz191 Qz12c Qza0 Qz1d6 Qz803 Qz1449 Qz81c Qz819 Qz80c Qzb Qz15 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1247 Qz167c Qz15d8 Qzd81 Qz15e4 Qza0f.

Lemma reusable_storage_item {F}(s t:state 64 F) hp item index key value:
let r:=table_arrays_at item in let tab:=table_address item in
reusable_instance_ready s hp item ->has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
evaluate(function_body guestFn_htab_item,s)=
(Some(panSem.Return(panSem.RStruct [ValWord(n2w 1);ValWord key;ValWord value])),t) ->
exists count leaf,leaf_table_slot s tab 24 count /\w2n index<w2n count /\
memory s(order_slot(array_order r)index)=Word leaf /\
key=(array_keys r+leaf*n2w(Qza12.table_stride item))%w /\
memory s(node_field_word(array_nodes r)leaf(n2w 8))=Word value /\
owned_query(table_bytes item)(instance_segments item)key.
Proof.
intros r tab Ready T I Run.
pose proof Ready as Ready0.
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & count & next & live & slots & Lay & _ & _ & _ & _ & _ & Shape).
destruct Lay as(_ & _ & _ & _ & _ & _ & Stride & Keys & Nodes & Count & Order).
destruct(item_return_cases _ _ _ _ _ _ T I Count Run)as[Bad|(Below & Tail)];[discriminate Bad|].
destruct Shape as[(-> & _)|(_ & root & tag & Tree & _)].
- change(w2n index<0)in Below;lia.
- destruct Tree as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
destruct(Rows index Below)as(leaf & Selected & Live).
destruct(storage_item_returns_live_row _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)
as[Bad|(_ & Values)];[discriminate Bad|].
injection Values as Key Value.
exists count,leaf;repeat first[split;[assumption|]|assumption|exact(eq_sym Value)].
split;[exact(eq_sym Value)|].
apply(indexed_row_key_owned s hp item key Ready0).
exists index,count,(array_keys r),(n2w(Qza12.table_stride item)),(array_order r),leaf.
repeat first[split;[assumption|]|assumption].
Qed.
End Qz197d.

Module Qz197e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1677 Qz1676 Qz1678 Qz1679 Qz167a Qz167c Qz167b Qz1480 Qz147f Qza12 Qza0c Qz1bd Qz19a Qz195 Qz81c Qza0 Qzb Qz15 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1e3.
Open Scope N_scope.

Import Qz167d Qz197d Qz15d8 Qzd81 Qz1247 Qz803.
Import Qzf0f.
Import Qz167e.
Import Qz9b Qz1a0 Qz1603 Qz2ef Qz819 Qz166d Qz1668 Qz1661 Qz1666 Qz166a.
Import Qzecc Qz84d Qz1210 Qzf20 Qz89e Qzc45 Qzd80.
Definition covers_runtime_lookup {F}(en:state 64 F)bs tx msg owns (X:word 64->N->Prop):=
forall hp old fresh warm,heap_ptr_at en hp ->List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row en tx)tx_rows fresh ->List.Forall2(represents_block_row en msg)message_access_rows warm ->
reusable_instance_group en hp owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->
exists b n,X b n /\contained_word b n a.
End Qz197e.

Module Qz197f.
Import Qzd80.
Import Qz1569.
Import Base Classical.
Import words.
Import panSem.
Import Qzd81 Qzdff Qzf20 Qz89e Qz1a0 Qzc45 Qzd7b Qzf0f Qza12 Qz1bd Qzb Qz847 Qz819 Qz145a Qzd78 Qz197e Qz1210 Qz176f Qzd75 Qz84b Qz84d Qz849.
Open Scope N_scope.
Definition all_runtime_rows {F}(en:state 64 F)bs tx msg owns (P:list table_instance->Prop):=
forall hp old fresh warm,heap_ptr_at en hp ->
List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row en tx)tx_rows fresh ->
List.Forall2(represents_block_row en msg)message_access_rows warm ->
reusable_instance_group en hp owns((old++fresh)++warm) ->P((old++fresh)++warm).
Theorem runtime_row_property_return {F}(s t:state 64 F)bs tx msg fence first hp (stop:word 64) owns X:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->all_runtime_rows s bs tx msg owns X ->
(forall os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
reusable_instance_group s hp owns((os++fs)++ws) ->
forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
all_runtime_rows t bs tx msg owns X.
Proof.
intros (h & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) H Grow Dom Byte Cov Frame.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Frame old fresh warm Block Tx Warm Gr)as Keep.
assert(Final:reusable_instance_group t stop owns((old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr Grow Dom Byte);intros r b len a I Seg W;apply Keep;right;right;right;exists r,b,len;auto. }
assert(Bt:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wt:List.Forall2(represents_block_row t msg)message_access_rows warm).
{ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
intros h os fs ws P B T W G.
assert(SameOld:old=os).
{ apply(reusable_bound_rows_agree t stop h bs _ _ _ Bt B);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameFresh:fresh=fs).
{ apply(reusable_bound_rows_agree t stop h tx _ _ _ Tt T);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameWarm:warm=ws).
{ apply(reusable_bound_rows_agree t stop h msg _ _ _ Wt W);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;auto. }
subst os fs ws;exact(Cov hp old fresh warm H Block Tx Warm Gr).
Qed.

Theorem lookup_coverage_return {F}(s t:state 64 F)bs tx msg fence first hp (stop:word 64) owns X:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->covers_runtime_lookup s bs tx msg owns X ->
(forall os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
reusable_instance_group s hp owns((os++fs)++ws) ->
forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
covers_runtime_lookup t bs tx msg owns X.
Proof.
apply(runtime_row_property_return s t bs tx msg fence first hp stop owns
(fun group=>forall a,lookup_layout_cell bs tx msg group a ->exists b n,X b n /\contained_word b n a)).
Qed.
End Qz197f.
